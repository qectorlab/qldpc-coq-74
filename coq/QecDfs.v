(* QecDfs: distance lower bounds by a syndrome-driven depth-first search, checked by vm_compute.
   Coq 8.20, standard library only.

   For a sector (A = checks whose kernel holds the errors, C = conjugate logicals), dfs_check n A C mc D = true
   proves: every x in ker A with odd overlap with some c in C has weight > D (dfs_lower). With QecCert's
   completeness (cert_sound), that is every kernel vector outside the row space of B (sector_dfs_lower).

   The search, from each root r (the first qubit of x), with qubits < r excluded: keep a set s inside x and a set
   e of qubits outside x; while the syndrome of s is not zero, pick the first unsatisfied check a; x must contain a
   qubit of a outside s and e; branch on it, excluding the earlier candidates in later branches. A branch is cut
   when D - |s| more qubits cannot clear the syndrome (each qubit flips at most mc checks). When the syndrome is
   zero, s must have even overlap with every conjugate logical; then x = s is trivial, or x + s is a lighter
   non-trivial kernel vector. A lightest counterexample therefore cannot exist. *)
From QecCert Require Import QecCert.
From Coq Require Import NArith List Bool Arith Lia.
Import ListNotations.

(* ---------- set a coordinate ---------- *)
Fixpoint setb (j : nat) (v : list bool) : list bool :=
  match v, j with
  | [], _ => []
  | _ :: xs, 0 => true :: xs
  | x :: xs, S j' => x :: setb j' xs
  end.

Lemma length_setb : forall v j, length (setb j v) = length v.
Proof. induction v as [|x xs IH]; intros [|j]; simpl; auto. Qed.

Lemma nth_setb_same : forall v j, j < length v -> nth j (setb j v) false = true.
Proof. induction v as [|x xs IH]; intros [|j] H; simpl in *; try lia; auto. all: apply IH; lia. Qed.

Lemma nth_setb_other : forall v j k, k <> j -> nth k (setb j v) false = nth k v false.
Proof. induction v as [|x xs IH]; intros [|j] [|k] H; simpl; auto; try lia. all: apply IH; lia. Qed.

Lemma dot_setb : forall a v j, nth j v false = false -> j < length v ->
  dot a (setb j v) = xorb (dot a v) (nth j a false).
Proof.
  induction a as [|y ys IH]; intros [|x xs] [|j] H Hl; simpl in *; try lia; try reflexivity.
  - subst x. destruct y, (dot ys xs); reflexivity.
  - rewrite IH by (auto; lia). rewrite xorb_assoc. reflexivity.
Qed.

Lemma wt_setb : forall v j, nth j v false = false -> j < length v -> wt (setb j v) = S (wt v).
Proof.
  unfold wt. induction v as [|x xs IH]; intros [|j] H Hl; simpl in *; try lia.
  - subst x. reflexivity.
  - destruct x; simpl; [f_equal|]; apply IH; auto; lia.
Qed.

(* ---------- inclusion, disjointness, weights ---------- *)
Definition Sub (s x : list bool) : Prop := forall j, nth j s false = true -> nth j x false = true.
Definition Disj (x e : list bool) : Prop := forall j, nth j x false = true -> nth j e false = false.

Lemma wt_sub : forall x s, length s = length x -> Sub s x -> wt x = wt s + wt (vadd x s).
Proof.
  unfold wt, Sub. induction x as [|y ys IH]; intros [|t ts] Hl Hs; simpl in *; try discriminate; [reflexivity|].
  injection Hl as Hl.
  assert (Hs' : forall j, nth j ts false = true -> nth j ys false = true) by (intros j Hj; apply (Hs (S j)), Hj).
  specialize (IH ts Hl Hs').
  destruct t.
  - assert (Hy : y = true) by (apply (Hs 0); reflexivity). subst y. simpl. lia.
  - destruct y; simpl; lia.
Qed.

Lemma wt_vadd_le : forall u w, wt (vadd u w) <= wt u + wt w.
Proof. unfold wt. induction u as [|x xs IH]; intros [|y ys]; simpl; try lia. specialize (IH ys). destruct x, y; simpl; lia. Qed.

Lemma wt_zero_nth : forall v, wt v = 0 -> forall j, nth j v false = false.
Proof.
  unfold wt. induction v as [|x xs IH]; intros H [|j]; simpl in *; auto.
  - destruct x; simpl in H; [discriminate | reflexivity].
  - apply IH. destruct x; simpl in H; [discriminate | exact H].
Qed.

Lemma wt_pos_nth : forall v, 0 < wt v -> exists j, nth j v false = true.
Proof.
  unfold wt. induction v as [|x xs IH]; intros H; simpl in *; [lia|].
  destruct x; [exists 0; reflexivity|]. destruct (IH H) as [j Hj]. exists (S j). exact Hj.
Qed.

Lemma nth_true_lt : forall v j, nth j v false = true -> j < length v.
Proof. induction v as [|x xs IH]; intros [|j] H; simpl in *; try discriminate; try lia. specialize (IH j H). lia. Qed.

Lemma length_clr : forall v j, length (clr j v) = length v.
Proof. induction v as [|x xs IH]; intros [|j]; simpl; auto. Qed.

Lemma dot_clr_xor : forall a y j, nth j y false = true -> dot a y = xorb (dot a (clr j y)) (nth j a false).
Proof.
  induction a as [|b bs IH]; intros [|x xs] [|j] H; simpl in *; try discriminate; try reflexivity.
  - subst x. destruct b, (dot bs xs); reflexivity.
  - rewrite (IH xs j H), xorb_assoc. reflexivity.
Qed.

Lemma nth_clr_same : forall v j, nth j (clr j v) false = false.
Proof. induction v as [|x xs IH]; intros [|j]; simpl; auto. Qed.

Lemma nth_clr_other : forall v j k, k <> j -> nth k (clr j v) false = nth k v false.
Proof. induction v as [|x xs IH]; intros [|j] [|k] H; simpl; auto; try lia. all: apply IH; lia. Qed.

(* ---------- syndromes and the counting bound ---------- *)
Definition synd (A : list (list bool)) (v : list bool) : list bool := map (fun a => dot a v) A.
Definition colv (A : list (list bool)) (q : nat) : list bool := map (fun a => nth q a false) A.

Lemma vadd_map2 : forall (f g : list bool -> bool) (A : list (list bool)),
  vadd (map f A) (map g A) = map (fun a => xorb (f a) (g a)) A.
Proof. intros f g. induction A as [|a A IH]; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma wt_map_false : forall (f : list bool -> bool) (A : list (list bool)), (forall a, f a = false) -> wt (map f A) = 0.
Proof. unfold wt. intros f. induction A as [|a A IH]; intros H; simpl; [reflexivity|]. rewrite H. apply IH, H. Qed.

Lemma synd_count : forall A mc n, (forall q, q < n -> wt (colv A q) <= mc) ->
  forall k y, wt y = k -> length y = n -> wt (synd A y) <= mc * k.
Proof.
  intros A mc n Hc. induction k as [|k IH]; intros y Hy Hl.
  - unfold synd. rewrite wt_map_false; [lia|]. intros a. apply dot_all_false. intros j.
    rewrite (wt_zero_nth y Hy j). apply andb_false_r.
  - destruct (wt_pos_nth y) as [j Hj]; [lia|].
    assert (Hjl : j < n) by (rewrite <- Hl; apply nth_true_lt, Hj).
    assert (Hk : wt (clr j y) = k) by (pose proof (wt_clr y j Hj); lia).
    assert (Hs : synd A y = vadd (synd A (clr j y)) (colv A j)).
    { unfold synd, colv. rewrite vadd_map2. apply map_ext. intros a. apply dot_clr_xor, Hj. }
    rewrite Hs. eapply Nat.le_trans; [apply wt_vadd_le|].
    rewrite Nat.mul_succ_r. specialize (IH (clr j y) Hk). rewrite length_clr in IH. specialize (IH Hl).
    specialize (Hc j Hjl). lia.
Qed.

(* ---------- first unsatisfied check, candidates, branching ---------- *)
Fixpoint first_true (j : nat) (sy : list bool) : option nat :=
  match sy with [] => None | b :: sy' => if b then Some j else first_true (S j) sy' end.

Lemma first_true_some : forall sy j0 i, first_true j0 sy = Some i ->
  exists k, i = j0 + k /\ nth k sy false = true /\ forall m, m < k -> nth m sy false = false.
Proof.
  induction sy as [|b sy IH]; intros j0 i H; simpl in H; [discriminate|].
  destruct b.
  - injection H as <-. exists 0. split; [lia|]. split; [reflexivity|]. intros m Hm. lia.
  - destruct (IH (S j0) i H) as [k [Hk [Ht Hm]]]. exists (S k). split; [lia|]. split; [exact Ht|].
    intros [|m] Hlt; simpl; [reflexivity|]. apply Hm. lia.
Qed.

Lemma first_true_none : forall sy j0, first_true j0 sy = None -> forall k, nth k sy false = false.
Proof.
  induction sy as [|b sy IH]; intros j0 H [|k]; simpl in *; auto.
  - destruct b; [discriminate | reflexivity].
  - destruct b; [discriminate|]. apply (IH (S j0) H).
Qed.

Fixpoint cands (j : nat) (a s e : list bool) : list nat :=
  match a, s, e with
  | x :: a', y :: s', z :: e' =>
      if x && negb y && negb z then j :: cands (S j) a' s' e' else cands (S j) a' s' e'
  | _, _, _ => []
  end.

Lemma cands_sound : forall a s e j0 q, In q (cands j0 a s e) ->
  exists i, q = j0 + i /\ i < length s /\ nth i s false = false.
Proof.
  induction a as [|x a IH]; intros [|y s] [|z e] j0 q H; simpl in H; try contradiction.
  assert (Hrest : In q (cands (S j0) a s e) -> exists i, q = j0 + i /\ i < length (y :: s) /\ nth i (y :: s) false = false).
  { intros Hq. destruct (IH s e (S j0) q Hq) as [i [-> [Hi Hn]]]. exists (S i). simpl. split; [lia|]. split; [lia|]. exact Hn. }
  destruct (x && negb y && negb z) eqn:Hc.
  - destruct H as [<- | H]; [|apply Hrest, H].
    exists 0. simpl. split; [lia|]. split; [lia|].
    apply andb_true_iff in Hc as [Hc _]. apply andb_true_iff in Hc as [_ Hy]. apply negb_true_iff, Hy.
  - apply Hrest, H.
Qed.

Lemma cands_complete : forall a s e j0 q, length s = length a -> length e = length a ->
  nth q a false = true -> nth q s false = false -> nth q e false = false -> In (j0 + q) (cands j0 a s e).
Proof.
  induction a as [|x a IH]; intros [|y s] [|z e] j0 q Hs He Ha Hsq Heq; simpl in *; try discriminate;
    try (destruct q; discriminate).
  injection Hs as Hs. injection He as He.
  destruct q as [|q].
  - subst x y z. simpl. left. lia.
  - replace (j0 + S q) with (S j0 + q) by lia.
    destruct (x && negb y && negb z); [right|]; apply IH; assumption.
Qed.

Fixpoint go (rec : nat -> list bool -> bool) (qs : list nat) (e : list bool) : bool :=
  match qs with
  | [] => true
  | q :: qs' => rec q e && go rec qs' (setb q e)
  end.

Lemma go_sound : forall (P : list bool -> Prop) rec qs e,
  go rec qs e = true ->
  (forall q e', In q qs -> length e' = length e -> rec q e' = true ->
     forall x, nth q x false = true -> Disj x e' -> P x) ->
  forall x, (exists q, In q qs /\ nth q x false = true) -> Disj x e -> P x.
Proof.
  intros P rec. induction qs as [|q0 qs IH]; intros e Hgo Hrec x [q [Hin Hq]] Hd; [contradiction|].
  simpl in Hgo. apply andb_true_iff in Hgo as [H0 H1].
  destruct (nth q0 x false) eqn:Hx0.
  - apply (Hrec q0 e (or_introl eq_refl) eq_refl H0 x Hx0 Hd).
  - apply (IH (setb q0 e) H1).
    + intros q' e' Hq' Hl Hr. apply (Hrec q' e' (or_intror Hq')); [rewrite Hl, length_setb; reflexivity | exact Hr].
    + destruct Hin as [<- | Hin]; [congruence|]. exists q. split; assumption.
    + intros j Hj. rewrite nth_setb_other; [apply Hd, Hj|]. intros ->. congruence.
Qed.

(* ---------- the search ---------- *)
Fixpoint dfs (fuel : nat) (A C cols : list (list bool)) (mc D : nat) (s e sy : list bool) (w : nat) : bool :=
  match first_true 0 sy with
  | None => forallb (fun c => negb (dot c s)) C
  | Some i =>
      if mc * (D - w) <? wt sy then true else
      match fuel with
      | 0 => false
      | S f => go (fun q e' => dfs f A C cols mc D (setb q s) e' (vadd sy (nth q cols [])) (S w))
                  (cands 0 (nth i A []) s e) e
      end
  end.

Section Search.
Variables (n : nat) (A C : list (list bool)) (mc D : nat).
Hypothesis HA : forall a, In a A -> length a = n.
Hypothesis Hmc : forall q, q < n -> wt (colv A q) <= mc.

Definition cols := map (colv A) (seq 0 n).

Definition Good (x : list bool) : Prop :=
  (forall c, In c C -> dot c x = false) \/
  (exists y, length y = n /\ InKer A y /\ (exists c, In c C /\ dot c y = true) /\ wt y < wt x).

Lemma nth_synd : forall s i, nth i (synd A s) false = dot (nth i A []) s.
Proof.
  intros s i. unfold synd. destruct (Nat.lt_ge_cases i (length A)) as [Hi|Hi].
  - apply (nth_map_d (fun a => dot a s) A [] false i Hi).
  - rewrite !nth_overflow by (rewrite ?length_map; lia). destruct s; reflexivity.
Qed.

Lemma synd_setb : forall s q, length s = n -> q < n -> nth q s false = false ->
  vadd (synd A s) (nth q cols []) = synd A (setb q s).
Proof.
  intros s q Hs Hq Hsq. unfold cols. rewrite (nth_map_d (colv A) (seq 0 n) 0 [] q) by (rewrite length_seq; exact Hq).
  rewrite seq_nth by exact Hq. simpl. unfold synd, colv. rewrite vadd_map2. apply map_ext. intros a.
  rewrite dot_setb by (try rewrite Hs; assumption). reflexivity.
Qed.

Lemma dfs_sound : forall fuel s e w, length s = n -> length e = n -> w = wt s -> 0 < w ->
  dfs fuel A C cols mc D s e (synd A s) w = true ->
  forall x, length x = n -> InKer A x -> Sub s x -> Disj x e -> wt x <= D -> Good x.
Proof.
  induction fuel as [|f IH]; intros s e w Hs He Hw Hw0 Hdfs x Hx Hxk Hsub Hd HxD;
    simpl in Hdfs; destruct (first_true 0 (synd A s)) as [i|] eqn:Hft.
  (* zero syndrome: shared by both fuel cases below through this assertion *)
  all: assert (Hzero : first_true 0 (synd A s) = None -> forallb (fun c => negb (dot c s)) C = true -> Good x)
    by (intros Hn Hc;
        assert (Hsk : InKer A s) by (intros a Ha; destruct (In_nth A a [] Ha) as [k [Hk <-]];
                                      rewrite <- nth_synd; apply (first_true_none _ 0 Hn));
        destruct (existsb (fun c => dot c x) C) eqn:Ex;
        [ right; apply existsb_exists in Ex as [c [Hc' Hcx]];
          exists (vadd x s); split; [rewrite length_vadd; lia|]; split; [apply InKer_vadd; assumption|];
          split; [exists c; split; [exact Hc'|]; rewrite dot_vadd, Hcx;
                  rewrite forallb_forall in Hc; specialize (Hc c Hc'); apply negb_true_iff in Hc; rewrite Hc; reflexivity|];
          rewrite (wt_sub x s) by (try lia; assumption); lia
        | left; intros c Hc'; destruct (dot c x) eqn:Hcx; [|reflexivity];
          assert (existsb (fun c0 => dot c0 x) C = true) by (apply existsb_exists; exists c; split; assumption);
          congruence ]).
  all: try (apply Hzero; [exact Hft | exact Hdfs]).
  (* a non-zero syndrome: the cut, then the branch *)
  all: assert (Hcut : mc * (D - w) <? wt (synd A s) = true -> False)
    by (intros Hlt; apply Nat.ltb_lt in Hlt;
        assert (Hsy : synd A (vadd x s) = synd A s)
          by (unfold synd; apply map_ext_in; intros a Ha; rewrite dot_vadd, (Hxk a Ha); reflexivity);
        pose proof (synd_count A mc n Hmc (wt (vadd x s)) (vadd x s) eq_refl ltac:(rewrite length_vadd; lia)) as Hc;
        rewrite Hsy in Hc; rewrite (wt_sub x s) in HxD by (try lia; assumption);
        assert (Hnot : ~ wt (vadd x s) <= D - w)
          by (intros Hle; pose proof (Nat.mul_le_mono_l _ _ mc Hle); lia);
        lia).
  all: destruct (mc * (D - w) <? wt (synd A s)) eqn:Hlt; [exfalso; apply Hcut; reflexivity|]; try discriminate.
  (* branch *)
  destruct (first_true_some _ 0 i Hft) as [k [Hik [Hi _]]]. simpl in Hik. subst k.
  rewrite nth_synd in Hi. set (a := nth i A []) in *.
  assert (HiA : i < length A).
  { destruct (Nat.lt_ge_cases i (length A)) as [Hl|Hl]; [exact Hl|].
    unfold a in Hi. rewrite nth_overflow in Hi by exact Hl. destruct s; discriminate. }
  assert (Ha : In a A) by (apply nth_In, HiA).
  assert (Hal : length a = n) by (apply HA, Ha).
  set (P := fun x : list bool => length x = n -> InKer A x -> Sub s x -> wt x <= D -> Good x).
  apply (go_sound P _ (cands 0 a s e) e Hdfs); [| | exact Hd | exact Hx | exact Hxk | exact Hsub | exact HxD].
  - intros q e' Hq Hle' Hrec x' Hxq Hd' Hx' Hxk' Hsub' HxD'.
    destruct (cands_sound a s e 0 q Hq) as [i' [Hq' [Hql Hsq]]]. simpl in Hq'. subst i'.
    rewrite (synd_setb s q Hs ltac:(lia) Hsq) in Hrec.
    apply (IH (setb q s) e' (S w)); try assumption.
    + rewrite length_setb. exact Hs.
    + lia.
    + rewrite wt_setb by (try lia; assumption). lia.
    + lia.
    + intros j Hj. destruct (Nat.eq_dec j q) as [->|Hne]; [exact Hxq|].
      rewrite nth_setb_other in Hj by exact Hne. apply Hsub', Hj.
  - assert (Hax : dot a (vadd x s) = true) by (rewrite dot_vadd, (Hxk a Ha), Hi; reflexivity).
    destruct (dot_true_exists a (vadd x s) Hax) as [j Hj]. apply andb_true_iff in Hj as [Haj Hxj].
    rewrite nth_vadd in Hxj.
    destruct (nth j s false) eqn:Hsj; [rewrite (Hsub j Hsj) in Hxj; discriminate|].
    rewrite xorb_false_r in Hxj.
    exists j. split; [|exact Hxj].
    apply (cands_complete a s e 0 j); try lia; try assumption. apply Hd, Hxj.
Qed.

(* ---------- roots and the theorem ---------- *)
Definition root_s (r : nat) : list bool := setb r (zeros n).
Definition root_e (r : nat) : list bool := map (fun j => j <? r) (seq 0 n).

Lemma wt_zeros : forall m, wt (zeros m) = 0.
Proof. unfold wt, zeros. induction m; simpl; auto. Qed.

Lemma length_zeros : forall m, length (zeros m) = m.
Proof. intros. apply repeat_length. Qed.

Fixpoint first_pos (j : nat) (v : list bool) : option nat :=
  match v with [] => None | b :: v' => if b then Some j else first_pos (S j) v' end.

Theorem dfs_lower : forall (Hroots : forall r, r < n ->
    dfs D A C cols mc D (root_s r) (root_e r) (synd A (root_s r)) 1 = true),
  forall v, length v = n -> InKer A v -> (exists c, In c C /\ dot c v = true) -> D < wt v.
Proof.
  intros Hroots v. remember (wt v) as k eqn:Hk. revert v Hk.
  induction k as [k IH] using lt_wf_ind. intros v Hk Hv Hvk [c [Hc Hcv]].
  destruct (Nat.lt_ge_cases D k) as [Hlt|Hge]; [exact Hlt|exfalso].
  destruct (first_true 0 v) as [r|] eqn:Hf.
  2: { assert (dot c v = false) by (apply dot_all_false; intros j; rewrite (first_true_none v 0 Hf j); apply andb_false_r).
       congruence. }
  destruct (first_true_some v 0 r Hf) as [r' [Hr' [Hvr Hmin]]]. simpl in Hr'. subst r'.
  assert (Hrn : r < n) by (rewrite <- Hv; apply nth_true_lt, Hvr).
  assert (Hzl : length (zeros n) = n) by apply length_zeros.
  assert (Hgood : Good v).
  { apply (dfs_sound D (root_s r) (root_e r) 1); try assumption.
    - unfold root_s. rewrite length_setb. exact Hzl.
    - unfold root_e. rewrite length_map, length_seq. reflexivity.
    - unfold root_s. rewrite wt_setb, wt_zeros; [reflexivity | unfold zeros; rewrite nth_repeat; reflexivity | lia].
    - lia.
    - apply Hroots, Hrn.
    - intros j Hj. unfold root_s in Hj. destruct (Nat.eq_dec j r) as [->|Hne]; [exact Hvr|].
      rewrite nth_setb_other in Hj by exact Hne. unfold zeros in Hj. rewrite nth_repeat in Hj. discriminate.
    - intros j Hj. assert (Hjn : j < n) by (rewrite <- Hv; apply nth_true_lt, Hj).
      unfold root_e. rewrite (nth_map_d (fun j0 => j0 <? r) (seq 0 n) 0 false j) by (rewrite length_seq; exact Hjn).
      rewrite seq_nth by exact Hjn. simpl. apply Nat.ltb_ge.
      destruct (Nat.lt_ge_cases j r) as [Hjr|Hjr]; [|exact Hjr]. rewrite (Hmin j Hjr) in Hj. discriminate.
    - lia. }
  destruct Hgood as [Hall | [y [Hy [Hyk [Hyc Hyw]]]]].
  - rewrite (Hall c Hc) in Hcv. discriminate.
  - pose proof (IH (wt y) ltac:(lia) y eq_refl Hy Hyk Hyc). lia.
Qed.

End Search.

(* ---------- the checker and its soundness ---------- *)
Definition dfs_check (n : nat) (A C : list (list bool)) (mc D : nat) : bool :=
  let cs := cols n A in
  rows_len_ok n A && forallb (fun q => wt (colv A q) <=? mc) (seq 0 n) &&
  forallb (fun r => dfs D A C cs mc D (root_s n r) (root_e n r) (synd A (root_s n r)) 1) (seq 0 n).

Theorem dfs_check_sound : forall n A C mc D, dfs_check n A C mc D = true ->
  forall v, length v = n -> InKer A v -> (exists c, In c C /\ dot c v = true) -> D < wt v.
Proof.
  intros n A C mc D H. unfold dfs_check in H.
  apply andb_true_iff in H as [H Hr]. apply andb_true_iff in H as [Hl Hm].
  apply (dfs_lower n A C mc D).
  - apply rows_len_ok_sound, Hl.
  - intros q Hq. rewrite forallb_forall in Hm. apply Nat.leb_le, Hm, in_seq. lia.
  - intros r Hrn. rewrite forallb_forall in Hr. apply Hr, in_seq. lia.
Qed.

(* With a sector certificate: every kernel vector outside the row space of B has weight > D. *)
Theorem sector_dfs_lower : forall s mc D, cert_ok s = true -> dfs_check (s_n s) (s_A s) (s_C s) mc D = true ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s mc D Hs Hd v Hv Hvk Hnot.
  destruct (cert_sound s Hs) as [_ [_ [_ [_ [Hcomp _]]]]].
  apply (dfs_check_sound _ _ _ mc D Hd v Hv Hvk).
  destruct (existsb (fun c => dot c v) (s_C s)) eqn:E.
  - apply existsb_exists in E. exact E.
  - exfalso. apply Hnot, Hcomp; [exact Hv | exact Hvk|]. intros c Hc. destruct (dot c v) eqn:Hcv; [|reflexivity].
    assert (existsb (fun c0 => dot c0 v) (s_C s) = true) by (apply existsb_exists; exists c; split; assumption).
    congruence.
Qed.

(* ====================================================================================================== *)
(* dfs2: the same search with two improvements, both proved sound here.
   - Packing cut. The unsatisfied checks, restricted to the free qubits (neither in s nor in e), that a greedy
     pass finds pairwise disjoint each need a distinct further qubit (QecCert.disjoint_bound): the branch is cut
     when their number exceeds D - |s|.
   - Branching check. Any unsatisfied check may be branched on; dfs2 takes one with the fewest candidates. *)

(* ---------- restricted supports ---------- *)
Fixpoint restrict (a s e : list bool) : list bool :=
  match a, s, e with
  | x :: a', y :: s', z :: e' => (x && negb y && negb z) :: restrict a' s' e'
  | _, _, _ => []
  end.

Lemma Sub_tail : forall y s x0 x, Sub (y :: s) (x0 :: x) -> Sub s x.
Proof. intros y s x0 x H j Hj. apply (H (S j)), Hj. Qed.

Lemma Disj_tail : forall x0 x z e, Disj (x0 :: x) (z :: e) -> Disj x e.
Proof. intros x0 x z e H j Hj. apply (H (S j)), Hj. Qed.

Lemma dot_restrict : forall a s e x, length s = length a -> length e = length a -> length x = length a ->
  Sub s x -> Disj x e -> dot (restrict a s e) (vadd x s) = dot a (vadd x s).
Proof.
  induction a as [|a0 a IH]; intros [|y s] [|z e] [|x0 x] Hs He Hx HS HD; simpl in *; try discriminate; try reflexivity.
  injection Hs as Hs. injection He as He. injection Hx as Hx.
  rewrite (IH s e x Hs He Hx (Sub_tail _ _ _ _ HS) (Disj_tail _ _ _ _ HD)).
  f_equal. destruct y.
  - assert (x0 = true) by (apply (HS 0); reflexivity). subst x0. simpl. destruct a0, z; reflexivity.
  - destruct x0.
    + assert (z = false) by (apply (HD 0); reflexivity). subst z. destruct a0; reflexivity.
    + destruct a0, z; reflexivity.
Qed.

(* ---------- disjointness facts ---------- *)
Lemma nth_vor : forall a b j, nth j (vor a b) false = nth j a false || nth j b false.
Proof.
  induction a as [|x xs IH]; intros b j.
  - simpl. destruct j; reflexivity.
  - destruct b as [|y ys]; destruct j; simpl.
    + rewrite orb_false_r. reflexivity.
    + rewrite orb_false_r. reflexivity.
    + reflexivity.
    + apply IH.
Qed.

Lemma disj_of_nth : forall a b, (forall j, nth j a false && nth j b false = false) -> disj a b = true.
Proof.
  unfold disj. induction a as [|x xs IH]; intros [|y ys] H; simpl; try reflexivity.
  pose proof (H 0) as H0. simpl in H0. rewrite H0. simpl.
  assert (IH' := IH ys (fun j => H (S j))). apply negb_true_iff in IH'. rewrite IH'. reflexivity.
Qed.

Lemma disj_comm : forall a b, disj a b = disj b a.
Proof.
  intros a b. destruct (disj a b) eqn:E1; destruct (disj b a) eqn:E2; try reflexivity.
  - assert (disj b a = true) by (apply disj_of_nth; intros j; rewrite andb_comm; apply disj_nth, E1). congruence.
  - assert (disj a b = true) by (apply disj_of_nth; intros j; rewrite andb_comm; apply disj_nth, E2). congruence.
Qed.

Lemma disj_vor_l : forall z a b, disj z (vor a b) = true -> disj z a = true.
Proof.
  intros z a b H. apply disj_of_nth. intros j. pose proof (disj_nth z (vor a b) j H) as H'. rewrite nth_vor in H'.
  destruct (nth j z false), (nth j a false), (nth j b false); simpl in *; congruence.
Qed.

Lemma disj_vor_r : forall z a b, disj z (vor a b) = true -> disj z b = true.
Proof.
  intros z a b H. apply disj_of_nth. intros j. pose proof (disj_nth z (vor a b) j H) as H'. rewrite nth_vor in H'.
  destruct (nth j z false), (nth j a false), (nth j b false); simpl in *; congruence.
Qed.

(* ---------- the greedy packing ---------- *)
Fixpoint pack_list (rs : list (list bool)) (used : list bool) : list (list bool) :=
  match rs with
  | [] => []
  | r :: rs' => if disj r used then r :: pack_list rs' (vor r used) else pack_list rs' used
  end.

Lemma pack_list_in : forall rs used z, In z (pack_list rs used) -> In z rs /\ disj z used = true.
Proof.
  induction rs as [|r rs IH]; intros used z H; simpl in H; [contradiction|].
  destruct (disj r used) eqn:E.
  - destruct H as [<- | H].
    + split; [left; reflexivity | exact E].
    + destruct (IH _ _ H) as [Hin Hd]. split; [right; exact Hin | apply (disj_vor_r _ _ _ Hd)].
  - destruct (IH _ _ H) as [Hin Hd]. split; [right; exact Hin | exact Hd].
Qed.

Lemma pack_list_disj : forall rs used, pairwise_disj (pack_list rs used) = true.
Proof.
  induction rs as [|r rs IH]; intros used; simpl; [reflexivity|].
  destruct (disj r used) eqn:E; [|apply IH].
  simpl. rewrite IH, andb_true_r. apply forallb_forall. intros z Hz.
  destruct (pack_list_in _ _ _ Hz) as [_ Hd]. rewrite disj_comm. apply (disj_vor_l _ _ _ Hd).
Qed.

(* ---------- the unsatisfied checks, restricted ---------- *)
Fixpoint unsat_rs (A : list (list bool)) (sy s e : list bool) : list (list bool) :=
  match A, sy with
  | a :: A', b :: sy' => if b then restrict a s e :: unsat_rs A' sy' s e else unsat_rs A' sy' s e
  | _, _ => []
  end.

Lemma unsat_rs_in : forall A sy s e z, In z (unsat_rs A sy s e) ->
  exists i, i < length A /\ nth i sy false = true /\ z = restrict (nth i A []) s e.
Proof.
  induction A as [|a A IH]; intros [|b sy] s e z H; simpl in H; try contradiction.
  assert (Hrest : In z (unsat_rs A sy s e) -> exists i, i < length (a :: A) /\ nth i (b :: sy) false = true /\ z = restrict (nth i (a :: A) []) s e).
  { intros Hz. destruct (IH sy s e z Hz) as [i [Hi [Hb Hz']]]. exists (S i). simpl. split; [lia|]. split; assumption. }
  destruct b; [|apply Hrest, H].
  destruct H as [<- | H]; [|apply Hrest, H].
  exists 0. simpl. split; [lia|]. split; reflexivity.
Qed.

(* ---------- choice of the branching check: fewest candidates ---------- *)
Fixpoint choose_aux (j : nat) (A : list (list bool)) (sy s e : list bool) (best : option (nat * nat)) : option (nat * nat) :=
  match A, sy with
  | a :: A', b :: sy' =>
      let best' :=
        if b then
          let k := length (cands 0 a s e) in
          match best with
          | None => Some (j, k)
          | Some (i0, k0) => if k <? k0 then Some (j, k) else best
          end
        else best in
      choose_aux (S j) A' sy' s e best'
  | _, _ => best
  end.

Definition choose (A : list (list bool)) (sy s e : list bool) : option nat :=
  match choose_aux 0 A sy s e None with None => None | Some (i, _) => Some i end.

Lemma choose_aux_some : forall A j sy s e best i k, choose_aux j A sy s e best = Some (i, k) ->
  best = Some (i, k) \/ (exists m, m < length A /\ i = j + m /\ nth m sy false = true).
Proof.
  induction A as [|a A IH]; intros j [|b sy] s e best i k H; simpl in H; try (left; exact H).
  destruct b.
  - destruct best as [[i0 k0]|].
    + destruct (length (cands 0 a s e) <? k0).
      * destruct (IH _ _ _ _ _ _ _ H) as [E | [m [Hm [Hi Hb]]]].
        { injection E as <- <-. right. exists 0. simpl. split; [lia|]. split; [lia | reflexivity]. }
        { right. exists (S m). simpl. split; [lia|]. split; [lia | exact Hb]. }
      * destruct (IH _ _ _ _ _ _ _ H) as [E | [m [Hm [Hi Hb]]]].
        { left. exact E. }
        { right. exists (S m). simpl. split; [lia|]. split; [lia | exact Hb]. }
    + destruct (IH _ _ _ _ _ _ _ H) as [E | [m [Hm [Hi Hb]]]].
      { injection E as <- <-. right. exists 0. simpl. split; [lia|]. split; [lia | reflexivity]. }
      { right. exists (S m). simpl. split; [lia|]. split; [lia | exact Hb]. }
  - destruct (IH _ _ _ _ _ _ _ H) as [E | [m [Hm [Hi Hb]]]].
    { left. exact E. }
    { right. exists (S m). simpl. split; [lia|]. split; [lia | exact Hb]. }
Qed.

Lemma choose_aux_none : forall A j sy s e best, choose_aux j A sy s e best = None ->
  best = None /\ forall m, m < length A -> nth m sy false = false.
Proof.
  induction A as [|a A IH]; intros j [|b sy] s e best H; simpl in H.
  - split; [exact H | intros m Hm; simpl in Hm; lia].
  - split; [exact H | intros m Hm; simpl in Hm; lia].
  - split; [exact H | intros m Hm]. destruct m; reflexivity.
  - destruct b.
    + exfalso. destruct best as [[i0 k0]|].
      * destruct (length (cands 0 a s e) <? k0); apply IH in H; destruct H as [H _]; discriminate.
      * apply IH in H. destruct H as [H _]. discriminate.
    + destruct (IH _ _ _ _ _ H) as [H1 H2]. split; [exact H1|]. intros [|m] Hm; simpl; [reflexivity|]. apply H2. simpl in Hm. lia.
Qed.

Lemma choose_some : forall A sy s e i, choose A sy s e = Some i -> i < length A /\ nth i sy false = true.
Proof.
  intros A sy s e i H. unfold choose in H. destruct (choose_aux 0 A sy s e None) as [[i0 k]|] eqn:E; [|discriminate].
  injection H as <-. destruct (choose_aux_some _ _ _ _ _ _ _ _ E) as [E' | [m [Hm [-> Hb]]]]; [discriminate|].
  simpl. split; assumption.
Qed.

Lemma choose_none : forall A sy s e, choose A sy s e = None -> forall m, m < length A -> nth m sy false = false.
Proof.
  intros A sy s e H. unfold choose in H. destruct (choose_aux 0 A sy s e None) as [[i0 k]|] eqn:E; [discriminate|].
  apply (choose_aux_none _ _ _ _ _ _ E).
Qed.

(* ---------- the search ---------- *)
Fixpoint dfs2 (fuel : nat) (A C cols : list (list bool)) (mc D : nat) (s e sy : list bool) (w : nat) : bool :=
  match choose A sy s e with
  | None => forallb (fun c => negb (dot c s)) C
  | Some i =>
      if mc * (D - w) <? wt sy then true else
      if D - w <? length (pack_list (unsat_rs A sy s e) (zeros (length s))) then true else
      match fuel with
      | 0 => false
      | S f => go (fun q e' => dfs2 f A C cols mc D (setb q s) e' (vadd sy (nth q cols [])) (S w))
                  (cands 0 (nth i A []) s e) e
      end
  end.

Section Search2.
Variables (n : nat) (A C : list (list bool)) (mc D : nat).
Hypothesis HA : forall a, In a A -> length a = n.
Hypothesis Hmc : forall q, q < n -> wt (colv A q) <= mc.

Lemma pack_bound : forall s e x, length s = n -> length e = n -> length x = n -> InKer A x -> Sub s x -> Disj x e ->
  length (pack_list (unsat_rs A (synd A s) s e) (zeros n)) <= wt (vadd x s).
Proof using HA.
  intros s e x Hs He Hx Hxk Hsub Hd.
  apply disjoint_bound; [apply pack_list_disj|].
  intros z Hz. destruct (pack_list_in _ _ _ Hz) as [Hin _].
  destruct (unsat_rs_in _ _ _ _ _ Hin) as [i [Hi [Hb ->]]].
  rewrite (nth_synd A) in Hb.
  assert (Ha : In (nth i A []) A) by (apply nth_In, Hi).
  assert (Hal : length (nth i A []) = n) by (apply HA, Ha).
  rewrite (dot_restrict (nth i A []) s e x); try (rewrite Hal; assumption); try assumption.
  rewrite dot_vadd, (Hxk _ Ha), Hb. reflexivity.
Qed.

Lemma dfs2_sound : forall fuel s e w, length s = n -> length e = n -> w = wt s -> 0 < w ->
  dfs2 fuel A C (cols n A) mc D s e (synd A s) w = true ->
  forall x, length x = n -> InKer A x -> Sub s x -> Disj x e -> wt x <= D -> Good n A C x.
Proof using HA Hmc.
  induction fuel as [|f IH]; intros s e w Hs He Hw Hw0 Hdfs x Hx Hxk Hsub Hd HxD;
    simpl in Hdfs; destruct (choose A (synd A s) s e) as [i|] eqn:Hch.
  (* zero syndrome *)
  all: assert (Hzero : choose A (synd A s) s e = None -> forallb (fun c => negb (dot c s)) C = true -> Good n A C x)
    by (intros Hn Hc;
        assert (Hsk : InKer A s) by (intros a Ha; destruct (In_nth A a [] Ha) as [k [Hk <-]];
                                      rewrite <- (nth_synd A); apply (choose_none _ _ _ _ Hn k Hk));
        destruct (existsb (fun c => dot c x) C) eqn:Ex;
        [ right; apply existsb_exists in Ex as [c [Hc' Hcx]];
          exists (vadd x s); split; [rewrite length_vadd; lia|]; split; [apply InKer_vadd; assumption|];
          split; [exists c; split; [exact Hc'|]; rewrite dot_vadd, Hcx;
                  rewrite forallb_forall in Hc; specialize (Hc c Hc'); apply negb_true_iff in Hc; rewrite Hc; reflexivity|];
          rewrite (wt_sub x s) by (try lia; assumption); lia
        | left; intros c Hc'; destruct (dot c x) eqn:Hcx; [|reflexivity];
          assert (existsb (fun c0 => dot c0 x) C = true) by (apply existsb_exists; exists c; split; assumption);
          congruence ]).
  all: try (apply Hzero; [exact Hch | exact Hdfs]).
  (* the counting cut *)
  all: assert (Hcut : mc * (D - w) <? wt (synd A s) = true -> False)
    by (intros Hlt; apply Nat.ltb_lt in Hlt;
        assert (Hsy : synd A (vadd x s) = synd A s)
          by (unfold synd; apply map_ext_in; intros a Ha; rewrite dot_vadd, (Hxk a Ha); reflexivity);
        pose proof (synd_count A mc n Hmc (wt (vadd x s)) (vadd x s) eq_refl ltac:(rewrite length_vadd; lia)) as Hc;
        rewrite Hsy in Hc; rewrite (wt_sub x s) in HxD by (try lia; assumption);
        assert (Hnot : ~ wt (vadd x s) <= D - w)
          by (intros Hle; pose proof (Nat.mul_le_mono_l _ _ mc Hle); lia);
        lia).
  all: destruct (mc * (D - w) <? wt (synd A s)) eqn:Hlt; [exfalso; apply Hcut; reflexivity|].
  (* the packing cut *)
  all: assert (Hpack : D - w <? length (pack_list (unsat_rs A (synd A s) s e) (zeros (length s))) = true -> False)
    by (intros Hlt2; apply Nat.ltb_lt in Hlt2; rewrite Hs in Hlt2;
        pose proof (pack_bound s e x Hs He Hx Hxk Hsub Hd) as Hpb;
        rewrite (wt_sub x s) in HxD by (try lia; assumption); lia).
  all: destruct (D - w <? length (pack_list (unsat_rs A (synd A s) s e) (zeros (length s)))) eqn:Hlt2;
    [exfalso; apply Hpack; reflexivity|]; try discriminate.
  (* branch *)
  destruct (choose_some _ _ _ _ _ Hch) as [HiA Hi].
  rewrite (nth_synd A) in Hi. set (a := nth i A []) in *.
  assert (Ha : In a A) by (apply nth_In, HiA).
  assert (Hal : length a = n) by (apply HA, Ha).
  set (P := fun x : list bool => length x = n -> InKer A x -> Sub s x -> wt x <= D -> Good n A C x).
  apply (go_sound P _ (cands 0 a s e) e Hdfs); [| | exact Hd | exact Hx | exact Hxk | exact Hsub | exact HxD].
  - intros q e' Hq Hle' Hrec x' Hxq Hd' Hx' Hxk' Hsub' HxD'.
    destruct (cands_sound a s e 0 q Hq) as [i' [Hq' [Hql Hsq]]]. simpl in Hq'. subst i'.
    rewrite (synd_setb n A s q Hs ltac:(lia) Hsq) in Hrec.
    apply (IH (setb q s) e' (S w)); try assumption.
    + rewrite length_setb. exact Hs.
    + lia.
    + rewrite wt_setb by (try lia; assumption). lia.
    + lia.
    + intros j Hj. destruct (Nat.eq_dec j q) as [->|Hne]; [exact Hxq|].
      rewrite nth_setb_other in Hj by exact Hne. apply Hsub', Hj.
  - assert (Hax : dot a (vadd x s) = true) by (rewrite dot_vadd, (Hxk a Ha), Hi; reflexivity).
    destruct (dot_true_exists a (vadd x s) Hax) as [j Hj]. apply andb_true_iff in Hj as [Haj Hxj].
    rewrite nth_vadd in Hxj.
    destruct (nth j s false) eqn:Hsj; [rewrite (Hsub j Hsj) in Hxj; discriminate|].
    rewrite xorb_false_r in Hxj.
    exists j. split; [|exact Hxj].
    apply (cands_complete a s e 0 j); try lia; try assumption. apply Hd, Hxj.
Qed.

Theorem dfs2_lower : forall (Hroots : forall r, r < n ->
    dfs2 D A C (cols n A) mc D (root_s n r) (root_e n r) (synd A (root_s n r)) 1 = true),
  forall v, length v = n -> InKer A v -> (exists c, In c C /\ dot c v = true) -> D < wt v.
Proof using HA Hmc.
  intros Hroots v. remember (wt v) as k eqn:Hk. revert v Hk.
  induction k as [k IH] using lt_wf_ind. intros v Hk Hv Hvk [c [Hc Hcv]].
  destruct (Nat.lt_ge_cases D k) as [Hlt|Hge]; [exact Hlt|exfalso].
  destruct (first_true 0 v) as [r|] eqn:Hf.
  2: { assert (dot c v = false) by (apply dot_all_false; intros j; rewrite (first_true_none v 0 Hf j); apply andb_false_r).
       congruence. }
  destruct (first_true_some v 0 r Hf) as [r' [Hr' [Hvr Hmin]]]. simpl in Hr'. subst r'.
  assert (Hrn : r < n) by (rewrite <- Hv; apply nth_true_lt, Hvr).
  assert (Hzl : length (zeros n) = n) by apply length_zeros.
  assert (Hgood : Good n A C v).
  { apply (dfs2_sound D (root_s n r) (root_e n r) 1); try assumption.
    - unfold root_s. rewrite length_setb. exact Hzl.
    - unfold root_e. rewrite length_map, length_seq. reflexivity.
    - unfold root_s. rewrite wt_setb, wt_zeros; [reflexivity | unfold zeros; rewrite nth_repeat; reflexivity | lia].
    - lia.
    - apply Hroots, Hrn.
    - intros j Hj. unfold root_s in Hj. destruct (Nat.eq_dec j r) as [->|Hne]; [exact Hvr|].
      rewrite nth_setb_other in Hj by exact Hne. unfold zeros in Hj. rewrite nth_repeat in Hj. discriminate.
    - intros j Hj. assert (Hjn : j < n) by (rewrite <- Hv; apply nth_true_lt, Hj).
      unfold root_e. rewrite (nth_map_d (fun j0 => j0 <? r) (seq 0 n) 0 false j) by (rewrite length_seq; exact Hjn).
      rewrite seq_nth by exact Hjn. simpl. apply Nat.ltb_ge.
      destruct (Nat.lt_ge_cases j r) as [Hjr|Hjr]; [|exact Hjr]. rewrite (Hmin j Hjr) in Hj. discriminate.
    - lia. }
  destruct Hgood as [Hall | [y [Hy [Hyk [Hyc Hyw]]]]].
  - rewrite (Hall c Hc) in Hcv. discriminate.
  - pose proof (IH (wt y) ltac:(lia) y eq_refl Hy Hyk Hyc). lia.
Qed.
End Search2.

Definition dfs2_check (n : nat) (A C : list (list bool)) (mc D : nat) : bool :=
  let cs := cols n A in
  rows_len_ok n A && forallb (fun q => wt (colv A q) <=? mc) (seq 0 n) &&
  forallb (fun r => dfs2 D A C cs mc D (root_s n r) (root_e n r) (synd A (root_s n r)) 1) (seq 0 n).

Theorem dfs2_check_sound : forall n A C mc D, dfs2_check n A C mc D = true ->
  forall v, length v = n -> InKer A v -> (exists c, In c C /\ dot c v = true) -> D < wt v.
Proof.
  intros n A C mc D H. unfold dfs2_check in H.
  apply andb_true_iff in H as [H Hr]. apply andb_true_iff in H as [Hl Hm].
  apply (dfs2_lower n A C mc D).
  - apply rows_len_ok_sound, Hl.
  - intros q Hq. rewrite forallb_forall in Hm. apply Nat.leb_le, Hm, in_seq. lia.
  - intros r Hrn. rewrite forallb_forall in Hr. apply Hr, in_seq. lia.
Qed.

Theorem sector_dfs2_lower : forall s mc D, cert_ok s = true -> dfs2_check (s_n s) (s_A s) (s_C s) mc D = true ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s mc D Hs Hd v Hv Hvk Hnot.
  destruct (cert_sound s Hs) as [_ [_ [_ [_ [Hcomp _]]]]].
  apply (dfs2_check_sound _ _ _ mc D Hd v Hv Hvk).
  destruct (existsb (fun c => dot c v) (s_C s)) eqn:E.
  - apply existsb_exists in E. exact E.
  - exfalso. apply Hnot, Hcomp; [exact Hv | exact Hvk|]. intros c Hc. destruct (dot c v) eqn:Hcv; [|reflexivity].
    assert (existsb (fun c0 => dot c0 v) (s_C s) = true) by (apply existsb_exists; exists c; split; assumption).
    congruence.
Qed.

Print Assumptions dfs_check_sound.
Print Assumptions sector_dfs_lower.
Print Assumptions dfs2_check_sound.
Print Assumptions sector_dfs2_lower.
