(* QecSym: the QecDfs search from a few roots, using code automorphisms. Coq 8.20, standard library only.

   Data: a list P of qubit permutations (p, q), q the inverse of p, each preserving the rows of A and of B
   (q maps every row of A to a row of A and every row of B to a row of B); a class map cls preserved by every
   p; one root per class, every qubit j being p (root (cls j)) for some p in P. The search from root t excludes
   the qubits of the classes below t.

   Why it suffices: a lightest kernel vector v outside the row space of B, with a qubit j of the least class t,
   maps under the p with p (root t) = j to x = v o p, which has the same weight, is again in the kernel and
   outside the row space, holds the root and meets no qubit of a class below t. The search from root t shows x
   is not such a lightest vector, a contradiction. *)
From QecCert Require Import QecCert QecDfs.
From Coq Require Import NArith List Bool Arith Lia Permutation.
Import ListNotations.

Definition pv (n : nat) (p : nat -> nat) (v : list bool) : list bool := map (fun i => nth (p i) v false) (seq 0 n).

Lemma length_pv : forall n p v, length (pv n p v) = n.
Proof. intros. unfold pv. rewrite length_map, length_seq. reflexivity. Qed.

Lemma nth_pv : forall n p v i, i < n -> nth i (pv n p v) false = nth (p i) v false.
Proof.
  intros n p v i Hi. unfold pv. rewrite (nth_map_d (fun i0 => nth (p i0) v false) (seq 0 n) 0 false i)
    by (rewrite length_seq; exact Hi).
  rewrite seq_nth by exact Hi. reflexivity.
Qed.

(* ---------- sums and counts over a permuted index list ---------- *)
Definition xsum (l : list bool) : bool := fold_right xorb false l.

Lemma xsum_perm : forall l l', Permutation l l' -> xsum l = xsum l'.
Proof.
  induction 1 as [| x l l' H IH | x y l | l l' l'' H1 IH1 H2 IH2]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
  - rewrite <- !xorb_assoc, (xorb_comm y x). reflexivity.
  - congruence.
Qed.

Lemma filter_len_perm : forall (f : nat -> bool) l l', Permutation l l' -> length (filter f l) = length (filter f l').
Proof.
  intros f. induction 1 as [| x l l' H IH | x y l | l l' l'' H1 IH1 H2 IH2]; simpl.
  - reflexivity.
  - destruct (f x); simpl; rewrite IH; reflexivity.
  - destruct (f x), (f y); reflexivity.
  - congruence.
Qed.

Lemma map_seq_succ : forall {T} (f : nat -> T) m, map f (seq 1 m) = map (fun i => f (S i)) (seq 0 m).
Proof. intros T f m. rewrite <- seq_shift, map_map. reflexivity. Qed.

Lemma map_nth_seq : forall v, map (fun i => nth i v false) (seq 0 (length v)) = v.
Proof.
  induction v as [|x v IH]; [reflexivity|]. simpl. f_equal. rewrite map_seq_succ. exact IH.
Qed.

Lemma dot_xsum : forall a v, length a = length v ->
  dot a v = xsum (map (fun i => nth i a false && nth i v false) (seq 0 (length a))).
Proof.
  induction a as [|x a IH]; intros [|y v] H; simpl in *; try discriminate; [reflexivity|].
  injection H as H. rewrite map_seq_succ. simpl. rewrite (IH v H). reflexivity.
Qed.

Lemma wt_filter : forall (g : nat -> bool) l, wt (map g l) = length (filter g l).
Proof. unfold wt. intros g. induction l as [|x l IH]; simpl; [reflexivity|]. destruct (g x); simpl; rewrite IH; reflexivity. Qed.

Lemma wt_count : forall v, wt v = length (filter (fun i => nth i v false) (seq 0 (length v))).
Proof. intros v. rewrite <- wt_filter, map_nth_seq. reflexivity. Qed.

Section Perm.
Variables (n : nat) (p q : nat -> nat).
Hypothesis Hp : forall i, i < n -> p i < n.
Hypothesis Hq : forall i, i < n -> q i < n.
Hypothesis Hqp : forall i, i < n -> q (p i) = i.
Hypothesis Hpq : forall i, i < n -> p (q i) = i.

Lemma perm_seq : Permutation (map p (seq 0 n)) (seq 0 n).
Proof using Hp Hq Hqp Hpq.
  apply NoDup_Permutation; [| apply seq_NoDup |].
  - apply (proj2 (NoDup_nth (map p (seq 0 n)) 0)). rewrite length_map, length_seq. intros i j Hi Hj Heq.
    rewrite !(nth_map_d p (seq 0 n) 0 0) in Heq by (rewrite length_seq; lia).
    rewrite !seq_nth in Heq by lia. simpl in Heq. rewrite <- (Hqp i Hi), <- (Hqp j Hj), Heq. reflexivity.
  - intros x. rewrite in_map_iff, in_seq. split.
    + intros [i [<- Hi]]. apply in_seq in Hi. split; [lia|]. apply Hp. lia.
    + intros [_ Hx]. exists (q x). split; [apply Hpq, Hx|]. apply in_seq. split; [lia|]. apply Hq, Hx.
Qed.

Lemma wt_pv : forall v, length v = n -> wt (pv n p v) = wt v.
Proof using Hp Hq Hqp Hpq.
  intros v Hv. unfold pv. rewrite <- (map_map p (fun j => nth j v false)), wt_filter, wt_count, Hv.
  apply filter_len_perm, perm_seq.
Qed.

Lemma dot_pv : forall a v, length a = n -> length v = n -> dot (pv n p a) (pv n p v) = dot a v.
Proof using Hp Hq Hqp Hpq.
  intros a v Ha Hv. rewrite dot_xsum by (rewrite !length_pv; reflexivity). rewrite (dot_xsum a v) by lia.
  rewrite length_pv, Ha.
  rewrite (map_ext_in _ (fun i => nth (p i) a false && nth (p i) v false)).
  2: { intros i Hi. apply in_seq in Hi. rewrite !nth_pv by lia. reflexivity. }
  rewrite <- (map_map p (fun j => nth j a false && nth j v false)).
  apply xsum_perm, Permutation_map, perm_seq.
Qed.

Lemma pv_pv : forall v, length v = n -> pv n p (pv n q v) = v.
Proof using Hp Hq Hqp Hpq.
  intros v Hv. apply (vec_ext n); [apply length_pv | exact Hv |]. intros j Hj.
  rewrite !nth_pv by (try apply Hp; lia). rewrite Hqp by exact Hj. reflexivity.
Qed.

Lemma pv_pv' : forall v, length v = n -> pv n q (pv n p v) = v.
Proof using Hp Hq Hqp Hpq.
  intros v Hv. apply (vec_ext n); [apply length_pv | exact Hv |]. intros j Hj.
  rewrite !nth_pv by (try apply Hq; lia). rewrite Hpq by exact Hj. reflexivity.
Qed.
End Perm.

Lemma vadd_map2' : forall {T} (f g : T -> bool) l, vadd (map f l) (map g l) = map (fun x => xorb (f x) (g x)) l.
Proof. intros T f g. induction l as [|x l IH]; simpl; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma pv_vadd : forall n q a b, pv n q (vadd a b) = vadd (pv n q a) (pv n q b).
Proof. intros. unfold pv. rewrite vadd_map2'. apply map_ext. intros i. apply nth_vadd. Qed.

Lemma pv_zeros : forall n q, (forall i, i < n -> q i < n) -> pv n q (zeros n) = zeros n.
Proof.
  intros n q Hq. apply (vec_ext n); [apply length_pv | apply repeat_length |]. intros j Hj.
  rewrite nth_pv by exact Hj. unfold zeros. rewrite !nth_repeat. reflexivity.
Qed.

Lemma pv_lincomb : forall n q, (forall i, i < n -> q i < n) ->
  forall cs R, pv n q (lincomb n cs R) = lincomb n cs (map (pv n q) R).
Proof.
  intros n q Hq. induction cs as [|c cs IH]; intros [|r R]; simpl; try apply pv_zeros; try exact Hq.
  destruct c; [rewrite pv_vadd, IH; reflexivity | apply IH].
Qed.

Lemma row_in_rowspace : forall n R r, RowsLen n R -> In r R -> InRowSpace n R r.
Proof.
  intros n R. induction R as [|r0 R IH]; intros r HR Hr; [contradiction|].
  destruct Hr as [<- | Hr].
  - exists [true]. simpl. symmetry. apply vadd_zeros_r, HR. left. reflexivity.
  - destruct (IH r (fun y Hy => HR y (or_intror Hy)) Hr) as [cs Hcs]. exists (false :: cs). simpl. exact Hcs.
Qed.

Lemma min_class : forall (cls : nat -> nat) n v m j, cls j = m -> j < n -> nth j v false = true ->
  exists j0, j0 < n /\ nth j0 v false = true /\ forall j', j' < n -> nth j' v false = true -> cls j0 <= cls j'.
Proof.
  intros cls n v m. induction m as [m IH] using lt_wf_ind. intros j Hm Hj Hv.
  destruct (existsb (fun j' => nth j' v false && (cls j' <? cls j)) (seq 0 n)) eqn:E.
  - apply existsb_exists in E as [j' [Hin Hc]]. apply andb_true_iff in Hc as [Hv' Hlt].
    apply Nat.ltb_lt in Hlt. apply in_seq in Hin.
    apply (IH (cls j')) with (j := j'); [lia | reflexivity | lia | exact Hv'].
  - exists j. split; [exact Hj|]. split; [exact Hv|]. intros j' Hj' Hv'.
    destruct (Nat.le_gt_cases (cls j) (cls j')) as [Hle|Hgt]; [exact Hle|]. exfalso.
    assert (existsb (fun j0 => nth j0 v false && (cls j0 <? cls j)) (seq 0 n) = true).
    { apply existsb_exists. exists j'. split; [apply in_seq; lia|]. rewrite Hv'. simpl. apply Nat.ltb_lt. exact Hgt. }
    congruence.
Qed.

(* ---------- automorphisms ---------- *)
Definition AutProp (n : nat) (A B : list (list bool)) (cls : nat -> nat) (pq : (nat -> nat) * (nat -> nat)) : Prop :=
  (forall i, i < n -> fst pq i < n) /\ (forall i, i < n -> snd pq i < n) /\
  (forall i, i < n -> snd pq (fst pq i) = i) /\ (forall i, i < n -> fst pq (snd pq i) = i) /\
  (forall a, In a A -> In (pv n (snd pq) a) A) /\ (forall b, In b B -> In (pv n (snd pq) b) B) /\
  (forall i, i < n -> cls (fst pq i) = cls i).

Definition perm_ok (n : nat) (pq : (nat -> nat) * (nat -> nat)) : bool :=
  forallb (fun i => (fst pq i <? n) && (snd pq i <? n) && (snd pq (fst pq i) =? i) && (fst pq (snd pq i) =? i))
          (seq 0 n).
Definition rows_closed (n : nat) (q : nat -> nat) (R : list (list bool)) : bool :=
  forallb (fun r => existsb (beq_list (pv n q r)) R) R.
Definition aut_check (n : nat) (A B : list (list bool)) (cls : nat -> nat) (pq : (nat -> nat) * (nat -> nat)) : bool :=
  perm_ok n pq && rows_closed n (snd pq) A && rows_closed n (snd pq) B &&
  forallb (fun i => cls (fst pq i) =? cls i) (seq 0 n).

Lemma forallb_seq : forall (f : nat -> bool) m i, forallb f (seq 0 m) = true -> i < m -> f i = true.
Proof. intros f m i H Hi. rewrite forallb_forall in H. apply H, in_seq. lia. Qed.

Lemma aut_check_sound : forall n A B cls pq, aut_check n A B cls pq = true -> AutProp n A B cls pq.
Proof.
  intros n A B cls pq HP. unfold aut_check in HP.
  apply andb_true_iff in HP as [HP Hc]. apply andb_true_iff in HP as [HP HcB].
  apply andb_true_iff in HP as [Hpo HcA].
  assert (Hi : forall i, i < n -> (fst pq i <? n) && (snd pq i <? n) && (snd pq (fst pq i) =? i) &&
                                (fst pq (snd pq i) =? i) = true) by (intros i Hi; apply (forallb_seq _ n i Hpo Hi)).
  assert (Hcl : forall R, rows_closed n (snd pq) R = true -> forall r, In r R -> In (pv n (snd pq) r) R).
  { intros R HR r Hr. unfold rows_closed in HR. rewrite forallb_forall in HR. pose proof (HR r Hr) as Hex.
    apply existsb_exists in Hex as [r' [Hr' He]]. apply beq_list_eq in He. rewrite He. exact Hr'. }
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - intros i Hn. specialize (Hi i Hn). repeat (apply andb_true_iff in Hi as [Hi ?]). apply Nat.ltb_lt. assumption.
  - intros i Hn. specialize (Hi i Hn). repeat (apply andb_true_iff in Hi as [Hi ?]). apply Nat.ltb_lt. assumption.
  - intros i Hn. specialize (Hi i Hn). repeat (apply andb_true_iff in Hi as [Hi ?]). apply Nat.eqb_eq. assumption.
  - intros i Hn. specialize (Hi i Hn). repeat (apply andb_true_iff in Hi as [Hi ?]). apply Nat.eqb_eq. assumption.
  - apply Hcl, HcA.
  - apply Hcl, HcB.
  - intros i Hn. apply Nat.eqb_eq, (forallb_seq _ n i Hc Hn).
Qed.

(* products of checked generators are automorphisms *)
Definition idpq : (nat -> nat) * (nat -> nat) := (fun i => i, fun i => i).
Definition comp (a b : (nat -> nat) * (nat -> nat)) : (nat -> nat) * (nat -> nat) :=
  (fun i => fst a (fst b i), fun i => snd b (snd a i)).
Fixpoint evalw (gens : list ((nat -> nat) * (nat -> nat))) (w : list nat) : (nat -> nat) * (nat -> nat) :=
  match w with [] => idpq | k :: w' => comp (nth k gens idpq) (evalw gens w') end.

Lemma pv_id : forall n v, length v = n -> pv n (fun i => i) v = v.
Proof. intros n v <-. apply map_nth_seq. Qed.

Lemma pv_comp : forall n q1 q2 r, (forall i, i < n -> q1 i < n) -> pv n (fun i => q2 (q1 i)) r = pv n q1 (pv n q2 r).
Proof.
  intros n q1 q2 r Hq1. apply (vec_ext n); [apply length_pv | apply length_pv |]. intros j Hj.
  rewrite !nth_pv by (try apply Hq1; lia). reflexivity.
Qed.

Lemma aut_id : forall n A B cls, RowsLen n A -> RowsLen n B -> AutProp n A B cls idpq.
Proof.
  intros n A B cls HA HB. unfold AutProp, idpq; simpl.
  split; [auto|]. split; [auto|]. split; [auto|]. split; [auto|].
  split; [intros a Ha; rewrite pv_id by (apply HA, Ha); exact Ha|].
  split; [intros b Hb; rewrite pv_id by (apply HB, Hb); exact Hb|]. auto.
Qed.

Lemma aut_comp : forall n A B cls a b, AutProp n A B cls a -> AutProp n A B cls b -> AutProp n A B cls (comp a b).
Proof.
  intros n A B cls a b [Ha1 [Ha2 [Ha3 [Ha4 [Ha5 [Ha6 Ha7]]]]]] [Hb1 [Hb2 [Hb3 [Hb4 [Hb5 [Hb6 Hb7]]]]]].
  unfold AutProp, comp; simpl.
  split; [intros i Hi; apply Ha1, Hb1, Hi|].
  split; [intros i Hi; apply Hb2, Ha2, Hi|].
  split; [intros i Hi; rewrite Ha3 by (apply Hb1, Hi); apply Hb3, Hi|].
  split; [intros i Hi; rewrite Hb4 by (apply Ha2, Hi); apply Ha4, Hi|].
  split; [intros r Hr; rewrite (pv_comp n (snd a) (snd b) r Ha2); apply Ha5, Hb5, Hr|].
  split; [intros r Hr; rewrite (pv_comp n (snd a) (snd b) r Ha2); apply Ha6, Hb6, Hr|].
  intros i Hi. rewrite Ha7 by (apply Hb1, Hi). apply Hb7, Hi.
Qed.

Lemma aut_evalw : forall n A B cls gens, RowsLen n A -> RowsLen n B ->
  (forall pq, In pq gens -> AutProp n A B cls pq) -> forall w, AutProp n A B cls (evalw gens w).
Proof.
  intros n A B cls gens HA HB Hg. induction w as [|k w IH]; simpl; [apply aut_id; assumption|].
  apply aut_comp; [|exact IH].
  destruct (Nat.lt_ge_cases k (length gens)) as [Hk|Hk]; [apply Hg, nth_In, Hk|].
  rewrite nth_overflow by exact Hk. apply aut_id; assumption.
Qed.

(* ---------- the core theorem, over any list of automorphisms ---------- *)
Theorem sym_core : forall s mc D (P : list ((nat -> nat) * (nat -> nat))) cls roots, cert_ok s = true ->
  RowsLen (s_n s) (s_A s) -> RowsLen (s_n s) (s_B s) ->
  (forall q, q < s_n s -> wt (colv (s_A s) q) <= mc) ->
  (forall pq, In pq P -> AutProp (s_n s) (s_A s) (s_B s) cls pq) ->
  (forall j, j < s_n s -> cls j < length roots /\ exists pq, In pq P /\ fst pq (nth (cls j) roots 0) = j) ->
  (forall t, t < length roots -> nth t roots 0 < s_n s /\
     dfs D (s_A s) (s_C s) (cols (s_n s) (s_A s)) mc D (root_s (s_n s) (nth t roots 0))
         (map (fun i => cls i <? t) (seq 0 (s_n s))) (synd (s_A s) (root_s (s_n s) (nth t roots 0))) 1 = true) ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s mc D P cls roots Hs HAl HBl Hmc' HP' Hreach Hrun.
  destruct (cert_sound s Hs) as [_ [_ [HCB [_ [Hcomp _]]]]].
  set (n := s_n s) in *. set (A := s_A s) in *. set (B := s_B s) in *. set (C := s_C s) in *.
  intros v. remember (wt v) as k eqn:Hk. revert v Hk.
  induction k as [k IH] using lt_wf_ind. intros v Hk Hv Hvk Hnot.
  destruct (Nat.lt_ge_cases D k) as [Hlt|Hge]; [exact Hlt|exfalso].
  destruct (first_true 0 v) as [j|] eqn:Hf.
  2: { apply Hnot. replace v with (zeros n); [apply rowspace_zeros|].
       apply (vec_ext n); [apply repeat_length | exact Hv |]. intros j Hj.
       unfold zeros. rewrite nth_repeat, (first_true_none v 0 Hf j). reflexivity. }
  destruct (first_true_some v 0 j Hf) as [j' [Hj' [Hvj _]]]. simpl in Hj'. subst j'.
  assert (Hjn : j < n) by (rewrite <- Hv; apply nth_true_lt, Hvj).
  destruct (min_class cls n v (cls j) j eq_refl Hjn Hvj) as [j0 [Hj0n [Hvj0 Hmin]]].
  set (t := cls j0).
  destruct (Hreach j0 Hj0n) as [Ht [pq [Hpq Hpr]]].
  destruct (HP' pq Hpq) as [Hp [Hq [Hqp [Hpq' [HAq [HBq Hcls]]]]]].
  set (r := nth t roots 0) in *. set (p := fst pq) in *. set (q := snd pq) in *.
  destruct (Hrun t Ht) as [Hrn Hdfs].
  set (x := pv n p v).
  assert (Hxl : length x = n) by apply length_pv.
  assert (Hxw : wt x = wt v) by (apply (wt_pv n p q); assumption).
  assert (Hxk : InKer A x).
  { intros a Ha. assert (Hal : length a = n) by (apply HAl, Ha).
    rewrite <- (pv_pv n p q Hp Hq Hqp Hpq' a Hal). unfold x.
    rewrite (dot_pv n p q Hp Hq Hqp Hpq' (pv n q a) v (length_pv n q a) Hv). apply Hvk, HAq, Ha. }
  assert (Hxn : ~ InRowSpace n B x).
  { intros [cs Hcs]. apply Hnot. rewrite <- (pv_pv' n p q Hp Hq Hqp Hpq' v Hv). fold x. rewrite Hcs.
    rewrite (pv_lincomb n q Hq). apply rowspace_lincomb; [exact HBl|].
    intros y Hy. apply in_map_iff in Hy as [b [<- Hb]]. apply row_in_rowspace; [exact HBl | apply HBq, Hb]. }
  assert (Hgood : Good n A C x).
  { apply (dfs_sound n A C mc D HAl Hmc' D (root_s n r) (map (fun i => cls i <? t) (seq 0 n)) 1); try assumption.
    - unfold root_s. rewrite length_setb. apply repeat_length.
    - rewrite length_map, length_seq. reflexivity.
    - unfold root_s. rewrite wt_setb, wt_zeros; [reflexivity | unfold zeros; rewrite nth_repeat; reflexivity |].
      rewrite length_zeros. exact Hrn.
    - lia.
    - intros i Hi. unfold root_s in Hi. destruct (Nat.eq_dec i r) as [->|Hne].
      + unfold x. rewrite nth_pv by exact Hrn. unfold p, r, t in *. rewrite Hpr. exact Hvj0.
      + rewrite nth_setb_other in Hi by exact Hne. unfold zeros in Hi. rewrite nth_repeat in Hi. discriminate.
    - intros i Hi. assert (Hin : i < n) by (rewrite <- Hxl; apply nth_true_lt, Hi).
      rewrite (nth_map_d (fun i0 => cls i0 <? t) (seq 0 n) 0 false i) by (rewrite length_seq; exact Hin).
      rewrite seq_nth by exact Hin. simpl. apply Nat.ltb_ge.
      unfold x in Hi. rewrite nth_pv in Hi by exact Hin.
      rewrite <- (Hcls i Hin). apply Hmin; [apply Hp, Hin | exact Hi].
    - lia. }
  destruct Hgood as [Hall | [y [Hy [Hyk [[c [Hc Hcy]] Hyw]]]]].
  - apply Hxn, Hcomp; assumption.
  - assert (Hyn : ~ InRowSpace n B y).
    { intros [cs ->]. rewrite (dot_lincomb_zero n c cs B) in Hcy; [discriminate|]. intros b Hb. apply HCB; assumption. }
    pose proof (IH (wt y) ltac:(lia) y eq_refl Hy Hyk Hyn). lia.
Qed.

Definition run_ok (n : nat) (A C : list (list bool)) (mc D : nat) (cls : nat -> nat) (roots : list nat) : bool :=
  let cs := cols n A in
  forallb (fun t => let r := nth t roots 0 in
             (r <? n) && dfs D A C cs mc D (root_s n r) (map (fun i => cls i <? t) (seq 0 n)) (synd A (root_s n r)) 1)
          (seq 0 (length roots)).

Lemma run_ok_sound : forall n A C mc D cls roots, run_ok n A C mc D cls roots = true ->
  forall t, t < length roots -> nth t roots 0 < n /\
     dfs D A C (cols n A) mc D (root_s n (nth t roots 0)) (map (fun i => cls i <? t) (seq 0 n))
         (synd A (root_s n (nth t roots 0))) 1 = true.
Proof.
  intros n A C mc D cls roots H t Ht. pose proof (forallb_seq _ _ t H Ht) as H1. simpl in H1.
  apply andb_true_iff in H1 as [H1 H2]. split; [apply Nat.ltb_lt, H1 | exact H2].
Qed.

(* ---------- checker 1: every automorphism listed and checked ---------- *)
Definition sym_check (n : nat) (A B C : list (list bool)) (mc D : nat)
    (P : list ((nat -> nat) * (nat -> nat))) (cls : nat -> nat) (roots : list nat) : bool :=
  rows_len_ok n A && rows_len_ok n B && forallb (fun q => wt (colv A q) <=? mc) (seq 0 n) &&
  forallb (aut_check n A B cls) P &&
  forallb (fun j => (cls j <? length roots) && existsb (fun pq => fst pq (nth (cls j) roots 0) =? j) P) (seq 0 n) &&
  run_ok n A C mc D cls roots.

Theorem sector_sym_lower : forall s mc D P cls roots, cert_ok s = true ->
  sym_check (s_n s) (s_A s) (s_B s) (s_C s) mc D P cls roots = true ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s mc D P cls roots Hs Hchk. unfold sym_check in Hchk.
  apply andb_true_iff in Hchk as [Hchk Hrun]. apply andb_true_iff in Hchk as [Hchk Hreach].
  apply andb_true_iff in Hchk as [Hchk HP]. apply andb_true_iff in Hchk as [Hchk Hmc].
  apply andb_true_iff in Hchk as [HAl HBl].
  apply (sym_core s mc D P cls roots Hs).
  - apply rows_len_ok_sound, HAl.
  - apply rows_len_ok_sound, HBl.
  - intros q Hq. apply Nat.leb_le, (forallb_seq _ _ q Hmc Hq).
  - intros pq Hpq. rewrite forallb_forall in HP. apply aut_check_sound, HP, Hpq.
  - intros j Hj. pose proof (forallb_seq _ _ j Hreach Hj) as H. simpl in H. apply andb_true_iff in H as [H1 H2].
    split; [apply Nat.ltb_lt, H1|]. apply existsb_exists in H2 as [pq [Hin He]]. exists pq. split; [exact Hin|].
    apply Nat.eqb_eq, He.
  - apply run_ok_sound, Hrun.
Qed.

(* ---------- checker 2: generators checked, the group as words in them ---------- *)
Definition gen_check (n : nat) (A B C : list (list bool)) (mc D : nat)
    (gens : list ((nat -> nat) * (nat -> nat))) (words : list (list nat)) (wit : nat -> nat)
    (cls : nat -> nat) (roots : list nat) : bool :=
  let P := map (evalw gens) words in
  rows_len_ok n A && rows_len_ok n B && forallb (fun q => wt (colv A q) <=? mc) (seq 0 n) &&
  forallb (aut_check n A B cls) gens &&
  forallb (fun j => (cls j <? length roots) && (wit j <? length P) &&
                    (fst (nth (wit j) P idpq) (nth (cls j) roots 0) =? j)) (seq 0 n) &&
  run_ok n A C mc D cls roots.

Theorem sector_gen_lower : forall s mc D gens words wit cls roots, cert_ok s = true ->
  gen_check (s_n s) (s_A s) (s_B s) (s_C s) mc D gens words wit cls roots = true ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s mc D gens words wit cls roots Hs Hchk. unfold gen_check in Hchk.
  apply andb_true_iff in Hchk as [Hchk Hrun]. apply andb_true_iff in Hchk as [Hchk Hreach].
  apply andb_true_iff in Hchk as [Hchk HG]. apply andb_true_iff in Hchk as [Hchk Hmc].
  apply andb_true_iff in Hchk as [HAl HBl].
  apply rows_len_ok_sound in HAl. apply rows_len_ok_sound in HBl.
  apply (sym_core s mc D (map (evalw gens) words) cls roots Hs HAl HBl).
  - intros q Hq. apply Nat.leb_le, (forallb_seq _ _ q Hmc Hq).
  - intros pq Hpq. apply in_map_iff in Hpq as [w [<- _]]. apply aut_evalw; [exact HAl | exact HBl |].
    intros g Hg. rewrite forallb_forall in HG. apply aut_check_sound, HG, Hg.
  - intros j Hj. pose proof (forallb_seq _ _ j Hreach Hj) as H. simpl in H.
    apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
    split; [apply Nat.ltb_lt, H1|]. exists (nth (wit j) (map (evalw gens) words) idpq).
    split; [apply nth_In, Nat.ltb_lt, H2 | apply Nat.eqb_eq, H3].
  - apply run_ok_sound, Hrun.
Qed.

(* ====================================================================================================== *)
(* The dfs2 search (QecDfs: packing cut, fewest-candidate check) under the generators, same statement. *)
Definition run2_ok (n : nat) (A C : list (list bool)) (mc D : nat) (cls : nat -> nat) (roots : list nat) : bool :=
  let cs := cols n A in
  forallb (fun t => let r := nth t roots 0 in
             (r <? n) && dfs2 D A C cs mc D (root_s n r) (map (fun i => cls i <? t) (seq 0 n)) (synd A (root_s n r)) 1)
          (seq 0 (length roots)).

Lemma run2_ok_sound : forall n A C mc D cls roots, run2_ok n A C mc D cls roots = true ->
  forall t, t < length roots -> nth t roots 0 < n /\
     dfs2 D A C (cols n A) mc D (root_s n (nth t roots 0)) (map (fun i => cls i <? t) (seq 0 n))
         (synd A (root_s n (nth t roots 0))) 1 = true.
Proof.
  intros n A C mc D cls roots H t Ht. pose proof (forallb_seq _ _ t H Ht) as H1. simpl in H1.
  apply andb_true_iff in H1 as [H1 H2]. split; [apply Nat.ltb_lt, H1 | exact H2].
Qed.

Theorem sym2_core : forall s mc D (P : list ((nat -> nat) * (nat -> nat))) cls roots, cert_ok s = true ->
  RowsLen (s_n s) (s_A s) -> RowsLen (s_n s) (s_B s) ->
  (forall q, q < s_n s -> wt (colv (s_A s) q) <= mc) ->
  (forall pq, In pq P -> AutProp (s_n s) (s_A s) (s_B s) cls pq) ->
  (forall j, j < s_n s -> cls j < length roots /\ exists pq, In pq P /\ fst pq (nth (cls j) roots 0) = j) ->
  (forall t, t < length roots -> nth t roots 0 < s_n s /\
     dfs2 D (s_A s) (s_C s) (cols (s_n s) (s_A s)) mc D (root_s (s_n s) (nth t roots 0))
         (map (fun i => cls i <? t) (seq 0 (s_n s))) (synd (s_A s) (root_s (s_n s) (nth t roots 0))) 1 = true) ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s mc D P cls roots Hs HAl HBl Hmc' HP' Hreach Hrun.
  destruct (cert_sound s Hs) as [_ [_ [HCB [_ [Hcomp _]]]]].
  set (n := s_n s) in *. set (A := s_A s) in *. set (B := s_B s) in *. set (C := s_C s) in *.
  intros v. remember (wt v) as k eqn:Hk. revert v Hk.
  induction k as [k IH] using lt_wf_ind. intros v Hk Hv Hvk Hnot.
  destruct (Nat.lt_ge_cases D k) as [Hlt|Hge]; [exact Hlt|exfalso].
  destruct (first_true 0 v) as [j|] eqn:Hf.
  2: { apply Hnot. replace v with (zeros n); [apply rowspace_zeros|].
       apply (vec_ext n); [apply repeat_length | exact Hv |]. intros j Hj.
       unfold zeros. rewrite nth_repeat, (first_true_none v 0 Hf j). reflexivity. }
  destruct (first_true_some v 0 j Hf) as [j' [Hj' [Hvj _]]]. simpl in Hj'. subst j'.
  assert (Hjn : j < n) by (rewrite <- Hv; apply nth_true_lt, Hvj).
  destruct (min_class cls n v (cls j) j eq_refl Hjn Hvj) as [j0 [Hj0n [Hvj0 Hmin]]].
  set (t := cls j0).
  destruct (Hreach j0 Hj0n) as [Ht [pq [Hpq Hpr]]].
  destruct (HP' pq Hpq) as [Hp [Hq [Hqp [Hpq' [HAq [HBq Hcls]]]]]].
  set (r := nth t roots 0) in *. set (p := fst pq) in *. set (q := snd pq) in *.
  destruct (Hrun t Ht) as [Hrn Hdfs].
  set (x := pv n p v).
  assert (Hxl : length x = n) by apply length_pv.
  assert (Hxw : wt x = wt v) by (apply (wt_pv n p q); assumption).
  assert (Hxk : InKer A x).
  { intros a Ha. assert (Hal : length a = n) by (apply HAl, Ha).
    rewrite <- (pv_pv n p q Hp Hq Hqp Hpq' a Hal). unfold x.
    rewrite (dot_pv n p q Hp Hq Hqp Hpq' (pv n q a) v (length_pv n q a) Hv). apply Hvk, HAq, Ha. }
  assert (Hxn : ~ InRowSpace n B x).
  { intros [cs Hcs]. apply Hnot. rewrite <- (pv_pv' n p q Hp Hq Hqp Hpq' v Hv). fold x. rewrite Hcs.
    rewrite (pv_lincomb n q Hq). apply rowspace_lincomb; [exact HBl|].
    intros y Hy. apply in_map_iff in Hy as [b [<- Hb]]. apply row_in_rowspace; [exact HBl | apply HBq, Hb]. }
  assert (Hgood : Good n A C x).
  { apply (dfs2_sound n A C mc D HAl Hmc' D (root_s n r) (map (fun i => cls i <? t) (seq 0 n)) 1); try assumption.
    - unfold root_s. rewrite length_setb. apply repeat_length.
    - rewrite length_map, length_seq. reflexivity.
    - unfold root_s. rewrite wt_setb, wt_zeros; [reflexivity | unfold zeros; rewrite nth_repeat; reflexivity |].
      rewrite length_zeros. exact Hrn.
    - lia.
    - intros i Hi. unfold root_s in Hi. destruct (Nat.eq_dec i r) as [->|Hne].
      + unfold x. rewrite nth_pv by exact Hrn. unfold p, r, t in *. rewrite Hpr. exact Hvj0.
      + rewrite nth_setb_other in Hi by exact Hne. unfold zeros in Hi. rewrite nth_repeat in Hi. discriminate.
    - intros i Hi. assert (Hin : i < n) by (rewrite <- Hxl; apply nth_true_lt, Hi).
      rewrite (nth_map_d (fun i0 => cls i0 <? t) (seq 0 n) 0 false i) by (rewrite length_seq; exact Hin).
      rewrite seq_nth by exact Hin. simpl. apply Nat.ltb_ge.
      unfold x in Hi. rewrite nth_pv in Hi by exact Hin.
      rewrite <- (Hcls i Hin). apply Hmin; [apply Hp, Hin | exact Hi].
    - lia. }
  destruct Hgood as [Hall | [y [Hy [Hyk [[c [Hc Hcy]] Hyw]]]]].
  - apply Hxn, Hcomp; assumption.
  - assert (Hyn : ~ InRowSpace n B y).
    { intros [cs ->]. rewrite (dot_lincomb_zero n c cs B) in Hcy; [discriminate|]. intros b Hb. apply HCB; assumption. }
    pose proof (IH (wt y) ltac:(lia) y eq_refl Hy Hyk Hyn). lia.
Qed.

Definition gen2_check (n : nat) (A B C : list (list bool)) (mc D : nat)
    (gens : list ((nat -> nat) * (nat -> nat))) (words : list (list nat)) (wit : nat -> nat)
    (cls : nat -> nat) (roots : list nat) : bool :=
  let P := map (evalw gens) words in
  rows_len_ok n A && rows_len_ok n B && forallb (fun q => wt (colv A q) <=? mc) (seq 0 n) &&
  forallb (aut_check n A B cls) gens &&
  forallb (fun j => (cls j <? length roots) && (wit j <? length P) &&
                    (fst (nth (wit j) P idpq) (nth (cls j) roots 0) =? j)) (seq 0 n) &&
  run2_ok n A C mc D cls roots.

Theorem sector_gen2_lower : forall s mc D gens words wit cls roots, cert_ok s = true ->
  gen2_check (s_n s) (s_A s) (s_B s) (s_C s) mc D gens words wit cls roots = true ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s mc D gens words wit cls roots Hs Hchk. unfold gen2_check in Hchk.
  apply andb_true_iff in Hchk as [Hchk Hrun]. apply andb_true_iff in Hchk as [Hchk Hreach].
  apply andb_true_iff in Hchk as [Hchk HG]. apply andb_true_iff in Hchk as [Hchk Hmc].
  apply andb_true_iff in Hchk as [HAl HBl].
  apply rows_len_ok_sound in HAl. apply rows_len_ok_sound in HBl.
  apply (sym2_core s mc D (map (evalw gens) words) cls roots Hs HAl HBl).
  - intros q Hq. apply Nat.leb_le, (forallb_seq _ _ q Hmc Hq).
  - intros pq Hpq. apply in_map_iff in Hpq as [w [<- _]]. apply aut_evalw; [exact HAl | exact HBl |].
    intros g Hg. rewrite forallb_forall in HG. apply aut_check_sound, HG, Hg.
  - intros j Hj. pose proof (forallb_seq _ _ j Hreach Hj) as H. simpl in H.
    apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
    split; [apply Nat.ltb_lt, H1|]. exists (nth (wit j) (map (evalw gens) words) idpq).
    split; [apply nth_In, Nat.ltb_lt, H2 | apply Nat.eqb_eq, H3].
  - apply run2_ok_sound, Hrun.
Qed.

(* ====================================================================================================== *)
(* Transport of a lower bound between two sectors by a qubit permutation (p, q), q the inverse of p, that maps
   every row of A into the rows of A' and every row of B into the rows of B': v' in ker A' outside row B' gives
   v = v' o p in ker A outside row B with the same weight. For the bivariate-bicycle codes, block swap composed
   with (r, c) -> (-r, -c) exchanges the rows of H_X and H_Z, so the X-sector bound is the Z-sector bound. *)
Definition rows_into (n : nat) (q : nat -> nat) (R R' : list (list bool)) : bool :=
  forallb (fun r => existsb (beq_list (pv n q r)) R') R.

Definition transport_check (n : nat) (A B A' B' : list (list bool)) (pq : (nat -> nat) * (nat -> nat)) : bool :=
  rows_len_ok n A && rows_len_ok n B' && perm_ok n pq && rows_into n (snd pq) A A' && rows_into n (snd pq) B B'.

Theorem sector_transport : forall n A B A' B' pq D,
  transport_check n A B A' B' pq = true ->
  (forall v, length v = n -> InKer A v -> ~ InRowSpace n B v -> D < wt v) ->
  forall v', length v' = n -> InKer A' v' -> ~ InRowSpace n B' v' -> D < wt v'.
Proof.
  intros n A B A' B' pq D Hchk Hlow v' Hv' Hk' Hn'. unfold transport_check in Hchk.
  apply andb_true_iff in Hchk as [Hchk HB]. apply andb_true_iff in Hchk as [Hchk HA].
  apply andb_true_iff in Hchk as [Hchk Hpo]. apply andb_true_iff in Hchk as [HAl HB'l].
  apply rows_len_ok_sound in HAl. apply rows_len_ok_sound in HB'l.
  assert (Hi : forall i, i < n -> (fst pq i <? n) && (snd pq i <? n) && (snd pq (fst pq i) =? i) &&
                                (fst pq (snd pq i) =? i) = true) by (intros i Hi; apply (forallb_seq _ n i Hpo Hi)).
  assert (Hp : forall i, i < n -> fst pq i < n)
    by (intros i Hn; specialize (Hi i Hn); repeat (apply andb_true_iff in Hi as [Hi ?]); apply Nat.ltb_lt; assumption).
  assert (Hq : forall i, i < n -> snd pq i < n)
    by (intros i Hn; specialize (Hi i Hn); repeat (apply andb_true_iff in Hi as [Hi ?]); apply Nat.ltb_lt; assumption).
  assert (Hqp : forall i, i < n -> snd pq (fst pq i) = i)
    by (intros i Hn; specialize (Hi i Hn); repeat (apply andb_true_iff in Hi as [Hi ?]); apply Nat.eqb_eq; assumption).
  assert (Hpq : forall i, i < n -> fst pq (snd pq i) = i)
    by (intros i Hn; specialize (Hi i Hn); repeat (apply andb_true_iff in Hi as [Hi ?]); apply Nat.eqb_eq; assumption).
  assert (Hinto : forall R R', rows_into n (snd pq) R R' = true -> forall r, In r R -> In (pv n (snd pq) r) R').
  { intros R R' HR r Hr. unfold rows_into in HR. rewrite forallb_forall in HR. pose proof (HR r Hr) as Hex.
    apply existsb_exists in Hex as [r' [Hr' He]]. apply beq_list_eq in He. rewrite He. exact Hr'. }
  set (p := fst pq) in *. set (q := snd pq) in *.
  set (v := pv n p v').
  assert (Hvl : length v = n) by apply length_pv.
  assert (Hvw : wt v = wt v') by (apply (wt_pv n p q); assumption).
  rewrite <- Hvw. apply Hlow; [exact Hvl| |].
  - intros a Ha. assert (Hal : length a = n) by (apply HAl, Ha).
    rewrite <- (pv_pv n p q Hp Hq Hqp Hpq a Hal). unfold v.
    rewrite (dot_pv n p q Hp Hq Hqp Hpq (pv n q a) v' (length_pv n q a) Hv'). apply Hk', (Hinto _ _ HA), Ha.
  - intros [cs Hcs]. apply Hn'. rewrite <- (pv_pv' n p q Hp Hq Hqp Hpq v' Hv'). fold v. rewrite Hcs.
    rewrite (pv_lincomb n q Hq). apply rowspace_lincomb; [exact HB'l|].
    intros y Hy. apply in_map_iff in Hy as [b [<- Hb]]. apply row_in_rowspace; [exact HB'l | apply (Hinto _ _ HB), Hb].
Qed.

Print Assumptions sector_sym_lower.
Print Assumptions sector_gen_lower.
Print Assumptions sector_gen2_lower.
Print Assumptions sector_transport.
