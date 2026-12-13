(* QecCert: machine-checked certificates for the CSS and subsystem lattices of qector_mega.
   Coq 8.20, standard library only. The definitions dot / vadd / zeros / lincomb / wt / InRowSpace / InKer
   and the first lemmas are those of the [[832,10,15]] package (Upper832.v, G. Lessard), unchanged.

   What a lattice file proves, from vm_compute checks over its data and the general theorems below:
   - css            : every X check is orthogonal to every Z check;
   - pairing        : the k logical X and Z operators lie in the right kernels with Z_i . X_j = delta_ij;
   - completeness   : a kernel vector orthogonal to every conjugate logical is a stabilizer (so there are
                      exactly k logical qubits: v |-> (v . Z_j)_j is onto F2^k with kernel the stabilizers);
   - distance <= d  : a weight-d kernel vector with odd overlap with a conjugate logical;
   - distance >= d  : every non-stabilizer kernel vector has weight >= d (disjoint conjugate logicals, or an
                      exhaustive enumeration of the kernel). *)
From Coq Require Import NArith List Bool Arith Lia.
Import ListNotations.

Definition bits (n : N) (k : nat) : list bool := map (fun i => N.testbit n (N.of_nat i)) (seq 0 k).

Fixpoint dot (a b : list bool) : bool :=
  match a, b with x :: xs, y :: ys => xorb (x && y) (dot xs ys) | _, _ => false end.

Fixpoint vadd (a b : list bool) : list bool :=
  match a, b with
  | x :: xs, y :: ys => xorb x y :: vadd xs ys
  | [], bs => bs
  | xs, [] => xs
  end.

Definition zeros (n : nat) : list bool := repeat false n.

Fixpoint lincomb (n : nat) (cs : list bool) (rows : list (list bool)) : list bool :=
  match cs, rows with
  | c :: cs', r :: rs => if c then vadd r (lincomb n cs' rs) else lincomb n cs' rs
  | _, _ => zeros n
  end.

Definition wt (v : list bool) : nat := length (filter (fun b => b) v).
Definition InRowSpace (n : nat) (rows : list (list bool)) (v : list bool) : Prop :=
  exists cs, v = lincomb n cs rows.
Definition InKer (rows : list (list bool)) (v : list bool) : Prop :=
  forall r, In r rows -> dot r v = false.

(* ---------- lemmas of Upper832.v ---------- *)
Lemma dot_vadd : forall z a b, dot z (vadd a b) = xorb (dot z a) (dot z b).
Proof.
  induction z as [|z zs IH]; intros [|a a'] [|b b']; simpl;
    rewrite ?xorb_false_l, ?xorb_false_r; try reflexivity.
  rewrite IH. destruct z, a, b, (dot zs a'), (dot zs b'); reflexivity.
Qed.

Lemma dot_zeros : forall z n, dot z (zeros n) = false.
Proof.
  unfold zeros. induction z as [|z zs IH]; intros [|n]; simpl; try reflexivity.
  rewrite andb_false_r. simpl. apply IH.
Qed.

Lemma dot_lincomb_zero : forall n z cs rows,
  (forall r, In r rows -> dot z r = false) -> dot z (lincomb n cs rows) = false.
Proof.
  intros n z. induction cs as [|c cs IH]; intros [|r rs] H; simpl; try apply dot_zeros.
  assert (Hr : dot z r = false) by (apply H; left; reflexivity).
  assert (Hrs : forall s, In s rs -> dot z s = false) by (intros s Hs; apply H; right; exact Hs).
  destruct c.
  - rewrite dot_vadd, Hr, (IH rs Hrs). reflexivity.
  - apply (IH rs Hrs).
Qed.

Theorem not_inRowSpace : forall n rows z v,
  (forall r, In r rows -> dot z r = false) -> dot z v = true -> ~ InRowSpace n rows v.
Proof.
  intros n rows z v Hz Hv [cs Heq]. subst v.
  rewrite (dot_lincomb_zero n z cs rows Hz) in Hv. discriminate.
Qed.

Lemma perp_of_forallb : forall z rows,
  forallb (fun r => negb (dot z r)) rows = true -> forall r, In r rows -> dot z r = false.
Proof.
  intros z rows H r Hr. rewrite forallb_forall in H. apply negb_true_iff, H, Hr.
Qed.

Lemma ker_of_forallb : forall rows v,
  forallb (fun r => negb (dot r v)) rows = true -> InKer rows v.
Proof.
  intros rows v H r Hr. rewrite forallb_forall in H. apply negb_true_iff, H, Hr.
Qed.

(* ---------- new general lemmas ---------- *)
Lemma dot_comm : forall a b, dot a b = dot b a.
Proof.
  induction a as [|x xs IH]; intros [|y ys]; simpl; try reflexivity.
  rewrite IH, andb_comm. reflexivity.
Qed.

Lemma dot_vadd_l : forall a b z, dot (vadd a b) z = xorb (dot a z) (dot b z).
Proof. intros. rewrite !(dot_comm _ z). apply dot_vadd. Qed.

Lemma InKer_lincomb : forall rows n cs vs,
  (forall v, In v vs -> InKer rows v) -> InKer rows (lincomb n cs vs).
Proof.
  intros rows n cs vs H r Hr. apply dot_lincomb_zero. intros v Hv. exact (H v Hv r Hr).
Qed.

Lemma InKer_vadd : forall rows a b, InKer rows a -> InKer rows b -> InKer rows (vadd a b).
Proof. intros rows a b Ha Hb r Hr. rewrite dot_vadd, (Ha r Hr), (Hb r Hr). reflexivity. Qed.

(* ---------- coordinates ---------- *)
Lemma nth_vadd : forall a b j, nth j (vadd a b) false = xorb (nth j a false) (nth j b false).
Proof.
  induction a as [|x xs IH]; intros b j.
  - simpl. destruct j; reflexivity.
  - destruct b as [|y ys]; destruct j; simpl.
    + rewrite xorb_false_r. reflexivity.
    + rewrite xorb_false_r. reflexivity.
    + reflexivity.
    + apply IH.
Qed.

Lemma nth_zeros : forall n j, nth j (zeros n) false = false.
Proof. unfold zeros. intros n j. destruct (Nat.lt_ge_cases j n). rewrite nth_repeat. reflexivity.
  apply nth_overflow. rewrite repeat_length. exact H. Qed.

Lemma nth_lincomb : forall n cs rows j,
  nth j (lincomb n cs rows) false = dot cs (map (fun r => nth j r false) rows).
Proof.
  intros n. induction cs as [|c cs IH]; intros [|r rs] j; simpl; try apply nth_zeros.
  destruct c; simpl.
  - rewrite nth_vadd, IH. reflexivity.
  - apply IH.
Qed.

Lemma length_vadd : forall a b, length (vadd a b) = Nat.max (length a) (length b).
Proof. induction a as [|x xs IH]; intros [|y ys]; simpl; try reflexivity; try lia. rewrite IH. reflexivity. Qed.

Definition RowsLen (n : nat) (rows : list (list bool)) : Prop := forall r, In r rows -> length r = n.

Lemma length_lincomb : forall n cs rows, RowsLen n rows -> length (lincomb n cs rows) = n.
Proof.
  intros n. induction cs as [|c cs IH]; intros [|r rs] H; simpl; try (unfold zeros; apply repeat_length).
  assert (Hr : length r = n) by (apply H; left; reflexivity).
  assert (Hrs : RowsLen n rs) by (intros s Hs; apply H; right; exact Hs).
  destruct c; [rewrite length_vadd, Hr, (IH rs Hrs); lia | apply (IH rs Hrs)].
Qed.

Lemma vec_ext : forall n a b, length a = n -> length b = n ->
  (forall j, j < n -> nth j a false = nth j b false) -> a = b.
Proof. intros n a b Ha Hb H. apply nth_ext with (d := false) (d' := false); [lia|]. intros j Hj. apply H. lia. Qed.

Lemma vadd_eq_zeros : forall n a b, length a = n -> length b = n ->
  (forall j, j < n -> nth j (vadd a b) false = false) -> a = b.
Proof.
  intros n a b Ha Hb H. apply (vec_ext n); auto. intros j Hj. specialize (H j Hj).
  rewrite nth_vadd in H. destruct (nth j a false), (nth j b false); simpl in *; congruence.
Qed.

(* dot with a single surviving term *)
Lemma dot_all_false : forall a b, (forall j, nth j a false && nth j b false = false) -> dot a b = false.
Proof.
  induction a as [|x xs IH]; intros [|y ys] H; simpl; try reflexivity.
  assert (H0 := H 0). simpl in H0. rewrite H0, xorb_false_l. apply IH. intros j. apply (H (S j)).
Qed.

Lemma dot_single : forall r u p,
  (forall j, j <> p -> nth j r false && nth j u false = false) ->
  dot r u = nth p r false && nth p u false.
Proof.
  induction r as [|x xs IH]; intros u p H.
  - simpl. destruct p; reflexivity.
  - destruct u as [|y ys].
    + simpl. destruct p; simpl; rewrite andb_false_r; reflexivity.
    + destruct p as [|p]; simpl.
      * rewrite (dot_all_false xs ys). { rewrite xorb_false_r. reflexivity. }
        intros j. apply (H (S j)). lia.
      * assert (H0 := H 0 ltac:(lia)). simpl in H0. rewrite H0, xorb_false_l.
        apply IH. intros j Hj. apply (H (S j)). lia.
Qed.

(* ---------- row-reduced certificate and the kernel span ---------- *)
Definition rref_ok (E : list (list bool)) (piv : list nat) : bool :=
  (length E =? length piv) &&
  forallb (fun i => nth (nth i piv 0) (nth i E []) false &&
                    forallb (fun k => (k =? i) || negb (nth (nth k piv 0) (nth i E []) false))
                            (seq 0 (length piv)))
          (seq 0 (length E)).

Lemma rref_unit : forall E piv i k, rref_ok E piv = true -> i < length E -> k < length piv ->
  nth (nth k piv 0) (nth i E []) false = (k =? i).
Proof.
  intros E piv i k H Hi Hk. unfold rref_ok in H. apply andb_true_iff in H as [_ H].
  rewrite forallb_forall in H. specialize (H i (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) Hi))).
  apply andb_true_iff in H as [Hp H]. rewrite forallb_forall in H.
  specialize (H k (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) Hk))).
  destruct (Nat.eqb_spec k i) as [-> | Hne]; [exact Hp|].
  simpl in H. apply negb_true_iff in H. exact H.
Qed.

Lemma rref_len : forall E piv, rref_ok E piv = true -> length E = length piv.
Proof. intros E piv H. unfold rref_ok in H. apply andb_true_iff in H as [H _]. apply Nat.eqb_eq, H. Qed.

Lemma rref_zero : forall E piv u, rref_ok E piv = true ->
  (forall i, i < length E -> dot (nth i E []) u = false) ->
  (forall j, ~ In j piv -> nth j u false = false) ->
  forall k, k < length piv -> nth (nth k piv 0) u false = false.
Proof.
  intros E piv u H Hker Hfree k Hk.
  assert (HkE : k < length E) by (rewrite (rref_len _ _ H); exact Hk).
  pose proof (Hker k HkE) as Hd.
  rewrite (dot_single _ _ (nth k piv 0)) in Hd.
  - rewrite (rref_unit E piv k k H HkE Hk), Nat.eqb_refl in Hd. exact Hd.
  - intros j Hj. destruct (in_dec Nat.eq_dec j piv) as [Hin | Hnin].
    + destruct (In_nth piv j 0 Hin) as [k' [Hk' Heq]]. subst j.
      rewrite (rref_unit E piv k k' H HkE Hk').
      destruct (Nat.eqb_spec k' k) as [-> | _]; [congruence | reflexivity].
    + rewrite (Hfree j Hnin), andb_false_r. reflexivity.
Qed.

Definition free_cols (n : nat) (piv : list nat) : list nat :=
  filter (fun j => negb (existsb (Nat.eqb j) piv)) (seq 0 n).
Definition sel (v : list bool) (idx : list nat) : list bool := map (fun j => nth j v false) idx.

Lemma free_cols_spec : forall n piv j, In j (free_cols n piv) <-> j < n /\ ~ In j piv.
Proof.
  intros n piv j. unfold free_cols. rewrite filter_In, in_seq, negb_true_iff.
  split.
  - intros [[_ Hj] He]. split; [lia|]. intros Hin.
    assert (existsb (Nat.eqb j) piv = true) by (apply existsb_exists; exists j; split; [exact Hin | apply Nat.eqb_refl]).
    congruence.
  - intros [Hj Hn]. split; [lia|]. destruct (existsb (Nat.eqb j) piv) eqn:E; [|reflexivity].
    apply existsb_exists in E as [x [Hx Hxj]]. apply Nat.eqb_eq in Hxj. subst x. contradiction.
Qed.

Lemma free_cols_nodup : forall n piv, NoDup (free_cols n piv).
Proof. intros. apply NoDup_filter, seq_NoDup. Qed.

Lemma nth_map_d : forall {A B : Type} (g : A -> B) (l : list A) (d : A) (d' : B) i,
  i < length l -> nth i (map g l) d' = g (nth i l d).
Proof. intros A B g l d d'. induction l as [|x l IH]; intros [|i] Hi; simpl in *; try lia; auto. apply IH. lia. Qed.

Lemma map_eqb_notin : forall f F, ~ In f F -> map (fun f0 => f =? f0) F = repeat false (length F).
Proof.
  intros f F H. induction F as [|a F IH]; simpl; [reflexivity|].
  assert (Hne : f <> a) by (intros ->; apply H; left; reflexivity). apply Nat.eqb_neq in Hne. rewrite Hne.
  f_equal. apply IH. intros Hin. apply H. right. exact Hin.
Qed.

Lemma dot_sel_unit : forall (v : list bool) F j, NoDup F -> In j F ->
  dot (map (fun f => nth f v false) F) (map (fun f => j =? f) F) = nth j v false.
Proof.
  intros v F j Hnd Hin. induction F as [|f F IH]; [destruct Hin|].
  inversion Hnd as [|? ? Hnotin Hnd']. subst. simpl.
  destruct Hin as [Hfj | Hin].
  - subst j. rewrite Nat.eqb_refl, andb_true_r, (map_eqb_notin f F Hnotin).
    pose proof (dot_zeros (map (fun f0 => nth f0 v false) F) (length F)) as Hz. unfold zeros in Hz.
    rewrite Hz, xorb_false_r. reflexivity.
  - assert (Hne : j <> f) by (intros ->; contradiction).
    apply Nat.eqb_neq in Hne. rewrite Hne, andb_false_r, xorb_false_l. apply IH; assumption.
Qed.

Theorem ker_span : forall n HZ E T piv bs,
  RowsLen n HZ -> RowsLen n bs ->
  rref_ok E piv = true ->
  (forall i, i < length E -> nth i E [] = lincomb n (nth i T []) HZ) ->
  length bs = length (free_cols n piv) ->
  (forall b, In b bs -> InKer HZ b) ->
  (forall i g, i < length bs -> In g (free_cols n piv) ->
     nth g (nth i bs []) false = (g =? nth i (free_cols n piv) 0)) ->
  forall v, length v = n -> InKer HZ v -> v = lincomb n (sel v (free_cols n piv)) bs.
Proof.
  intros n HZ E T piv bs HlenZ Hlenb Hrref HE Hnb Hbker Hunit v Hv Hvker.
  set (F := free_cols n piv). set (w := lincomb n (sel v F) bs).
  assert (Hw : length w = n) by (apply length_lincomb, Hlenb).
  apply (vadd_eq_zeros n v w Hv Hw).
  set (u := vadd v w).
  assert (Hlu : length u = n) by (unfold u; rewrite length_vadd, Hv, Hw; lia).
  assert (Huker : InKer HZ u).
  { apply InKer_vadd; [exact Hvker|]. apply InKer_lincomb, Hbker. }
  assert (HuE : forall i, i < length E -> dot (nth i E []) u = false).
  { intros i Hi. rewrite (HE i Hi), dot_comm. apply dot_lincomb_zero.
    intros r Hr. rewrite dot_comm. apply (Huker r Hr). }
  assert (Hfree : forall j, ~ In j piv -> nth j u false = false).
  { intros j Hj. destruct (Nat.lt_ge_cases j n) as [Hjn | Hjn].
    2: { apply nth_overflow. lia. }
    assert (HjF : In j F) by (apply free_cols_spec; split; assumption).
    unfold u. rewrite nth_vadd. unfold w. rewrite nth_lincomb.
    replace (map (fun r => nth j r false) bs) with (map (fun f => j =? f) F).
    - unfold sel. rewrite (dot_sel_unit v F j (free_cols_nodup n piv) HjF).
      destruct (nth j v false); reflexivity.
    - apply nth_ext with (d := false) (d' := false); [rewrite !length_map; symmetry; exact Hnb|].
      intros i Hi. rewrite length_map in Hi.
      assert (Hib : i < length bs) by (rewrite Hnb; exact Hi).
      rewrite (nth_map_d (fun f => j =? f) F 0 false i Hi).
      rewrite (nth_map_d (fun r => nth j r false) bs [] false i Hib).
      symmetry. apply (Hunit i j Hib HjF). }
  intros j Hj. destruct (in_dec Nat.eq_dec j piv) as [Hin | Hnin].
  - destruct (In_nth piv j 0 Hin) as [k [Hk Heq]]. subst j.
    exact (rref_zero E piv u Hrref HuE Hfree k Hk).
  - exact (Hfree j Hnin).
Qed.

(* ---------- linearity and the stabilizer row space ---------- *)
Lemma lincomb_vadd_coeffs : forall n R c d, RowsLen n R ->
  lincomb n (vadd c d) R = vadd (lincomb n c R) (lincomb n d R).
Proof.
  intros n R c d HR. apply (vec_ext n).
  - apply length_lincomb, HR.
  - rewrite length_vadd, !length_lincomb by exact HR. lia.
  - intros j _. rewrite nth_vadd, !nth_lincomb, dot_vadd_l. reflexivity.
Qed.

Lemma rowspace_zeros : forall n R, InRowSpace n R (zeros n).
Proof. intros n R. exists []. destruct R; reflexivity. Qed.

Lemma rowspace_vadd : forall n R a b, RowsLen n R ->
  InRowSpace n R a -> InRowSpace n R b -> InRowSpace n R (vadd a b).
Proof. intros n R a b HR [c ->] [d ->]. exists (vadd c d). symmetry. apply lincomb_vadd_coeffs, HR. Qed.

Lemma rowspace_lincomb : forall n R cs xs, RowsLen n R ->
  (forall x, In x xs -> InRowSpace n R x) -> InRowSpace n R (lincomb n cs xs).
Proof.
  intros n R. induction cs as [|c cs IH]; intros [|x xs] HR H; simpl; try apply rowspace_zeros.
  assert (Hxs : forall y, In y xs -> InRowSpace n R y) by (intros y Hy; apply H; right; exact Hy).
  destruct c; [apply rowspace_vadd; [exact HR | apply H; left; reflexivity | apply IH; assumption] | apply IH; assumption].
Qed.

Lemma lincomb_false : forall n m R, lincomb n (repeat false m) R = zeros n.
Proof. intros n m. induction m as [|m IH]; intros [|r R]; simpl; try reflexivity. apply IH. Qed.

Lemma vadd_zeros_r : forall n a, length a = n -> vadd a (zeros n) = a.
Proof. intros n a <-. unfold zeros. induction a as [|x a IH]; simpl; [reflexivity|]. rewrite xorb_false_r, IH. reflexivity. Qed.

Lemma vadd_zeros_zeros : forall n, vadd (zeros n) (zeros n) = zeros n.
Proof. induction n as [|n IH]; simpl; [reflexivity|]. unfold zeros in *. simpl. rewrite IH. reflexivity. Qed.

(* the logical projection: phi x = x + sum_j (z_j . x) x_j *)
Definition phi (n : nat) (XS ZS : list (list bool)) (x : list bool) : list bool :=
  vadd x (lincomb n (map (fun z => dot z x) ZS) XS).

Lemma map_dot_vadd : forall ZS a b,
  map (fun z => dot z (vadd a b)) ZS = vadd (map (fun z => dot z a) ZS) (map (fun z => dot z b) ZS).
Proof. induction ZS as [|z ZS IH]; intros a b; simpl; [reflexivity|]. rewrite dot_vadd, IH. reflexivity. Qed.

Lemma length_phi : forall n XS ZS x, RowsLen n XS -> length x = n -> length (phi n XS ZS x) = n.
Proof. intros. unfold phi. rewrite length_vadd, length_lincomb by assumption. lia. Qed.

Lemma phi_vadd : forall n XS ZS a b, RowsLen n XS -> length a = n -> length b = n ->
  phi n XS ZS (vadd a b) = vadd (phi n XS ZS a) (phi n XS ZS b).
Proof.
  intros n XS ZS a b HX Ha Hb. apply (vec_ext n).
  - apply length_phi; [exact HX|]. rewrite length_vadd. lia.
  - rewrite length_vadd, !length_phi by assumption. lia.
  - intros j _. unfold phi. rewrite !nth_vadd, !nth_lincomb, map_dot_vadd, dot_vadd_l.
    destruct (nth j a false), (nth j b false),
      (dot (map (fun z => dot z a) ZS) (map (fun r => nth j r false) XS)),
      (dot (map (fun z => dot z b) ZS) (map (fun r => nth j r false) XS)); reflexivity.
Qed.

Lemma phi_zeros : forall n XS ZS, phi n XS ZS (zeros n) = zeros n.
Proof.
  intros n XS ZS. unfold phi.
  replace (map (fun z => dot z (zeros n)) ZS) with (repeat false (length ZS)).
  - rewrite lincomb_false. apply vadd_zeros_zeros.
  - induction ZS as [|z ZS IH]; simpl; [reflexivity|]. rewrite dot_zeros, IH. reflexivity.
Qed.

Lemma phi_lincomb : forall n XS ZS cs bs, RowsLen n XS -> RowsLen n bs ->
  phi n XS ZS (lincomb n cs bs) = lincomb n cs (map (phi n XS ZS) bs).
Proof.
  intros n XS ZS. induction cs as [|c cs IH]; intros [|b bs] HX Hb; simpl; try apply phi_zeros.
  assert (Hbs : RowsLen n bs) by (intros y Hy; apply Hb; right; exact Hy).
  assert (Hlb : length b = n) by (apply Hb; left; reflexivity).
  destruct c.
  - rewrite phi_vadd by (try exact HX; try exact Hlb; apply length_lincomb, Hbs). rewrite IH by assumption. reflexivity.
  - apply IH; assumption.
Qed.

Lemma phi_fixed : forall n XS ZS v, length v = n -> (forall z, In z ZS -> dot z v = false) -> phi n XS ZS v = v.
Proof.
  intros n XS ZS v Hv H. unfold phi.
  replace (map (fun z => dot z v) ZS) with (repeat false (length ZS)).
  - rewrite lincomb_false. apply vadd_zeros_r, Hv.
  - clear Hv. induction ZS as [|z ZS IH]; simpl; [reflexivity|].
    rewrite (H z (or_introl eq_refl)), IH; [reflexivity|]. intros y Hy. apply H. right. exact Hy.
Qed.

(* Completeness: with the kernel spanned by bs (ker_span) and phi(b) a stabilizer for every b in bs, a kernel
   vector orthogonal to every conjugate logical is a stabilizer. *)
Theorem completeness : forall n HX HZ XS ZS E T piv bs,
  RowsLen n HZ -> RowsLen n bs -> RowsLen n HX -> RowsLen n XS ->
  rref_ok E piv = true ->
  (forall i, i < length E -> nth i E [] = lincomb n (nth i T []) HZ) ->
  length bs = length (free_cols n piv) ->
  (forall b, In b bs -> InKer HZ b) ->
  (forall i g, i < length bs -> In g (free_cols n piv) ->
     nth g (nth i bs []) false = (g =? nth i (free_cols n piv) 0)) ->
  (forall b, In b bs -> InRowSpace n HX (phi n XS ZS b)) ->
  forall v, length v = n -> InKer HZ v -> (forall z, In z ZS -> dot z v = false) -> InRowSpace n HX v.
Proof.
  intros n HX HZ XS ZS E T piv bs HZl Hbl HXl XSl Hr HE Hnb Hbk Hu Hphi v Hv Hvk Hz.
  rewrite <- (phi_fixed n XS ZS v Hv Hz).
  rewrite (ker_span n HZ E T piv bs HZl Hbl Hr HE Hnb Hbk Hu v Hv Hvk).
  rewrite phi_lincomb by assumption.
  apply rowspace_lincomb; [exact HXl|]. intros x Hx. apply in_map_iff in Hx as [b [<- Hb]]. apply Hphi, Hb.
Qed.

(* ---------- counting: odd overlap with m pairwise-disjoint vectors forces weight >= m ---------- *)
Fixpoint vand (a b : list bool) : list bool :=
  match a, b with x :: xs, y :: ys => (x && y) :: vand xs ys | _, _ => [] end.
Fixpoint vor (a b : list bool) : list bool :=
  match a, b with x :: xs, y :: ys => (x || y) :: vor xs ys | [], bs => bs | xs, [] => xs end.
Definition disj (a b : list bool) : bool := negb (existsb (fun x => x) (vand a b)).
Fixpoint pairwise_disj (zs : list (list bool)) : bool :=
  match zs with [] => true | z :: zs' => forallb (disj z) zs' && pairwise_disj zs' end.

Fixpoint clr (j : nat) (v : list bool) : list bool :=
  match v, j with
  | [], _ => []
  | x :: xs, 0 => false :: xs
  | x :: xs, S j' => x :: clr j' xs
  end.

Lemma dot_true_exists : forall a b, dot a b = true -> exists j, nth j a false && nth j b false = true.
Proof.
  induction a as [|x xs IH]; intros [|y ys] H; simpl in H; try discriminate.
  destruct (x && y) eqn:Exy.
  - exists 0. exact Exy.
  - rewrite xorb_false_l in H. destruct (IH ys H) as [j Hj]. exists (S j). exact Hj.
Qed.

Lemma wt_clr : forall v j, nth j v false = true -> S (wt (clr j v)) = wt v.
Proof.
  unfold wt. induction v as [|x xs IH]; intros [|j] H; simpl in *; try discriminate.
  - subst x. reflexivity.
  - destruct x; simpl; [f_equal|]; apply IH, H.
Qed.

Lemma dot_clr : forall z v j, nth j z false = false -> dot z (clr j v) = dot z v.
Proof.
  induction z as [|x xs IH]; intros [|y ys] [|j] H; simpl in *; try reflexivity.
  - subst x. reflexivity.
  - rewrite IH by exact H. reflexivity.
Qed.

Lemma disj_nth : forall a b j, disj a b = true -> nth j a false && nth j b false = false.
Proof.
  unfold disj. induction a as [|x xs IH]; intros b j H.
  - destruct j; reflexivity.
  - destruct b as [|y ys].
    + destruct j; simpl; apply andb_false_r.
    + simpl in H. apply negb_true_iff, orb_false_iff in H as [Hxy Hrest].
      destruct j as [|j]; simpl; [exact Hxy|]. apply IH. rewrite Hrest. reflexivity.
Qed.

Theorem disjoint_bound : forall zs v, pairwise_disj zs = true ->
  (forall z, In z zs -> dot z v = true) -> length zs <= wt v.
Proof.
  induction zs as [|z zs IH]; intros v Hd Hodd; simpl; [lia|].
  simpl in Hd. apply andb_true_iff in Hd as [Hz Hd]. rewrite forallb_forall in Hz.
  destruct (dot_true_exists z v (Hodd z (or_introl eq_refl))) as [j Hj].
  apply andb_true_iff in Hj as [Hzj Hvj].
  rewrite <- (wt_clr v j Hvj). apply le_n_S, IH; [exact Hd|].
  intros z' Hz'. rewrite dot_clr.
  - apply Hodd. right. exact Hz'.
  - pose proof (disj_nth z z' j (Hz z' Hz')) as H. rewrite Hzj in H. exact H.
Qed.

(* ---------- distance bounds ---------- *)
(* d <= w: a weight-w kernel vector with odd overlap with a vector orthogonal to the stabilizers (Upper832.v). *)
Theorem dist_upper : forall n HX HZ w z,
  InKer HZ w -> (forall r, In r HX -> dot z r = false) -> dot z w = true ->
  exists v, InKer HZ v /\ wt v = wt w /\ ~ InRowSpace n HX v.
Proof. intros n HX HZ w z Hw Hz Hodd. exists w. split; [exact Hw|]. split; [reflexivity|]. exact (not_inRowSpace _ _ _ _ Hz Hodd). Qed.

(* d >= m, disjoint form: for each conjugate logical z_j, a pairwise-disjoint family of at least m vectors,
   each equal to z_j plus a combination of the Z checks. *)
Lemma dot_same_class : forall n HZ r z v cs, InKer HZ v ->
  vadd r z = lincomb n cs HZ -> dot r v = dot z v.
Proof.
  intros n HZ r z v cs Hv Heq.
  assert (H0 : dot (vadd r z) v = false).
  { rewrite Heq, dot_comm. apply dot_lincomb_zero. intros s Hs. rewrite dot_comm. apply Hv, Hs. }
  rewrite dot_vadd_l in H0. destruct (dot r v), (dot z v); simpl in *; congruence.
Qed.

Theorem dist_lower_disjoint : forall n HX HZ XS ZS E T piv bs (fams : list (list (list bool))) m,
  RowsLen n HZ -> RowsLen n bs -> RowsLen n HX -> RowsLen n XS ->
  rref_ok E piv = true ->
  (forall i, i < length E -> nth i E [] = lincomb n (nth i T []) HZ) ->
  length bs = length (free_cols n piv) ->
  (forall b, In b bs -> InKer HZ b) ->
  (forall i g, i < length bs -> In g (free_cols n piv) ->
     nth g (nth i bs []) false = (g =? nth i (free_cols n piv) 0)) ->
  (forall b, In b bs -> InRowSpace n HX (phi n XS ZS b)) ->
  length fams = length ZS ->
  (forall j, j < length ZS ->
     pairwise_disj (nth j fams []) = true /\ m <= length (nth j fams []) /\
     forall r, In r (nth j fams []) -> InRowSpace n HZ (vadd r (nth j ZS []))) ->
  forall v, length v = n -> InKer HZ v -> ~ InRowSpace n HX v -> m <= wt v.
Proof.
  intros n HX HZ XS ZS E T piv bs fams m HZl Hbl HXl XSl Hr HE Hnb Hbk Hu Hphi Hf Hfam v Hv Hvk Hnot.
  destruct (existsb (fun z => dot z v) ZS) eqn:Ex.
  - apply existsb_exists in Ex as [z [HzIn Hzv]].
    destruct (In_nth ZS z [] HzIn) as [j [Hj Hzj]].
    destruct (Hfam j Hj) as [Hpd [Hm Hcls]].
    apply (Nat.le_trans _ _ _ Hm). apply disjoint_bound; [exact Hpd|].
    intros r Hrin. destruct (Hcls r Hrin) as [cs Hcs].
    rewrite (dot_same_class n HZ r (nth j ZS []) v cs Hvk Hcs), Hzj. exact Hzv.
  - exfalso. apply Hnot. apply (completeness n HX HZ XS ZS E T piv bs); try assumption.
    intros z Hz. destruct (dot z v) eqn:Hzv; [|reflexivity].
    assert (existsb (fun z0 => dot z0 v) ZS = true) by (apply existsb_exists; exists z; split; assumption).
    congruence.
Qed.

(* ---------- exhaustive lower bound over the kernel ---------- *)
Fixpoint exh (test : list bool -> bool) (acc : list bool) (bs : list (list bool)) : bool :=
  match bs with
  | [] => test acc
  | b :: bs' => exh test acc bs' && exh test (vadd b acc) bs'
  end.

Lemma vadd_comm : forall a b, vadd a b = vadd b a.
Proof. induction a as [|x xs IH]; intros [|y ys]; simpl; try reflexivity. rewrite xorb_comm, IH. reflexivity. Qed.

Lemma vadd_assoc : forall a b c, vadd (vadd a b) c = vadd a (vadd b c).
Proof.
  induction a as [|x xs IH]; intros [|y ys] [|z zs]; simpl; try reflexivity.
  rewrite xorb_assoc, IH. reflexivity.
Qed.

Lemma vadd_zeros_l : forall n a, length a = n -> vadd (zeros n) a = a.
Proof. intros. rewrite vadd_comm. apply vadd_zeros_r. assumption. Qed.

Lemma exh_sound : forall n test bs, RowsLen n bs -> forall acc, length acc = n -> exh test acc bs = true ->
  forall cs, test (vadd (lincomb n cs bs) acc) = true.
Proof.
  intros n test. induction bs as [|b bs IH]; intros Hl acc Hacc H cs.
  - simpl in H. destruct cs; simpl; rewrite vadd_zeros_l by exact Hacc; exact H.
  - simpl in H. apply andb_true_iff in H as [H0 H1].
    assert (Hbs : RowsLen n bs) by (intros y Hy; apply Hl; right; exact Hy).
    assert (Hb : length b = n) by (apply Hl; left; reflexivity).
    destruct cs as [|c cs]; simpl.
    + rewrite vadd_zeros_l by exact Hacc. specialize (IH Hbs acc Hacc H0 []). simpl in IH.
      destruct bs; simpl in IH; rewrite vadd_zeros_l in IH by exact Hacc; exact IH.
    + destruct c.
      * rewrite (vadd_comm b (lincomb n cs bs)), vadd_assoc.
        apply (IH Hbs (vadd b acc)); [rewrite length_vadd; lia | exact H1].
      * apply (IH Hbs acc Hacc H0).
Qed.

(* ---------- one sector certificate, its checker, and its soundness ---------- *)
Fixpoint index_of (j : nat) (l : list nat) : option nat :=
  match l with [] => None | x :: l' => if j =? x then Some 0 else option_map S (index_of j l') end.

(* kernel basis read off the reduced rows: one vector per free column f *)
Definition kbasis (n : nat) (E : list (list bool)) (piv : list nat) : list (list bool) :=
  map (fun f => map (fun j => if j =? f then true else
                      match index_of j piv with Some i => nth f (nth i E []) false | None => false end)
                    (seq 0 n))
      (free_cols n piv).

Lemma kbasis_len : forall n E piv, RowsLen n (kbasis n E piv).
Proof. intros n E piv r Hr. unfold kbasis in Hr. apply in_map_iff in Hr as [f [<- _]]. rewrite length_map, length_seq. reflexivity. Qed.

Fixpoint beq_list (a b : list bool) : bool :=
  match a, b with [], [] => true | x :: xs, y :: ys => Bool.eqb x y && beq_list xs ys | _, _ => false end.
Lemma beq_list_eq : forall a b, beq_list a b = true -> a = b.
Proof.
  induction a as [|x xs IH]; intros [|y ys] H; simpl in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [Hx H]. apply Bool.eqb_prop in Hx. subst. f_equal. apply IH, H.
Qed.

Definition ident (k : nat) : list (list bool) := map (fun i => map (fun j => Nat.eqb i j) (seq 0 k)) (seq 0 k).
Fixpoint beq_mat (a b : list (list bool)) : bool :=
  match a, b with [], [] => true | x :: xs, y :: ys => beq_list x y && beq_mat xs ys | _, _ => false end.
Lemma beq_mat_eq : forall a b, beq_mat a b = true -> a = b.
Proof.
  induction a as [|x xs IH]; intros [|y ys] H; simpl in H; try discriminate; [reflexivity|].
  apply andb_true_iff in H as [Hx H]. f_equal; [apply beq_list_eq, Hx | apply IH, H].
Qed.

Record Sector := mkSector {
  s_n : nat;
  s_A : list (list bool);      (* checks whose kernel holds the errors (H_Z for X errors) *)
  s_B : list (list bool);      (* stabilizers (or gauges) the logicals are taken modulo (H_X) *)
  s_L : list (list bool);      (* logical operators of this type *)
  s_C : list (list bool);      (* conjugate logical operators *)
  s_T : list (list bool);      (* reduced rows of A, as combinations of the rows of A *)
  s_piv : list nat;            (* their pivot columns *)
  s_CS : list (list bool);     (* phi(b_i) = sum CS_i B, per kernel basis vector *)
  s_exh : bool;                (* lower bound by exhaustive enumeration instead of families *)
  s_fams : list (list (list bool));   (* per conjugate logical: pairwise-disjoint representatives *)
  s_famcs : list (list (list bool));  (* per representative r of family j: r + C_j = sum famcs A *)
  s_dlow : nat;
  s_wit : list bool;           (* upper-bound witness *)
  s_witz : list bool           (* a conjugate it anticommutes with *)
}.

Definition s_E (s : Sector) := map (fun t => lincomb (s_n s) t (s_A s)) (s_T s).
Definition s_bs (s : Sector) := kbasis (s_n s) (s_E s) (s_piv s).
Definition s_F (s : Sector) := free_cols (s_n s) (s_piv s).

Definition rows_len_ok (n : nat) (rows : list (list bool)) : bool := forallb (fun r => length r =? n) rows.
Definition in_ker_b (rows : list (list bool)) (v : list bool) : bool := forallb (fun r => negb (dot r v)) rows.
Definition perp_b (z : list bool) (rows : list (list bool)) : bool := forallb (fun r => negb (dot z r)) rows.

Definition low_ok (s : Sector) : bool :=
  if s_exh s then
    exh (fun v => (s_dlow s <=? wt v) || forallb (fun c => negb (dot c v)) (s_C s)) (zeros (s_n s)) (s_bs s)
  else
    (* dlow = 0 claims nothing here; the lower bound then comes from another theorem (QecDfs.v) *)
    (s_dlow s =? 0) ||
    ((length (s_fams s) =? length (s_C s)) && (length (s_famcs s) =? length (s_C s)) &&
    forallb (fun j =>
      let fam := nth j (s_fams s) [] in let fcs := nth j (s_famcs s) [] in
      pairwise_disj fam && (s_dlow s <=? length fam) && (length fcs =? length fam) &&
      forallb (fun t => beq_list (vadd (nth t fam []) (nth j (s_C s) [])) (lincomb (s_n s) (nth t fcs []) (s_A s)))
              (seq 0 (length fam)))
      (seq 0 (length (s_C s)))).

Definition cert_ok (s : Sector) : bool :=
  let n := s_n s in let bs := s_bs s in let F := s_F s in
  rows_len_ok n (s_A s) && rows_len_ok n (s_B s) && rows_len_ok n (s_L s) && rows_len_ok n (s_C s) &&
  (length (s_wit s) =? n) &&
  forallb (fun a => perp_b a (s_B s)) (s_A s) &&
  forallb (in_ker_b (s_A s)) (s_L s) &&
  forallb (fun c => perp_b c (s_B s)) (s_C s) &&
  beq_mat (map (fun c => map (dot c) (s_L s)) (s_C s)) (ident (length (s_L s))) &&
  rref_ok (s_E s) (s_piv s) &&
  forallb (in_ker_b (s_A s)) bs &&
  forallb (fun i => forallb (fun g => Bool.eqb (nth g (nth i bs []) false) (g =? nth i F 0)) F) (seq 0 (length bs)) &&
  (length (s_CS s) =? length bs) &&
  forallb (fun i => beq_list (phi n (s_L s) (s_C s) (nth i bs [])) (lincomb n (nth i (s_CS s) []) (s_B s)))
          (seq 0 (length bs)) &&
  low_ok s &&
  in_ker_b (s_A s) (s_wit s) && perp_b (s_witz s) (s_B s) && dot (s_witz s) (s_wit s).

Lemma rows_len_ok_sound : forall n rows, rows_len_ok n rows = true -> RowsLen n rows.
Proof. intros n rows H r Hr. unfold rows_len_ok in H. rewrite forallb_forall in H. apply Nat.eqb_eq, H, Hr. Qed.

Theorem cert_sound : forall s, cert_ok s = true ->
  (* CSS / commutation of the two kinds of checks *)
  (forall a b, In a (s_A s) -> In b (s_B s) -> dot a b = false) /\
  (* logical operators and their pairing *)
  (forall l, In l (s_L s) -> InKer (s_A s) l) /\
  (forall c b, In c (s_C s) -> In b (s_B s) -> dot c b = false) /\
  map (fun c => map (dot c) (s_L s)) (s_C s) = ident (length (s_L s)) /\
  (* completeness: exactly length (s_L s) logical qubits *)
  (forall v, length v = s_n s -> InKer (s_A s) v -> (forall c, In c (s_C s) -> dot c v = false) ->
     InRowSpace (s_n s) (s_B s) v) /\
  (* distance >= s_dlow *)
  (forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> s_dlow s <= wt v) /\
  (* distance <= wt (s_wit s) *)
  (exists v, InKer (s_A s) v /\ wt v = wt (s_wit s) /\ ~ InRowSpace (s_n s) (s_B s) v).
Proof.
  intros s H. unfold cert_ok in H.
  apply andb_true_iff in H as [H c18]. apply andb_true_iff in H as [H c17].
  apply andb_true_iff in H as [H c16]. apply andb_true_iff in H as [H c15].
  apply andb_true_iff in H as [H c14]. apply andb_true_iff in H as [H c13].
  apply andb_true_iff in H as [H c12]. apply andb_true_iff in H as [H c11].
  apply andb_true_iff in H as [H c10]. apply andb_true_iff in H as [H c9].
  apply andb_true_iff in H as [H c8]. apply andb_true_iff in H as [H c7].
  apply andb_true_iff in H as [H c6]. apply andb_true_iff in H as [H c5].
  apply andb_true_iff in H as [H c4]. apply andb_true_iff in H as [H c3].
  apply andb_true_iff in H as [c1 c2].
  set (n := s_n s) in *. set (bs := s_bs s) in *. set (F := s_F s) in *.
  assert (HA := rows_len_ok_sound _ _ c1). assert (HB := rows_len_ok_sound _ _ c2).
  assert (HL := rows_len_ok_sound _ _ c3). assert (HC := rows_len_ok_sound _ _ c4).
  assert (Hbl : RowsLen n bs) by apply kbasis_len.
  assert (HE : forall i, i < length (s_E s) -> nth i (s_E s) [] = lincomb n (nth i (s_T s) []) (s_A s)).
  { intros i Hi. unfold s_E in *. rewrite length_map in Hi. apply (nth_map_d (fun t => lincomb n t (s_A s)) _ [] []), Hi. }
  assert (Hnb : length bs = length (free_cols n (s_piv s))) by (unfold bs, s_bs, kbasis; rewrite length_map; reflexivity).
  assert (Hbk : forall b, In b bs -> InKer (s_A s) b).
  { intros b Hb. rewrite forallb_forall in c11. apply ker_of_forallb, c11, Hb. }
  assert (Hu : forall i g, i < length bs -> In g (free_cols n (s_piv s)) ->
             nth g (nth i bs []) false = (g =? nth i (free_cols n (s_piv s)) 0)).
  { intros i g Hi Hg. rewrite forallb_forall in c12.
    specialize (c12 i (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) Hi))). rewrite forallb_forall in c12.
    apply Bool.eqb_prop, c12, Hg. }
  assert (Hphi : forall b, In b bs -> InRowSpace n (s_B s) (phi n (s_L s) (s_C s) b)).
  { intros b Hb. destruct (In_nth bs b [] Hb) as [i [Hi <-]]. rewrite forallb_forall in c14.
    exists (nth i (s_CS s) []). apply beq_list_eq, c14. apply in_seq. lia. }
  assert (Hcomp : forall v, length v = n -> InKer (s_A s) v -> (forall c, In c (s_C s) -> dot c v = false) ->
            InRowSpace n (s_B s) v).
  { intros v Hv Hvk Hc. apply (completeness n (s_B s) (s_A s) (s_L s) (s_C s) (s_E s) (s_T s) (s_piv s) bs);
      assumption. }
  split; [|split; [|split; [|split; [|split; [|split]]]]].
  - intros a b Ha Hb. rewrite forallb_forall in c6. exact (perp_of_forallb a _ (c6 a Ha) b Hb).
  - intros l Hl. rewrite forallb_forall in c7. apply ker_of_forallb, c7, Hl.
  - intros c b Hc Hb. rewrite forallb_forall in c8. exact (perp_of_forallb c _ (c8 c Hc) b Hb).
  - apply beq_mat_eq, c9.
  - exact Hcomp.
  - intros v Hv Hvk Hnot. unfold low_ok in c15. destruct (s_exh s) eqn:Hexh.
    + pose proof (ker_span n (s_A s) (s_E s) (s_T s) (s_piv s) bs HA Hbl c10 HE Hnb Hbk Hu v Hv Hvk) as Hspan.
      assert (Hz : length (zeros n) = n) by (unfold zeros; apply repeat_length).
      pose proof (exh_sound n _ bs Hbl (zeros n) Hz c15 (sel v (free_cols n (s_piv s)))) as Ht.
      rewrite <- Hspan, (vadd_zeros_r n v Hv) in Ht.
      apply orb_true_iff in Ht as [Ht | Ht]; [apply Nat.leb_le, Ht|].
      exfalso. apply Hnot, Hcomp; [exact Hv | exact Hvk |].
      intros c Hc. rewrite forallb_forall in Ht. apply negb_true_iff, Ht, Hc.
    + apply orb_true_iff in c15 as [c15 | c15]; [apply Nat.eqb_eq in c15; rewrite c15; lia|].
      apply andb_true_iff in c15 as [c15 cfam]. apply andb_true_iff in c15 as [cl1 cl2].
      apply (dist_lower_disjoint n (s_B s) (s_A s) (s_L s) (s_C s) (s_E s) (s_T s) (s_piv s) bs (s_fams s));
        try assumption.
      * apply Nat.eqb_eq, cl1.
      * intros j Hj. rewrite forallb_forall in cfam.
        specialize (cfam j (proj2 (in_seq _ _ _) (conj (Nat.le_0_l _) Hj))). simpl in cfam.
        apply andb_true_iff in cfam as [cfam cmem]. apply andb_true_iff in cfam as [cfam clen].
        apply andb_true_iff in cfam as [cpd cm].
        split; [exact cpd|]. split; [apply Nat.leb_le, cm|].
        intros r Hr. destruct (In_nth _ r [] Hr) as [t [Ht <-]]. rewrite forallb_forall in cmem.
        exists (nth t (nth j (s_famcs s) []) []). apply beq_list_eq, cmem. apply in_seq. lia.
  - apply (dist_upper n (s_B s) (s_A s) (s_wit s) (s_witz s)).
    + apply ker_of_forallb, c16.
    + apply perp_of_forallb, c17.
    + exact c18.
Qed.

Print Assumptions cert_sound.
