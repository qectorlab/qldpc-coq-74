(* QecFast: the dfs2 search of QecDfs on primitive arrays (PArray) and 63-bit integers (PrimInt63), checked by
   vm_compute. Coq 8.20, standard library only.

   The model stays the list-of-bool one of QecCert / QecDfs: every state of the fast search is related to a list
   state (aview), and the soundness theorem (dfs3_sound) is the one of dfs2_sound. The data a certificate gives
   besides the rows A are two arrays, checked against A by data_ok:
     Ai.[c] = the qubits of check c (as ints, in any order, without repetition, all below n),
     Qc.[q] = the checks containing qubit q (as ints, without repetition).
   Nothing about them is trusted: data_ok re-derives both from the rows. *)
From QecCert Require Import QecCert QecDfs.
From Coq Require Import NArith List Bool Arith Lia ZArith Uint63.
From Coq Require PArray.
Import ListNotations.
Notation array := PArray.array.

(* ---------- nat <-> int ---------- *)
Definition inat (j : nat) : int := of_Z (Z.of_nat j).
Definition nint (x : int) : nat := Z.to_nat (to_Z x).

Lemma to_Z_inat : forall j, (Z.of_nat j < wB)%Z -> to_Z (inat j) = Z.of_nat j.
Proof. intros j Hj. unfold inat. rewrite of_Z_spec. apply Z.mod_small. lia. Qed.

Lemma nint_inat : forall j, (Z.of_nat j < wB)%Z -> nint (inat j) = j.
Proof. intros j Hj. unfold nint. rewrite to_Z_inat by exact Hj. apply Nat2Z.id. Qed.

Lemma inat_nint : forall x, inat (nint x) = x.
Proof.
  intros x. unfold inat, nint. pose proof (to_Z_bounded x) as [H1 H2]. rewrite Z2Nat.id by exact H1.
  apply of_to_Z.
Qed.

Lemma inat_inj : forall i j, (Z.of_nat i < wB)%Z -> (Z.of_nat j < wB)%Z -> inat i = inat j -> i = j.
Proof. intros i j Hi Hj H. apply (f_equal to_Z) in H. rewrite !to_Z_inat in H by assumption. lia. Qed.

Lemma ltb_inat : forall i j, (Z.of_nat i < wB)%Z -> (Z.of_nat j < wB)%Z -> (inat i <? inat j)%uint63 = (i <? j)%nat.
Proof.
  intros i j Hi Hj. destruct (i <? j)%nat eqn:E.
  - apply ltb_spec. rewrite !to_Z_inat by assumption. apply Nat.ltb_lt in E. lia.
  - destruct (inat i <? inat j)%uint63 eqn:E'; [|reflexivity]. apply ltb_spec in E'. rewrite !to_Z_inat in E' by assumption.
    apply Nat.ltb_ge in E. lia.
Qed.

Lemma nint_lt : forall x m, (Z.of_nat m < wB)%Z -> (x <? inat m)%uint63 = true -> nint x < m.
Proof. intros x m Hm H. apply ltb_spec in H. rewrite to_Z_inat in H by exact Hm. unfold nint. destruct (to_Z_bounded x). apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. lia. Qed.

(* A bound that makes every index conversion exact; the checker tests it (n and nA are tiny in practice). *)
Definition small (m : nat) : bool := (Z.of_nat m <? 1000000)%Z.
Lemma wB_val : wB = 9223372036854775808%Z. Proof. vm_compute. reflexivity. Qed.
Lemma small_wB : forall m, small m = true -> (Z.of_nat m < wB)%Z.
Proof. intros m H. apply Z.ltb_lt in H. rewrite wB_val. lia. Qed.
Lemma small_lt : forall m j, small m = true -> j < m -> (Z.of_nat j < wB)%Z.
Proof. intros m j Hm Hj. pose proof (small_wB m Hm). lia. Qed.
Ltac smallside Hn := first [ exact (small_wB _ Hn) | apply (small_lt _ _ Hn); lia ].

(* ---------- the list view of a bool array ---------- *)
Definition aview (n : nat) (t : array bool) : list bool := map (fun j => PArray.get t (inat j)) (seq 0 n).

Lemma length_aview : forall n t, length (aview n t) = n.
Proof. intros. unfold aview. rewrite length_map, length_seq. reflexivity. Qed.

Lemma nth_aview : forall n t j, j < n -> nth j (aview n t) false = PArray.get t (inat j).
Proof.
  intros n t j Hj. unfold aview. rewrite (nth_map_d (fun j0 => PArray.get t (inat j0)) (seq 0 n) 0 false j) by (rewrite length_seq; exact Hj).
  rewrite seq_nth by exact Hj. reflexivity.
Qed.

Lemma nth_aview_ge : forall n t j, n <= j -> nth j (aview n t) false = false.
Proof. intros n t j Hj. apply nth_overflow. rewrite length_aview. exact Hj. Qed.

Lemma aview_set : forall n t q, small n = true -> q < n -> PArray.length t = inat n ->
  aview n ((PArray.set t (inat q) true)) = setb q (aview n t).
Proof.
  intros n t q Hn Hq Hl. apply (vec_ext n); [apply length_aview | rewrite length_setb; apply length_aview |].
  intros j Hj. rewrite nth_aview by exact Hj. destruct (Nat.eq_dec j q) as [->|Hne].
  - rewrite nth_setb_same by (rewrite length_aview; exact Hq). apply PArray.get_set_same. rewrite Hl.
    rewrite ltb_inat by smallside Hn. apply Nat.ltb_lt, Hq.
  - rewrite nth_setb_other by exact Hne. rewrite PArray.get_set_other; [symmetry; apply nth_aview, Hj|].
    intros E. apply Hne. apply (inat_inj j q); try smallside Hn. symmetry. exact E.
Qed.

Lemma aview_set_i : forall n t q, small n = true -> (q <? inat n)%uint63 = true -> PArray.length t = inat n ->
  aview n (PArray.set t q true) = setb (nint q) (aview n t).
Proof.
  intros n t q Hn Hq Hl. rewrite <- (aview_set n t (nint q) Hn (nint_lt _ _ (small_wB _ Hn) Hq) Hl).
  rewrite inat_nint. reflexivity.
Qed.

Lemma aview_make_false : forall n m, aview n (PArray.make m false) = zeros n.
Proof.
  intros n m. apply (vec_ext n); [apply length_aview | apply length_zeros |]. intros j Hj.
  rewrite nth_aview by exact Hj. rewrite PArray.get_make. unfold zeros. rewrite nth_repeat. reflexivity.
Qed.

(* an array from a list of bools: positions j, j+1, ... of l are set where l has true (nothing is ever cleared) *)
Fixpoint fill (t : array bool) (j : nat) (l : list bool) : array bool :=
  match l with [] => t | b :: l' => fill (if b then (PArray.set t (inat j) true) else t) (S j) l' end.
Definition arr_of_list (n : nat) (l : list bool) : array bool := fill (PArray.make (inat n) false) 0 l.

Lemma length_fill : forall l t j, PArray.length (fill t j l) = PArray.length t.
Proof. induction l as [|b l IH]; intros t j; simpl; [reflexivity|]. rewrite IH. destruct b; [apply PArray.length_set | reflexivity]. Qed.

Lemma fill_get : forall n l t j k, small n = true -> PArray.length t = inat n -> j + length l <= n -> k < n ->
  PArray.get (fill t j l) (inat k) = (PArray.get t (inat k) || (if ((j <=? k) && (k <? j + length l))%nat then nth (k - j) l false else false))%bool.
Proof.
  intros n l. induction l as [|b l IH]; intros t j k Hn Ht Hjl Hk; simpl.
  - replace ((j <=? k) && (k <? j + 0))%nat with false by (symmetry; apply andb_false_iff; destruct (Nat.le_gt_cases j k) as [H|H];
      [right; apply Nat.ltb_ge; lia | left; apply Nat.leb_gt; lia]).
    rewrite orb_false_r. reflexivity.
  - simpl in Hjl. rewrite (IH _ (S j) k Hn) by first [lia | (destruct b; [rewrite PArray.length_set|]; exact Ht)].
    assert (Hj : j < n) by lia.
    assert (Ht' : PArray.get (if b then (PArray.set t (inat j) true) else t) (inat k) = (if (b && (j =? k))%nat then true else PArray.get t (inat k))%bool).
    { destruct b; simpl; [|reflexivity]. destruct (Nat.eqb_spec j k) as [->|Hne].
      - apply PArray.get_set_same. rewrite Ht, ltb_inat by smallside Hn. apply Nat.ltb_lt, Hk.
      - apply PArray.get_set_other. intros E. apply Hne, (inat_inj j k); try smallside Hn. exact E. }
    rewrite Ht'. clear Ht'.
    destruct (Nat.eqb_spec j k) as [->|Hne].
    + replace ((S k <=? k) && (k <? S k + length l))%nat with false by (symmetry; apply andb_false_iff; left; apply Nat.leb_gt; lia).
      replace ((k <=? k) && (k <? k + S (length l)))%nat with true by (symmetry; apply andb_true_iff; split; [apply Nat.leb_le; lia | apply Nat.ltb_lt; lia]).
      rewrite Nat.sub_diag. simpl. destruct b, (PArray.get t (inat k)); reflexivity.
    + replace (j =? k)%nat with false by (symmetry; apply Nat.eqb_neq; exact Hne). rewrite andb_false_r.
      replace (if false then true else PArray.get t (inat k)) with (PArray.get t (inat k)) by reflexivity.
      destruct (Nat.le_gt_cases (S j) k) as [Hle|Hgt].
      * replace ((S j <=? k) && (k <? S j + length l))%nat with ((j <=? k) && (k <? j + S (length l)))%nat
          by (destruct (Nat.lt_ge_cases k (j + S (length l))) as [H|H];
              [ replace (S j <=? k)%nat with true by (symmetry; apply Nat.leb_le; lia); replace (j <=? k)%nat with true by (symmetry; apply Nat.leb_le; lia);
                replace (k <? S j + length l)%nat with true by (symmetry; apply Nat.ltb_lt; lia); replace (k <? j + S (length l))%nat with true by (symmetry; apply Nat.ltb_lt; lia); reflexivity
              | replace (k <? S j + length l)%nat with false by (symmetry; apply Nat.ltb_ge; lia); replace (k <? j + S (length l))%nat with false by (symmetry; apply Nat.ltb_ge; lia);
                rewrite !andb_false_r; reflexivity ]).
        replace (k - j) with (S (k - S j)) by lia. simpl. reflexivity.
      * replace ((S j <=? k) && (k <? S j + length l))%nat with false by (symmetry; apply andb_false_iff; left; apply Nat.leb_gt; lia).
        replace ((j <=? k) && (k <? j + S (length l)))%nat with false by (symmetry; apply andb_false_iff; left; apply Nat.leb_gt; lia).
        reflexivity.
Qed.

Lemma length_make_inat : forall n, small n = true -> PArray.length (PArray.make (inat n) false) = inat n.
Proof.
  intros n Hn. rewrite PArray.length_make. destruct (inat n <=? PArray.max_length)%uint63 eqn:E; [reflexivity|].
  exfalso. apply Bool.not_true_iff_false in E. apply E. apply leb_spec. rewrite to_Z_inat by smallside Hn.
  apply Z.ltb_lt in Hn. vm_compute (to_Z PArray.max_length). lia.
Qed.

Lemma aview_arr_of_list : forall n l, small n = true -> length l = n -> aview n (arr_of_list n l) = l.
Proof.
  intros n l Hn Hl. apply (vec_ext n); [apply length_aview | exact Hl |]. intros j Hj.
  rewrite nth_aview by exact Hj. unfold arr_of_list.
  rewrite (fill_get n l (PArray.make (inat n) false) 0 j Hn); try lia; [|apply length_make_inat, Hn].
  rewrite PArray.get_make.
  replace ((0 <=? j) && (j <? 0 + length l))%nat with true by (symmetry; apply andb_true_iff; split; [apply Nat.leb_le; lia | apply Nat.ltb_lt; lia]).
  rewrite Nat.sub_0_r. reflexivity.
Qed.

Lemma forallb_seq : forall (f : nat -> bool) m i, forallb f (seq 0 m) = true -> i < m -> f i = true.
Proof. intros f m i H Hi. rewrite forallb_forall in H. apply H, in_seq. lia. Qed.

(* ---------- index lists ---------- *)
Definition memb (x : int) (l : list int) : bool := existsb (fun y => (x =? y)%uint63) l.
Lemma memb_spec : forall x l, memb x l = true <-> In x l.
Proof.
  intros x l. unfold memb. rewrite existsb_exists. split.
  - intros [y [Hy He]]. apply eqb_spec in He. subst. exact Hy.
  - intros Hx. exists x. split; [exact Hx | apply eqb_spec; reflexivity].
Qed.
Lemma neq_of_eqb : forall x c : int, (x =? c)%uint63 = false -> c <> x.
Proof. intros x c E H. apply eqb_false_spec in E. apply E. symmetry. exact H. Qed.
Lemma memb_false : forall x l, memb x l = false <-> ~ In x l.
Proof. intros x l. rewrite <- memb_spec. destruct (memb x l); split; congruence. Qed.

Definition vec_of (n : nat) (l : list int) : list bool := map (fun q => memb (inat q) l) (seq 0 n).
Lemma nth_vec_of : forall n l j, j < n -> nth j (vec_of n l) false = memb (inat j) l.
Proof.
  intros n l j Hj. unfold vec_of. rewrite (nth_map_d (fun q => memb (inat q) l) (seq 0 n) 0 false j) by (rewrite length_seq; exact Hj).
  rewrite seq_nth by exact Hj. reflexivity.
Qed.
Lemma length_vec_of : forall n l, length (vec_of n l) = n.
Proof. intros. unfold vec_of. rewrite length_map, length_seq. reflexivity. Qed.

Fixpoint nodupb (l : list int) : bool :=
  match l with [] => true | x :: l' => negb (memb x l') && nodupb l' end.
Lemma nodupb_NoDup : forall l, nodupb l = true -> NoDup l.
Proof.
  induction l as [|x l IH]; intros H; simpl in H; [constructor|].
  apply andb_true_iff in H as [H1 H2]. constructor; [apply memb_false, negb_true_iff, H1 | apply IH, H2].
Qed.
Definition below (m : int) (l : list int) : bool := forallb (fun x => (x <? m)%uint63) l.

(* ---------- the data relation ---------- *)
Definition data_ok (n nA : nat) (A : list (list bool)) (Ai Qc : array (list int)) : bool :=
  small n && small nA && (length A =? nA)%nat &&
  (PArray.length Ai =? inat nA)%uint63 && (PArray.length Qc =? inat n)%uint63 &&
  forallb (fun c => let l := PArray.get Ai (inat c) in
                    nodupb l && below (inat n) l && beq_list (vec_of n l) (nth c A [])) (seq 0 nA) &&
  forallb (fun q => let l := PArray.get Qc (inat q) in
                    nodupb l && below (inat nA) l &&
                    forallb (fun c => Bool.eqb (memb (inat c) l) (nth q (nth c A []) false)) (seq 0 nA)) (seq 0 n).

Record DataProp (n nA : nat) (A : list (list bool)) (Ai Qc : array (list int)) : Prop := mkDataProp {
  dp_n : small n = true;
  dp_nA : small nA = true;
  dp_len : length A = nA;
  dp_Ai : forall c, c < nA -> NoDup (PArray.get Ai (inat c)) /\
            (forall x, In x (PArray.get Ai (inat c)) -> (x <? inat n)%uint63 = true) /\
            (forall q, q < n -> memb (inat q) (PArray.get Ai (inat c)) = nth q (nth c A []) false);
  dp_Qc : forall q, q < n -> NoDup (PArray.get Qc (inat q)) /\
            (forall x, In x (PArray.get Qc (inat q)) -> (x <? inat nA)%uint63 = true) /\
            (forall c, c < nA -> memb (inat c) (PArray.get Qc (inat q)) = nth q (nth c A []) false)
}.

Lemma data_ok_sound : forall n nA A Ai Qc, data_ok n nA A Ai Qc = true -> DataProp n nA A Ai Qc.
Proof.
  intros n nA A Ai Qc H. unfold data_ok in H.
  apply andb_true_iff in H as [H HQ]. apply andb_true_iff in H as [H HAi].
  apply andb_true_iff in H as [H _]. apply andb_true_iff in H as [H _].
  apply andb_true_iff in H as [H Hlen]. apply andb_true_iff in H as [Hn HnA].
  constructor; [exact Hn | exact HnA | apply Nat.eqb_eq, Hlen | |].
  - intros c Hc. pose proof (forallb_seq _ _ c HAi Hc) as H1. simpl in H1.
    apply andb_true_iff in H1 as [H1 H3]. apply andb_true_iff in H1 as [H1 H2].
    split; [apply nodupb_NoDup, H1|]. split.
    + intros x Hx. unfold below in H2. rewrite forallb_forall in H2. apply H2, Hx.
    + intros q Hq. apply beq_list_eq in H3. rewrite <- H3. symmetry. apply nth_vec_of, Hq.
  - intros q Hq. pose proof (forallb_seq _ _ q HQ Hq) as H1. simpl in H1.
    apply andb_true_iff in H1 as [H1 H3]. apply andb_true_iff in H1 as [H1 H2].
    split; [apply nodupb_NoDup, H1|]. split.
    + intros x Hx. unfold below in H2. rewrite forallb_forall in H2. apply H2, Hx.
    + intros c Hc. apply Bool.eqb_prop, (forallb_seq _ _ c H3 Hc).
Qed.

(* ---------- syndrome array and the list of unsatisfied checks ---------- *)
Definition tog (sy : array bool) (c : int) : array bool := PArray.set sy c (negb (PArray.get sy c)).
Definition togs (sy : array bool) (l : list int) : array bool := fold_left tog l sy.

Lemma length_togs : forall l sy, PArray.length (togs sy l) = PArray.length sy.
Proof. induction l as [|c l IH]; intros sy; simpl; [reflexivity|]. rewrite IH. apply PArray.length_set. Qed.

Lemma togs_get : forall l sy c, NoDup l -> (forall x, In x l -> (x <? PArray.length sy)%uint63 = true) ->
  PArray.get (togs sy l) c = xorb (PArray.get sy c) (memb c l).
Proof.
  induction l as [|c0 l IH]; intros sy c Hnd Hb; simpl; [rewrite xorb_false_r; reflexivity|].
  inversion Hnd as [|? ? Hnin Hnd']. subst.
  rewrite (IH (tog sy c0) c Hnd').
  2: { intros x Hx. unfold tog. rewrite PArray.length_set. apply Hb. right. exact Hx. }
  unfold tog. destruct (c =? c0)%uint63 eqn:E.
  - apply eqb_spec in E. subst c0. rewrite PArray.get_set_same by (apply Hb; left; reflexivity).
    replace (memb c l) with false by (symmetry; apply memb_false; exact Hnin).
    unfold memb. cbn [existsb]. try rewrite Uint63.eqb_refl. simpl. destruct (PArray.get sy c); reflexivity.
  - rewrite PArray.get_set_other by (apply eqb_false_spec in E; intros H; apply E; symmetry; exact H).
    unfold memb. cbn [existsb]. try rewrite E. reflexivity.
Qed.

Definition tog2 (p : array bool * list int) (c : int) : array bool * list int :=
  let (sy, U) := p in
  if PArray.get sy c then (PArray.set sy c false, filter (fun x => negb (x =? c)%uint63) U)
  else (PArray.set sy c true, c :: U).
Definition togs2 (p : array bool * list int) (l : list int) : array bool * list int := fold_left tog2 l p.

(* U is exactly the set of indices (in range) where sy is true, without repetition *)
Definition UI (sy : array bool) (U : list int) : Prop :=
  NoDup U /\ forall x, In x U <-> ((x <? PArray.length sy)%uint63 = true /\ PArray.get sy x = true).

Lemma tog2_fst : forall sy U c, fst (tog2 (sy, U) c) = tog sy c.
Proof. intros sy U c. unfold tog2, tog. destruct (PArray.get sy c); reflexivity. Qed.

Lemma UI_tog2 : forall sy U c, UI sy U -> (c <? PArray.length sy)%uint63 = true -> UI (fst (tog2 (sy, U) c)) (snd (tog2 (sy, U) c)).
Proof.
  intros sy U c [Hnd HU] Hc. unfold tog2. destruct (PArray.get sy c) eqn:Ec; simpl.
  - split; [apply NoDup_filter, Hnd|]. intros x. rewrite filter_In, HU, PArray.length_set. split.
    + intros [[H1 H2] H3]. apply negb_true_iff, eqb_false_spec in H3. split; [exact H1|]. rewrite PArray.get_set_other by (intros ->; apply H3; reflexivity). exact H2.
    + intros [H1 H2]. destruct (x =? c)%uint63 eqn:E.
      * apply eqb_spec in E. subst x. rewrite PArray.get_set_same in H2 by exact Hc. discriminate.
      * rewrite PArray.get_set_other in H2 by (apply neq_of_eqb; exact E). split; [split; assumption|]. cbv beta. try rewrite E. reflexivity.
  - assert (Hnin : ~ In c U) by (rewrite HU; intros [_ H]; congruence).
    split; [constructor; assumption|]. intros x. simpl. rewrite HU, PArray.length_set. split.
    + intros [<- | [H1 H2]].
      * split; [exact Hc | apply PArray.get_set_same, Hc].
      * split; [exact H1|]. rewrite PArray.get_set_other; [exact H2|]. intros ->. congruence.
    + intros [H1 H2]. destruct (x =? c)%uint63 eqn:E.
      * apply eqb_spec in E. left. symmetry. exact E.
      * right. rewrite PArray.get_set_other in H2 by (apply neq_of_eqb; exact E). split; assumption.
Qed.

Lemma togs2_fst : forall l sy U, fst (togs2 (sy, U) l) = togs sy l.
Proof.
  induction l as [|c l IH]; intros sy U; [reflexivity|].
  change (fst (togs2 (tog2 (sy, U) c) l) = togs (tog sy c) l).
  rewrite (surjective_pairing (tog2 (sy, U) c)), IH, tog2_fst. reflexivity.
Qed.

Lemma UI_togs2 : forall l sy U, UI sy U -> (forall x, In x l -> (x <? PArray.length sy)%uint63 = true) ->
  UI (fst (togs2 (sy, U) l)) (snd (togs2 (sy, U) l)).
Proof.
  induction l as [|c l IH]; intros sy U HU Hb; [exact HU|].
  change (UI (fst (togs2 (tog2 (sy, U) c) l)) (snd (togs2 (tog2 (sy, U) c) l))).
  rewrite (surjective_pairing (tog2 (sy, U) c)).
  apply IH; [apply UI_tog2; [exact HU | apply Hb; left; reflexivity]|].
  intros x Hx. rewrite tog2_fst. unfold tog. rewrite PArray.length_set. apply Hb. right. exact Hx.
Qed.

(* NoDup indices with a true coordinate each: at most wt many *)
Lemma nodup_le_wt : forall (l : list nat) (v : list bool), NoDup l -> (forall j, In j l -> nth j v false = true) -> length l <= wt v.
Proof.
  induction l as [|j l IH]; intros v Hnd H; simpl; [lia|].
  inversion Hnd as [|? ? Hnin Hnd']. subst.
  assert (Hj : nth j v false = true) by (apply H; left; reflexivity).
  rewrite <- (wt_clr v j Hj). apply le_n_S, IH; [exact Hnd'|].
  intros i Hi. rewrite nth_clr_other; [apply H; right; exact Hi|]. intros ->. contradiction.
Qed.

(* ---------- restricted supports, candidates, choice, packing ---------- *)
Definition rsupp (s e : array bool) (l : list int) : list int :=
  filter (fun q => negb (PArray.get s q) && negb (PArray.get e q)) l.
Lemma rsupp_In : forall s e l x, In x (rsupp s e l) <-> In x l /\ PArray.get s x = false /\ PArray.get e x = false.
Proof.
  intros s e l x. unfold rsupp. rewrite filter_In, andb_true_iff, !negb_true_iff. tauto.
Qed.

Fixpoint choose3 (s e : array bool) (Ai : array (list int)) (U : list int) : option (int * list int) :=
  match U with
  | [] => None
  | c :: U' =>
      let r := rsupp s e (PArray.get Ai c) in
      match choose3 s e Ai U' with
      | None => Some (c, r)
      | Some (c', r') => if (length r <? length r')%nat then Some (c, r) else Some (c', r')
      end
  end.
Lemma choose3_some : forall s e Ai U c r, choose3 s e Ai U = Some (c, r) -> In c U /\ r = rsupp s e (PArray.get Ai c).
Proof.
  intros s e Ai U. induction U as [|c0 U IH]; intros c r H; simpl in H; [discriminate|].
  destruct (choose3 s e Ai U) as [[c' r']|] eqn:E.
  - destruct (length (rsupp s e (PArray.get Ai c0)) <? length r')%nat.
    + injection H as <- <-. split; [left; reflexivity | reflexivity].
    + injection H as <- <-. destruct (IH c' r' eq_refl) as [H1 H2]. split; [right; exact H1 | exact H2].
  - injection H as <- <-. split; [left; reflexivity | reflexivity].
Qed.
Lemma choose3_none : forall s e Ai U, choose3 s e Ai U = None -> U = [].
Proof. intros s e Ai [|c U] H; [reflexivity|]. simpl in H. destruct (choose3 s e Ai U) as [[c' r']|]; [destruct (_ <? _)%nat|]; discriminate. Qed.

Fixpoint packl (s e : array bool) (Ai : array (list int)) (U : list int) (used : array bool) : list (list int) :=
  match U with
  | [] => []
  | c :: U' =>
      let r := rsupp s e (PArray.get Ai c) in
      if forallb (fun q => negb (PArray.get used q)) r
      then r :: packl s e Ai U' (fold_left (fun u q => PArray.set u q true) r used)
      else packl s e Ai U' used
  end.

Lemma packl_in : forall s e Ai U used r, In r (packl s e Ai U used) -> exists c, In c U /\ r = rsupp s e (PArray.get Ai c).
Proof.
  intros s e Ai U. induction U as [|c U IH]; intros used r H; simpl in H; [contradiction|].
  destruct (forallb (fun q => negb (PArray.get used q)) (rsupp s e (PArray.get Ai c))).
  - destruct H as [<- | H]; [exists c; split; [left; reflexivity | reflexivity]|].
    destruct (IH _ _ H) as [c' [Hc' Hr]]. exists c'. split; [right; exact Hc' | exact Hr].
  - destruct (IH _ _ H) as [c' [Hc' Hr]]. exists c'. split; [right; exact Hc' | exact Hr].
Qed.

Definition marked (used : array bool) (r : list int) : Prop := forall q, In q r -> (q <? PArray.length used)%uint63 = true -> PArray.get used q = true.

Lemma length_mark : forall r used, PArray.length (fold_left (fun u q => PArray.set u q true) r used) = PArray.length used.
Proof. induction r as [|q r IH]; intros used; simpl; [reflexivity|]. rewrite IH. apply PArray.length_set. Qed.

Lemma mark_get : forall r used q, PArray.get (fold_left (fun u q => PArray.set u q true) r used) q =
  (PArray.get used q || (memb q r && (q <? PArray.length used)%uint63))%bool.
Proof.
  induction r as [|q0 r IH]; intros used q; simpl; [try rewrite andb_false_l; try rewrite orb_false_r; reflexivity|].
  rewrite IH. rewrite PArray.length_set. unfold memb. cbn [existsb].
  destruct (q =? q0)%uint63 eqn:E.
  - apply eqb_spec in E. subst q0. destruct (q <? PArray.length used)%uint63 eqn:Hl.
    + rewrite PArray.get_set_same by exact Hl. simpl. rewrite orb_true_r. reflexivity.
    + rewrite PArray.get_out_of_bounds by (rewrite PArray.length_set; exact Hl).
      rewrite PArray.get_out_of_bounds by exact Hl. rewrite PArray.default_set. simpl. rewrite andb_false_r. reflexivity.
  - rewrite PArray.get_set_other by (apply neq_of_eqb; exact E). reflexivity.
Qed.

Lemma length_vor : forall a b, length (vor a b) = Nat.max (length a) (length b).
Proof. induction a as [|x xs IH]; intros [|y ys]; simpl; try reflexivity; try lia. rewrite IH. reflexivity. Qed.

(* the list view of the marked array *)
Lemma aview_mark : forall n r used, small n = true -> PArray.length used = inat n ->
  aview n (fold_left (fun u q => PArray.set u q true) r used) = vor (aview n used) (vec_of n r).
Proof.
  intros n r used Hn Hl. apply (vec_ext n); [apply length_aview | |].
  - rewrite length_vor, length_aview, length_vec_of. lia.
  - intros j Hj. rewrite nth_aview, nth_vor, nth_aview, nth_vec_of by exact Hj. rewrite mark_get, Hl.
    rewrite ltb_inat by smallside Hn. replace (j <? n)%nat with true by (symmetry; apply Nat.ltb_lt, Hj).
    rewrite andb_true_r. reflexivity.
Qed.

(* every chosen support is disjoint from the array it was tested against *)
Lemma packl_unmarked : forall n s e Ai U used r, small n = true -> PArray.length used = inat n ->
  In r (packl s e Ai U used) -> disj (vec_of n r) (aview n used) = true.
Proof.
  intros n s e Ai U. induction U as [|c U IH]; intros used r Hn Hl H; simpl in H; [contradiction|].
  destruct (forallb (fun q0 => negb (PArray.get used q0)) (rsupp s e (PArray.get Ai c))) eqn:Ef.
  - destruct H as [<- | H].
    + apply disj_of_nth. intros j. destruct (Nat.lt_ge_cases j n) as [Hj|Hj].
      * rewrite nth_vec_of, nth_aview by exact Hj. destruct (memb (inat j) (rsupp s e (PArray.get Ai c))) eqn:Em; [|reflexivity].
        apply memb_spec in Em. rewrite forallb_forall in Ef. specialize (Ef _ Em). apply negb_true_iff in Ef. rewrite Ef. reflexivity.
      * rewrite nth_overflow by (rewrite length_vec_of; exact Hj). reflexivity.
    + specialize (IH _ r Hn ltac:(rewrite length_mark; exact Hl) H). rewrite aview_mark in IH by assumption.
      apply (disj_vor_l _ _ _ IH).
  - apply (IH _ r Hn Hl H).
Qed.

Lemma packl_pairwise : forall n s e Ai U used, small n = true -> PArray.length used = inat n ->
  pairwise_disj (map (vec_of n) (packl s e Ai U used)) = true.
Proof.
  intros n s e Ai U. induction U as [|c U IH]; intros used Hn Hl; simpl; [reflexivity|].
  destruct (forallb (fun q0 => negb (PArray.get used q0)) (rsupp s e (PArray.get Ai c))) eqn:Ef; [|apply IH; assumption].
  simpl. rewrite IH by (try rewrite length_mark; assumption). rewrite andb_true_r.
  apply forallb_forall. intros z Hz. apply in_map_iff in Hz as [r [<- Hr]].
  pose proof (packl_unmarked n s e Ai U _ r Hn ltac:(rewrite length_mark; exact Hl) Hr) as Hd.
  rewrite aview_mark in Hd by assumption. rewrite disj_comm. apply (disj_vor_r _ _ _ Hd).
Qed.

Lemma memb_filter : forall (p : int -> bool) x l, memb x (filter p l) = (memb x l && p x)%bool.
Proof.
  intros p x l. destruct (memb x (filter p l)) eqn:E.
  - apply memb_spec, filter_In in E as [H1 H2]. apply memb_spec in H1. rewrite H1, H2. reflexivity.
  - apply memb_false in E. destruct (memb x l) eqn:E1; [|reflexivity]. apply memb_spec in E1.
    destruct (p x) eqn:E2; [|reflexivity]. exfalso. apply E, filter_In. split; assumption.
Qed.

Lemma nth_restrict : forall a s e j, length s = length a -> length e = length a ->
  nth j (restrict a s e) false = (nth j a false && negb (nth j s false) && negb (nth j e false))%bool.
Proof.
  induction a as [|x a IH]; intros [|y s] [|z e] j Hs He; simpl in Hs, He; try discriminate.
  - simpl. destruct j; reflexivity.
  - injection Hs as Hs. injection He as He. destruct j as [|j]; simpl; [reflexivity | apply IH; assumption].
Qed.

Lemma length_restrict : forall n a s e, length a = n -> length s = n -> length e = n -> length (restrict a s e) = n.
Proof.
  intros n a. revert n. induction a as [|x a IH]; intros n [|y s] [|z e] Ha Hs He; simpl in *; try lia.
  destruct n as [|n]; [discriminate|]. simpl. f_equal. apply IH; lia.
Qed.

(* ---------- the search ---------- *)
Fixpoint go3 (rec : int -> array bool -> bool) (qs : list int) (e : array bool) : bool :=
  match qs with [] => true | q :: qs' => rec q e && go3 rec qs' (PArray.set e q true) end.

Section Search3.
Variables (n nA : nat) (A C : list (list bool)) (Ai Qc : array (list int)) (mc D : nat).
Hypothesis HA : forall a, In a A -> length a = n.
Hypothesis Hmc : forall q, q < n -> wt (colv A q) <= mc.
Hypothesis Hdata : DataProp n nA A Ai Qc.

Definition SI (s sy : array bool) : Prop := forall c, c < nA -> PArray.get sy (inat c) = dot (nth c A []) (aview n s).

Fixpoint dfs3 (fuel : nat) (s e sy : array bool) (U : list int) (w : nat) : bool :=
  match choose3 s e Ai U with
  | None => forallb (fun c => negb (dot c (aview n s))) C
  | Some (cb, r) =>
      if (mc * (D - w) <? length U)%nat then true else
      if (D - w <? length (packl s e Ai U (PArray.make (inat n) false)))%nat then true else
      match r with
      | [] => true
      | _ :: _ =>
        match fuel with
        | 0 => false
        | S f => go3 (fun q e' => let p := togs2 (sy, U) (PArray.get Qc q) in
                                   dfs3 f (PArray.set s q true) e' (fst p) (snd p) (S w)) r e
        end
      end
  end.

Lemma Hn : small n = true. Proof using Hdata. apply (dp_n _ _ _ _ _ Hdata). Qed.
Lemma HnA : small nA = true. Proof using Hdata. apply (dp_nA _ _ _ _ _ Hdata). Qed.

Lemma go3_sound : forall (P : list bool -> Prop) rec qs e, PArray.length e = inat n ->
  (forall q, In q qs -> (q <? inat n)%uint63 = true) ->
  go3 rec qs e = true ->
  (forall q e', In q qs -> PArray.length e' = inat n -> rec q e' = true ->
     forall x, nth (nint q) x false = true -> Disj x (aview n e') -> P x) ->
  forall x, (exists q, In q qs /\ nth (nint q) x false = true) -> Disj x (aview n e) -> P x.
Proof using Hdata.
  intros P rec. induction qs as [|q0 qs IH]; intros e He Hb Hgo Hrec x [q [Hin Hq]] Hd; [contradiction|].
  simpl in Hgo. apply andb_true_iff in Hgo as [H0 H1].
  destruct (nth (nint q0) x false) eqn:Hx0.
  - apply (Hrec q0 e (or_introl eq_refl) He H0 x Hx0 Hd).
  - assert (Hq0 : nint q0 < n) by (apply nint_lt; [apply small_wB, Hn | apply Hb; left; reflexivity]).
    apply (IH (PArray.set e q0 true)); [rewrite PArray.length_set; exact He | intros q' Hq'; apply Hb; right; exact Hq' | exact H1 | | |].
    + intros q' e' Hq' Hl Hr. apply (Hrec q' e' (or_intror Hq') Hl Hr).
    + destruct Hin as [<- | Hin]; [congruence|]. exists q. split; assumption.
    + rewrite <- (inat_nint q0), aview_set by (try apply Hn; assumption).
      intros j Hj. rewrite nth_setb_other; [apply Hd, Hj|]. intros ->. congruence.
Qed.

Lemma vec_of_rsupp : forall s e c, c < nA -> PArray.length s = inat n -> PArray.length e = inat n ->
  vec_of n (rsupp s e (PArray.get Ai (inat c))) = restrict (nth c A []) (aview n s) (aview n e).
Proof using HA Hdata.
  intros s e c Hc Hs He. destruct (dp_Ai _ _ _ _ _ Hdata c Hc) as [_ [_ HAc]].
  assert (HcA : In (nth c A []) A) by (apply nth_In; rewrite (dp_len _ _ _ _ _ Hdata); exact Hc).
  apply (vec_ext n); [apply length_vec_of | apply (length_restrict n); try apply length_aview; apply HA, HcA |].
  intros j Hj. rewrite nth_vec_of by exact Hj. rewrite nth_restrict by (rewrite length_aview; symmetry; apply HA, HcA).
  rewrite !nth_aview by exact Hj. unfold rsupp. rewrite memb_filter, HAc by exact Hj. rewrite andb_assoc. reflexivity.
Qed.

(* the candidates of an unsatisfied check, in the model *)
Lemma rsupp_sound : forall s e c x, c < nA -> PArray.length s = inat n -> PArray.length e = inat n ->
  In x (rsupp s e (PArray.get Ai (inat c))) ->
  nint x < n /\ nth (nint x) (nth c A []) false = true /\ nth (nint x) (aview n s) false = false /\ nth (nint x) (aview n e) false = false.
Proof using Hdata.
  intros s e c x Hc Hs He Hx. apply rsupp_In in Hx as [Hin [Hsx Hex]].
  destruct (dp_Ai _ _ _ _ _ Hdata c Hc) as [_ [Hbel HAc]].
  assert (Hxn : nint x < n) by (apply nint_lt; [apply small_wB, Hn | apply Hbel, Hin]).
  split; [exact Hxn|]. rewrite <- HAc by exact Hxn. rewrite !nth_aview by exact Hxn. rewrite inat_nint.
  split; [apply memb_spec; exact Hin|]. split; assumption.
Qed.

Lemma rsupp_complete : forall s e c j, c < nA -> j < n ->
  nth j (nth c A []) false = true -> nth j (aview n s) false = false -> nth j (aview n e) false = false ->
  In (inat j) (rsupp s e (PArray.get Ai (inat c))).
Proof using Hdata.
  intros s e c j Hc Hj Ha Hs He. destruct (dp_Ai _ _ _ _ _ Hdata c Hc) as [_ [_ HAc]].
  apply rsupp_In. rewrite !nth_aview in * by exact Hj. split; [|split; assumption].
  apply memb_spec. rewrite HAc by exact Hj. exact Ha.
Qed.

Lemma U_unsat : forall s sy U c, SI s sy -> UI sy U -> PArray.length sy = inat nA -> In c U ->
  nint c < nA /\ dot (nth (nint c) A []) (aview n s) = true.
Proof using Hdata.
  intros s sy U c HSI [_ HU] Hl Hc. apply HU in Hc as [H1 H2]. rewrite Hl in H1.
  assert (Hcn : nint c < nA) by (apply nint_lt; [apply small_wB, HnA | exact H1]).
  split; [exact Hcn|]. rewrite <- HSI by exact Hcn. rewrite inat_nint. exact H2.
Qed.

Lemma length_U : forall s sy U, SI s sy -> UI sy U -> PArray.length sy = inat nA -> length U <= wt (synd A (aview n s)).
Proof using Hdata.
  intros s sy U HSI HU Hl. pose proof (proj1 HU) as Hnd.
  rewrite <- (length_map nint U).
  apply nodup_le_wt.
  - apply (NoDup_map_inv inat). rewrite map_map. rewrite (map_ext_in _ (fun x => x)); [rewrite map_id; exact Hnd|].
    intros x _. apply inat_nint.
  - intros j Hj. apply in_map_iff in Hj as [c [<- Hc]]. rewrite (nth_synd A).
    apply (U_unsat s sy U c HSI HU Hl Hc).
Qed.

(* the packing bound *)
Lemma pack3_bound : forall s e sy U x, PArray.length s = inat n -> PArray.length e = inat n -> PArray.length sy = inat nA ->
  SI s sy -> UI sy U -> length x = n -> InKer A x -> Sub (aview n s) x -> Disj x (aview n e) ->
  length (packl s e Ai U (PArray.make (inat n) false)) <= wt (vadd x (aview n s)).
Proof using HA Hdata.
  intros s e sy U x Hs He Hl HSI HU Hx Hxk Hsub Hd.
  rewrite <- (length_map (vec_of n)). apply disjoint_bound; [apply packl_pairwise; [apply Hn | apply length_make_inat, Hn]|].
  intros z Hz. apply in_map_iff in Hz as [r [<- Hr]].
  destruct (packl_in _ _ _ _ _ _ Hr) as [c [Hc ->]].
  destruct (U_unsat s sy U c HSI HU Hl Hc) as [Hcn Hdot].
  rewrite <- (inat_nint c). rewrite (vec_of_rsupp s e (nint c) Hcn Hs He).
  assert (HcA : In (nth (nint c) A []) A) by (apply nth_In; rewrite (dp_len _ _ _ _ _ Hdata); exact Hcn).
  assert (Hal : length (nth (nint c) A []) = n) by (apply HA, HcA).
  rewrite (dot_restrict (nth (nint c) A []) (aview n s) (aview n e) x); try (rewrite Hal; first [apply length_aview | exact Hx]); try assumption.
  rewrite dot_vadd, (Hxk _ HcA), Hdot. reflexivity.
Qed.

Lemma dfs3_sound : forall fuel s e sy U w,
  PArray.length s = inat n -> PArray.length e = inat n -> PArray.length sy = inat nA ->
  SI s sy -> UI sy U -> w = wt (aview n s) -> 0 < w ->
  dfs3 fuel s e sy U w = true ->
  forall x, length x = n -> InKer A x -> Sub (aview n s) x -> Disj x (aview n e) -> wt x <= D -> Good n A C x.
Proof using HA Hmc Hdata.
  induction fuel as [|f IH]; intros s e sy U w Hs He Hsy HSI HU Hw Hw0 Hdfs x Hx Hxk Hsub Hd HxD;
    simpl in Hdfs; destruct (choose3 s e Ai U) as [[cb r]|] eqn:Hch.
  (* zero syndrome *)
  all: assert (Hzero : choose3 s e Ai U = None -> forallb (fun c => negb (dot c (aview n s))) C = true -> Good n A C x)
    by (intros Hnone Hc; apply choose3_none in Hnone; subst U;
        assert (Hsk : InKer A (aview n s))
          by (intros a Ha; destruct (In_nth A a [] Ha) as [k [Hk <-]];
              assert (Hk' : k < nA) by (rewrite <- (dp_len _ _ _ _ _ Hdata); exact Hk);
              rewrite <- (HSI k Hk'); destruct (PArray.get sy (inat k)) eqn:Eg; [|reflexivity];
              exfalso; destruct HU as [_ HU]; apply (HU (inat k)); split; [|exact Eg];
              rewrite Hsy, ltb_inat by smallside HnA; apply Nat.ltb_lt, Hk');
        destruct (existsb (fun c => dot c x) C) eqn:Ex;
        [ right; apply existsb_exists in Ex as [c [Hc' Hcx]];
          exists (vadd x (aview n s)); split; [rewrite length_vadd, length_aview; lia|]; split; [apply InKer_vadd; assumption|];
          split; [exists c; split; [exact Hc'|]; rewrite dot_vadd, Hcx;
                  rewrite forallb_forall in Hc; specialize (Hc c Hc'); apply negb_true_iff in Hc; rewrite Hc; reflexivity|];
          rewrite (wt_sub x (aview n s)) by (try (rewrite length_aview; lia); assumption); lia
        | left; intros c Hc'; destruct (dot c x) eqn:Hcx; [|reflexivity];
          assert (existsb (fun c0 => dot c0 x) C = true) by (apply existsb_exists; exists c; split; assumption);
          congruence ]).
  all: try (apply Hzero; [exact Hch | exact Hdfs]).
  (* the chosen check is unsatisfied *)
  all: destruct (choose3_some _ _ _ _ _ _ Hch) as [HcbU Hr].
  all: destruct (U_unsat s sy U cb HSI HU Hsy HcbU) as [Hcbn Hcbdot].
  all: set (c' := nint cb) in *.
  all: assert (HcA : In (nth c' A []) A) by (apply nth_In; rewrite (dp_len _ _ _ _ _ Hdata); exact Hcbn).
  all: assert (Hal : length (nth c' A []) = n) by (apply HA, HcA).
  all: assert (Hls : length (aview n s) = n) by apply length_aview.
  (* the counting cut *)
  all: assert (Hcut : (mc * (D - w) <? length U)%nat = true -> False)
    by (intros Hlt; apply Nat.ltb_lt in Hlt;
        pose proof (length_U s sy U HSI HU Hsy) as HlU;
        assert (Hsy' : synd A (vadd x (aview n s)) = synd A (aview n s))
          by (unfold synd; apply map_ext_in; intros a Ha; rewrite dot_vadd, (Hxk a Ha); reflexivity);
        pose proof (synd_count A mc n Hmc (wt (vadd x (aview n s))) (vadd x (aview n s)) eq_refl ltac:(rewrite length_vadd, length_aview; lia)) as Hc;
        rewrite Hsy' in Hc; rewrite (wt_sub x (aview n s)) in HxD by (try lia; assumption);
        assert (Hnot : ~ wt (vadd x (aview n s)) <= D - w)
          by (intros Hle; pose proof (Nat.mul_le_mono_l _ _ mc Hle); lia);
        lia).
  all: destruct (mc * (D - w) <? length U)%nat eqn:Hlt; [exfalso; apply Hcut; reflexivity|].
  (* the packing cut *)
  all: assert (Hpack : (D - w <? length (packl s e Ai U (PArray.make (inat n) false)))%nat = true -> False)
    by (intros Hlt2; apply Nat.ltb_lt in Hlt2;
        pose proof (pack3_bound s e sy U x Hs He Hsy HSI HU Hx Hxk Hsub Hd) as Hpb;
        rewrite (wt_sub x (aview n s)) in HxD by (try lia; assumption); lia).
  all: destruct (D - w <? length (packl s e Ai U (PArray.make (inat n) false)))%nat eqn:Hlt2;
    [exfalso; apply Hpack; reflexivity|].
  (* a candidate exists in the model *)
  all: assert (Hax : dot (nth c' A []) (vadd x (aview n s)) = true) by (rewrite dot_vadd, (Hxk _ HcA), Hcbdot; reflexivity).
  all: destruct (dot_true_exists _ _ Hax) as [j Hj]; apply andb_true_iff in Hj as [Haj Hxj]; rewrite nth_vadd in Hxj.
  all: destruct (nth j (aview n s) false) eqn:Hsj; [rewrite (Hsub j Hsj) in Hxj; discriminate|].
  all: rewrite xorb_false_r in Hxj.
  all: assert (Hjn : j < n) by (rewrite <- Hx; apply nth_true_lt, Hxj).
  all: assert (Hej : nth j (aview n e) false = false) by (apply Hd, Hxj).
  all: assert (Hjr : In (inat j) r) by (rewrite Hr; rewrite <- (inat_nint cb); apply rsupp_complete; assumption).
  (* an empty candidate list is impossible *)
  all: destruct r as [|q0 r']; [destruct Hjr|]; try discriminate.
  (* branch *)
  set (P := fun x : list bool => length x = n -> InKer A x -> Sub (aview n s) x -> wt x <= D -> Good n A C x).
  assert (Hbel : forall q, In q (q0 :: r') -> (q <? inat n)%uint63 = true).
  { intros q Hq. rewrite Hr in Hq. apply rsupp_In in Hq as [Hq _]. destruct (dp_Ai _ _ _ _ _ Hdata c' Hcbn) as [_ [Hb _]].
    apply Hb. unfold c'. rewrite inat_nint. exact Hq. }
  apply (go3_sound P _ (q0 :: r') e He Hbel Hdfs); [| | exact Hd | exact Hx | exact Hxk | exact Hsub | exact HxD].
  - intros q e' Hq Hle' Hrec x' Hxq Hd' Hx' Hxk' Hsub' HxD'.
    pose proof (Hbel q Hq) as Hqi.
    rewrite Hr in Hq. rewrite <- (inat_nint cb) in Hq.
    destruct (rsupp_sound s e c' q Hcbn Hs He Hq) as [Hqn [Haq [Hsq Heq]]].
    assert (Hav : aview n (PArray.set s q true) = setb (nint q) (aview n s)) by (apply aview_set_i; try assumption; apply Hn).
    set (sy' := fst (togs2 (sy, U) (PArray.get Qc q))) in *. set (U' := snd (togs2 (sy, U) (PArray.get Qc q))) in *.
    destruct (dp_Qc _ _ _ _ _ Hdata (nint q) Hqn) as [HndQ [HbQ HQ]]. rewrite inat_nint in HndQ, HbQ, HQ.
    assert (HbQ' : forall x0, In x0 (PArray.get Qc q) -> (x0 <? PArray.length sy)%uint63 = true) by (intros x0 Hx0; rewrite Hsy; apply HbQ, Hx0).
    apply (IH (PArray.set s q true) e' sy' U' (S w)); try assumption.
    + rewrite PArray.length_set. exact Hs.
    + unfold sy'. rewrite togs2_fst, length_togs. exact Hsy.
    + intros c Hc. unfold sy'. rewrite togs2_fst. rewrite togs_get by assumption. rewrite HSI by exact Hc.
      rewrite HQ by exact Hc. rewrite Hav. rewrite dot_setb; [reflexivity | exact Hsq | rewrite length_aview; exact Hqn].
    + unfold sy', U'. apply UI_togs2; assumption.
    + rewrite Hav. rewrite wt_setb by (try (rewrite length_aview; exact Hqn); exact Hsq). lia.
    + lia.
    + rewrite Hav. intros i Hi. destruct (Nat.eq_dec i (nint q)) as [->|Hne]; [exact Hxq|].
      rewrite nth_setb_other in Hi by exact Hne. apply Hsub', Hi.
  - exists (inat j). split; [exact Hjr|]. rewrite nint_inat by smallside Hn. exact Hxj.
Qed.
End Search3.

(* ---------- roots ---------- *)
Definition s0 (n : nat) (r : nat) : array bool := PArray.set (PArray.make (inat n) false) (inat r) true.
Definition sy0 (nA : nat) (Qc : array (list int)) (r : nat) : array bool := togs (PArray.make (inat nA) false) (PArray.get Qc (inat r)).
Definition U0 (Qc : array (list int)) (r : nat) : list int := PArray.get Qc (inat r).

Section Roots.
Variables (n nA : nat) (A : list (list bool)) (Ai Qc : array (list int)).
Hypothesis HA : forall a, In a A -> length a = n.
Hypothesis Hdata : DataProp n nA A Ai Qc.

Lemma s0_len : forall r, PArray.length (s0 n r) = inat n.
Proof using Hdata. intros r. unfold s0. rewrite PArray.length_set. apply length_make_inat, (dp_n _ _ _ _ _ Hdata). Qed.

Lemma s0_view : forall r, r < n -> aview n (s0 n r) = setb r (zeros n).
Proof using Hdata.
  intros r Hr. unfold s0. rewrite aview_set; [rewrite aview_make_false; reflexivity | apply (dp_n _ _ _ _ _ Hdata) | exact Hr |].
  apply length_make_inat, (dp_n _ _ _ _ _ Hdata).
Qed.

Lemma sy0_len : forall r, PArray.length (sy0 nA Qc r) = inat nA.
Proof using Hdata. intros r. unfold sy0. rewrite length_togs. apply length_make_inat, (dp_nA _ _ _ _ _ Hdata). Qed.

Lemma root_SI : forall r, r < n -> SI n nA A (s0 n r) (sy0 nA Qc r).
Proof using HA Hdata.
  intros r Hr c Hc. unfold sy0. destruct (dp_Qc _ _ _ _ _ Hdata r Hr) as [Hnd [Hb HQ]].
  rewrite togs_get; [| exact Hnd | intros x Hx; rewrite length_make_inat by apply (dp_nA _ _ _ _ _ Hdata); apply Hb, Hx].
  rewrite PArray.get_make, xorb_false_l, HQ by exact Hc. rewrite s0_view by exact Hr.
  assert (Hcl : length (nth c A []) = n) by (apply HA, nth_In; rewrite (dp_len _ _ _ _ _ Hdata); exact Hc).
  rewrite dot_setb; [rewrite dot_zeros; reflexivity | unfold zeros; rewrite nth_repeat; reflexivity | rewrite length_zeros; exact Hr].
Qed.

Lemma root_UI : forall r, r < n -> UI (sy0 nA Qc r) (U0 Qc r).
Proof using Hdata.
  intros r Hr. destruct (dp_Qc _ _ _ _ _ Hdata r Hr) as [Hnd [Hb HQ]]. unfold UI, U0, sy0.
  split; [exact Hnd|]. intros x.
  rewrite length_togs, length_make_inat by apply (dp_nA _ _ _ _ _ Hdata).
  rewrite togs_get; [| exact Hnd | intros y Hy; rewrite length_make_inat by apply (dp_nA _ _ _ _ _ Hdata); apply Hb, Hy].
  rewrite PArray.get_make, xorb_false_l. split.
  - intros Hx. split; [apply Hb, Hx | apply memb_spec, Hx].
  - intros [_ Hx]. apply memb_spec, Hx.
Qed.
End Roots.

Theorem dfs3_lower : forall n nA A C Ai Qc mc D,
  (forall a, In a A -> length a = n) -> (forall q, q < n -> wt (colv A q) <= mc) -> DataProp n nA A Ai Qc ->
  (forall r, r < n -> dfs3 n C Ai Qc mc D D (s0 n r) (arr_of_list n (root_e n r)) (sy0 nA Qc r) (U0 Qc r) 1 = true) ->
  forall v, length v = n -> InKer A v -> (exists c, In c C /\ dot c v = true) -> D < wt v.
Proof.
  intros n nA A C Ai Qc mc D HA Hmc Hdata Hroots v. remember (wt v) as k eqn:Hk. revert v Hk.
  induction k as [k IH] using lt_wf_ind. intros v Hk Hv Hvk [c [Hc Hcv]].
  destruct (Nat.lt_ge_cases D k) as [Hlt|Hge]; [exact Hlt|exfalso].
  destruct (first_true 0 v) as [r|] eqn:Hf.
  2: { assert (dot c v = false) by (apply dot_all_false; intros j; rewrite (first_true_none v 0 Hf j); apply andb_false_r).
       congruence. }
  destruct (first_true_some v 0 r Hf) as [r' [Hr' [Hvr Hmin]]]. simpl in Hr'. subst r'.
  assert (Hrn : r < n) by (rewrite <- Hv; apply nth_true_lt, Hvr).
  assert (Hn : small n = true) by apply (dp_n _ _ _ _ _ Hdata).
  assert (Hre : aview n (arr_of_list n (root_e n r)) = root_e n r)
    by (apply aview_arr_of_list; [exact Hn | unfold root_e; rewrite length_map, length_seq; reflexivity]).
  assert (Hgood : Good n A C v).
  { apply (dfs3_sound n nA A C Ai Qc mc D HA Hmc Hdata D (s0 n r) (arr_of_list n (root_e n r)) (sy0 nA Qc r) (U0 Qc r) 1); try assumption.
    - apply (s0_len n nA A Ai Qc Hdata).
    - unfold arr_of_list. rewrite length_fill. apply length_make_inat, Hn.
    - apply (sy0_len n nA A Ai Qc Hdata).
    - apply (root_SI n nA A Ai Qc HA Hdata r Hrn).
    - apply (root_UI n nA A Ai Qc Hdata r Hrn).
    - rewrite (s0_view n nA A Ai Qc Hdata r Hrn). rewrite wt_setb, wt_zeros; [reflexivity | unfold zeros; rewrite nth_repeat; reflexivity | rewrite length_zeros; exact Hrn].
    - lia.
    - apply Hroots, Hrn.
    - rewrite (s0_view n nA A Ai Qc Hdata r Hrn). intros j Hj. destruct (Nat.eq_dec j r) as [->|Hne]; [exact Hvr|].
      rewrite nth_setb_other in Hj by exact Hne. unfold zeros in Hj. rewrite nth_repeat in Hj. discriminate.
    - rewrite Hre. intros j Hj. assert (Hjn : j < n) by (rewrite <- Hv; apply nth_true_lt, Hj).
      unfold root_e. rewrite (nth_map_d (fun j0 => j0 <? r) (seq 0 n) 0 false j) by (rewrite length_seq; exact Hjn).
      rewrite seq_nth by exact Hjn. simpl. apply Nat.ltb_ge.
      destruct (Nat.lt_ge_cases j r) as [Hjr|Hjr]; [|exact Hjr]. rewrite (Hmin j Hjr) in Hj. discriminate.
    - lia. }
  destruct Hgood as [Hall | [y [Hy [Hyk [Hyc Hyw]]]]].
  - rewrite (Hall c Hc) in Hcv. discriminate.
  - pose proof (IH (wt y) ltac:(lia) y eq_refl Hy Hyk Hyc). lia.
Qed.

(* ---------- the checker ---------- *)
Definition dfs3_check (n nA : nat) (A C : list (list bool)) (Ai Qc : array (list int)) (mc D : nat) : bool :=
  data_ok n nA A Ai Qc && rows_len_ok n A && forallb (fun q => wt (colv A q) <=? mc) (seq 0 n) &&
  forallb (fun r => dfs3 n C Ai Qc mc D D (s0 n r) (arr_of_list n (root_e n r)) (sy0 nA Qc r) (U0 Qc r) 1) (seq 0 n).

Theorem dfs3_check_sound : forall n nA A C Ai Qc mc D, dfs3_check n nA A C Ai Qc mc D = true ->
  forall v, length v = n -> InKer A v -> (exists c, In c C /\ dot c v = true) -> D < wt v.
Proof.
  intros n nA A C Ai Qc mc D H. unfold dfs3_check in H.
  apply andb_true_iff in H as [H Hr]. apply andb_true_iff in H as [H Hm]. apply andb_true_iff in H as [Hd Hl].
  apply (dfs3_lower n nA A C Ai Qc mc D).
  - apply rows_len_ok_sound, Hl.
  - intros q Hq. rewrite forallb_forall in Hm. apply Nat.leb_le, Hm, in_seq. lia.
  - apply data_ok_sound, Hd.
  - intros r Hrn. rewrite forallb_forall in Hr. apply Hr, in_seq. lia.
Qed.

Theorem sector_dfs3_lower : forall s nA Ai Qc mc D, cert_ok s = true -> dfs3_check (s_n s) nA (s_A s) (s_C s) Ai Qc mc D = true ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s nA Ai Qc mc D Hs Hd v Hv Hvk Hnot.
  destruct (cert_sound s Hs) as [_ [_ [_ [_ [Hcomp _]]]]].
  apply (dfs3_check_sound _ _ _ _ _ _ mc D Hd v Hv Hvk).
  destruct (existsb (fun c => dot c v) (s_C s)) eqn:E.
  - apply existsb_exists in E. exact E.
  - exfalso. apply Hnot, Hcomp; [exact Hv | exact Hvk|]. intros c Hc. destruct (dot c v) eqn:Hcv; [|reflexivity].
    assert (existsb (fun c0 => dot c0 v) (s_C s) = true) by (apply existsb_exists; exists c; split; assumption).
    congruence.
Qed.

Print Assumptions dfs3_check_sound.
Print Assumptions sector_dfs3_lower.
