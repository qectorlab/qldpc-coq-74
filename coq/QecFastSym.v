(* QecFastSym: the dfs3 search of QecFast from one root per automorphism class (QecSym), same statement as
   sector_gen2_lower. Coq 8.20, standard library only (plus the PrimInt63 / PArray primitives of QecFast). *)
From QecCert Require Import QecCert QecDfs QecSym QecFast.
From Coq Require Import NArith List Bool Arith Lia ZArith Uint63.
From Coq Require PArray.
Import ListNotations.
Notation array := PArray.array.

Definition run3_ok (n nA : nat) (A C : list (list bool)) (Ai Qc : array (list int)) (mc D : nat) (cls : nat -> nat) (roots : list nat) : bool :=
  forallb (fun t => let r := nth t roots 0 in
             (r <? n)%nat && dfs3 n C Ai Qc mc D D (s0 n r) (arr_of_list n (map (fun i => (cls i <? t)%nat) (seq 0 n))) (sy0 nA Qc r) (U0 Qc r) 1)
          (seq 0 (length roots)).

Lemma run3_ok_sound : forall n nA A C Ai Qc mc D cls roots, run3_ok n nA A C Ai Qc mc D cls roots = true ->
  forall t, t < length roots -> nth t roots 0 < n /\
     dfs3 n C Ai Qc mc D D (s0 n (nth t roots 0)) (arr_of_list n (map (fun i => (cls i <? t)%nat) (seq 0 n))) (sy0 nA Qc (nth t roots 0)) (U0 Qc (nth t roots 0)) 1 = true.
Proof.
  intros n nA A C Ai Qc mc D cls roots H t Ht. pose proof (forallb_seq _ _ t H Ht) as H1. simpl in H1.
  apply andb_true_iff in H1 as [H1 H2]. split; [apply Nat.ltb_lt, H1 | exact H2].
Qed.

Theorem sym3_core : forall s nA Ai Qc mc D (P : list ((nat -> nat) * (nat -> nat))) cls roots, cert_ok s = true ->
  RowsLen (s_n s) (s_A s) -> RowsLen (s_n s) (s_B s) ->
  DataProp (s_n s) nA (s_A s) Ai Qc ->
  (forall q, q < s_n s -> wt (colv (s_A s) q) <= mc) ->
  (forall pq, In pq P -> AutProp (s_n s) (s_A s) (s_B s) cls pq) ->
  (forall j, j < s_n s -> cls j < length roots /\ exists pq, In pq P /\ fst pq (nth (cls j) roots 0) = j) ->
  (forall t, t < length roots -> nth t roots 0 < s_n s /\
     dfs3 (s_n s) (s_C s) Ai Qc mc D D (s0 (s_n s) (nth t roots 0)) (arr_of_list (s_n s) (map (fun i => (cls i <? t)%nat) (seq 0 (s_n s))))
          (sy0 nA Qc (nth t roots 0)) (U0 Qc (nth t roots 0)) 1 = true) ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s nA Ai Qc mc D P cls roots Hs HAl HBl Hdata Hmc' HP' Hreach Hrun.
  destruct (cert_sound s Hs) as [_ [_ [HCB [_ [Hcomp _]]]]].
  set (n := s_n s) in *. set (A := s_A s) in *. set (B := s_B s) in *. set (C := s_C s) in *.
  assert (Hn : small n = true) by apply (dp_n _ _ _ _ _ Hdata).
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
  assert (Hre : aview n (arr_of_list n (map (fun i => (cls i <? t)%nat) (seq 0 n))) = map (fun i => (cls i <? t)%nat) (seq 0 n))
    by (apply aview_arr_of_list; [exact Hn | rewrite length_map, length_seq; reflexivity]).
  assert (Hgood : Good n A C x).
  { apply (dfs3_sound n nA A C Ai Qc mc D HAl Hmc' Hdata D (s0 n r) (arr_of_list n (map (fun i => (cls i <? t)%nat) (seq 0 n))) (sy0 nA Qc r) (U0 Qc r) 1); try assumption.
    - apply (s0_len n nA A Ai Qc Hdata).
    - unfold arr_of_list. rewrite length_fill. apply length_make_inat, Hn.
    - apply (sy0_len n nA A Ai Qc Hdata).
    - apply (root_SI n nA A Ai Qc HAl Hdata r Hrn).
    - apply (root_UI n nA A Ai Qc Hdata r Hrn).
    - rewrite (s0_view n nA A Ai Qc Hdata r Hrn). rewrite wt_setb, wt_zeros; [reflexivity | unfold zeros; rewrite nth_repeat; reflexivity | rewrite length_zeros; exact Hrn].
    - lia.
    - rewrite (s0_view n nA A Ai Qc Hdata r Hrn). intros i Hi. destruct (Nat.eq_dec i r) as [->|Hne].
      + unfold x. rewrite nth_pv by exact Hrn. unfold p, r, t in *. rewrite Hpr. exact Hvj0.
      + rewrite nth_setb_other in Hi by exact Hne. unfold zeros in Hi. rewrite nth_repeat in Hi. discriminate.
    - rewrite Hre. intros i Hi. assert (Hin : i < n) by (rewrite <- Hxl; apply nth_true_lt, Hi).
      rewrite (nth_map_d (fun i0 => (cls i0 <? t)%nat) (seq 0 n) 0 false i) by (rewrite length_seq; exact Hin).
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

Definition gen3_check (n nA : nat) (A B C : list (list bool)) (Ai Qc : array (list int)) (mc D : nat)
    (gens : list ((nat -> nat) * (nat -> nat))) (words : list (list nat)) (wit : nat -> nat)
    (cls : nat -> nat) (roots : list nat) : bool :=
  let P := map (evalw gens) words in
  data_ok n nA A Ai Qc &&
  rows_len_ok n A && rows_len_ok n B && forallb (fun q => (wt (colv A q) <=? mc)%nat) (seq 0 n) &&
  forallb (aut_check n A B cls) gens &&
  forallb (fun j => (cls j <? length roots)%nat && (wit j <? length P)%nat &&
                    (fst (nth (wit j) P idpq) (nth (cls j) roots 0) =? j)%nat) (seq 0 n) &&
  run3_ok n nA A C Ai Qc mc D cls roots.

Theorem sector_gen3_lower : forall s nA Ai Qc mc D gens words wit cls roots, cert_ok s = true ->
  gen3_check (s_n s) nA (s_A s) (s_B s) (s_C s) Ai Qc mc D gens words wit cls roots = true ->
  forall v, length v = s_n s -> InKer (s_A s) v -> ~ InRowSpace (s_n s) (s_B s) v -> D < wt v.
Proof.
  intros s nA Ai Qc mc D gens words wit cls roots Hs Hchk. unfold gen3_check in Hchk.
  apply andb_true_iff in Hchk as [Hchk Hrun]. apply andb_true_iff in Hchk as [Hchk Hreach].
  apply andb_true_iff in Hchk as [Hchk HG]. apply andb_true_iff in Hchk as [Hchk Hmc].
  apply andb_true_iff in Hchk as [Hchk HBl]. apply andb_true_iff in Hchk as [Hd HAl].
  apply rows_len_ok_sound in HAl. apply rows_len_ok_sound in HBl.
  apply (sym3_core s nA Ai Qc mc D (map (evalw gens) words) cls roots Hs HAl HBl (data_ok_sound _ _ _ _ _ Hd)).
  - intros q Hq. apply Nat.leb_le, (forallb_seq _ _ q Hmc Hq).
  - intros pq Hpq. apply in_map_iff in Hpq as [w [<- _]]. apply aut_evalw; [exact HAl | exact HBl |].
    intros g Hg. rewrite forallb_forall in HG. apply aut_check_sound, HG, Hg.
  - intros j Hj. pose proof (forallb_seq _ _ j Hreach Hj) as H. simpl in H.
    apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
    split; [apply Nat.ltb_lt, H1|]. exists (nth (wit j) (map (evalw gens) words) idpq).
    split; [apply nth_In, Nat.ltb_lt, H2 | apply Nat.eqb_eq, H3].
  - apply (run3_ok_sound _ _ (s_A s) _ _ _ _ _ _ _ Hrun).
Qed.

(* arrays from literal lists (checked by data_ok, nothing assumed about this construction) *)
Definition mk (l : list (list int)) : array (list int) :=
  snd (fold_left (fun (p : int * array (list int)) x => (PrimInt63.add (fst p) 1, PArray.set (snd p) (fst p) x)) l
                 (0%uint63, PArray.make (inat (length l)) [])).

Print Assumptions sector_gen3_lower.
