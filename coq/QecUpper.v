(* QecUpper: the upper-bound clause of a sector certificate, with the length of the vector stated.

   cert_sound (QecCert.v) ends with
       exists v, InKer (s_A s) v /\ wt v = wt (s_wit s) /\ ~ InRowSpace (s_n s) (s_B s) v
   which does not say that v has s_n s coordinates. Read alone, that clause holds for every weight:
   dot stops at the shorter list and every element of the row space has s_n s coordinates, so the
   zero vector followed by a false and d trues satisfies it. cert_ok already checks
   length (s_wit s) =? s_n s, so the clause with the length follows from the same certificate.
   This file adds it without touching QecCert.v. *)
From Coq Require Import NArith List Bool Arith Lia.
From QecCert Require Import QecCert.
Import ListNotations.

Lemma cert_upper : forall s, cert_ok s = true ->
  exists v, length v = s_n s /\ InKer (s_A s) v /\ wt v = wt (s_wit s) /\ ~ InRowSpace (s_n s) (s_B s) v.
Proof.
  intros s H. unfold cert_ok in H.
  apply andb_true_iff in H as [H c18]. apply andb_true_iff in H as [H c17].
  apply andb_true_iff in H as [H c16]. apply andb_true_iff in H as [H c15].
  apply andb_true_iff in H as [H c14]. apply andb_true_iff in H as [H c13].
  apply andb_true_iff in H as [H c12]. apply andb_true_iff in H as [H c11].
  apply andb_true_iff in H as [H c10]. apply andb_true_iff in H as [H c9].
  apply andb_true_iff in H as [H c8]. apply andb_true_iff in H as [H c7].
  apply andb_true_iff in H as [H c6]. apply andb_true_iff in H as [H c5].
  exists (s_wit s). split; [apply Nat.eqb_eq, c5|]. split; [apply ker_of_forallb, c16|]. split; [reflexivity|].
  apply (not_inRowSpace (s_n s) (s_B s) (s_witz s) (s_wit s)); [apply perp_of_forallb, c17 | exact c18].
Qed.

Print Assumptions cert_upper.
