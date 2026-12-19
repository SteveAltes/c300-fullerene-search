(* Equality of the adjacency functions, not just a match of two scores.
   Direction: Steve Altes and Remy Altes. Proof: Perplexity Computer. *)
From Coq Require Import List.
Require Import Certificate Family Batch Reference.
Import ListNotations.

Theorem reference_is_case_342 : nth_error candidates 341 = Some G.
Proof. vm_compute. reflexivity. Qed.
Theorem rejected_in_family : RuledOut G.
Proof.
  apply family_rejected. eapply nth_error_In. exact reference_is_case_342.
Qed.
Print Assumptions reference_is_case_342.
Print Assumptions rejected_in_family.
