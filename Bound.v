(* The explicit witness for 288 distinct transmissions.
   Direction: Steve Altes and Remy Altes. Proofs: Perplexity Computer. *)
From Coq Require Import NArith List.
Require Import Certificate MapProof Reference.

Theorem at_least_288 :
  exists g fs t, CageData g fs /\ Transmissions g t /\ complexity t = 288.
Proof.
  exists G, Faces, (totals D). split.
  - exact (data_sound _ _ certified_cage).
  - split; [exact certified_transmissions |].
    exact (certified_count _ certified_transmissions).
Qed.

(* Number of values occurring once, twice, three times, more often,
   and the sum of all 300 transmissions (twice the Wiener index). *)
Theorem histogram : forall t, Transmissions G t ->
  summary t = (277, 10, 1, 0, 1202662%N).
Proof.
  apply (summary_sound G D _ certified_distances). vm_compute. reflexivity.
Qed.
Theorem diameter : span D = 36.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions at_least_288.
Print Assumptions histogram.
Print Assumptions diameter.
