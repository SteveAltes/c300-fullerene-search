(* Four explicit 300-vertex cages, all at ordinary complexity 288.
   Research direction: Steve Altes and Remy Altes.
   Mathematical development and verification: Perplexity Computer. *)
From Coq Require Import NArith.
Require Import Certificate MapProof Invariants.
Require Reference CageB CageC CageD.

Theorem A : Verified288 Reference.G 601331%N.
Proof.
  apply (assemble Reference.G Reference.Faces Reference.D 601331%N).
  - exact Reference.certified_cage.
  - exact Reference.certified_distances.
  - exact (Reference.certified_count _ Reference.certified_transmissions).
  - vm_compute. reflexivity.
Qed.
Theorem B : Verified288 CageB.G 572443%N.
Proof.
  apply (assemble CageB.G CageB.Faces CageB.D 572443%N).
  - exact CageB.certified_cage.
  - exact CageB.certified_distances.
  - exact (CageB.certified_count _ CageB.certified_transmissions).
  - vm_compute. reflexivity.
Qed.
Theorem C : Verified288 CageC.G 554796%N.
Proof.
  apply (assemble CageC.G CageC.Faces CageC.D 554796%N).
  - exact CageC.certified_cage.
  - exact CageC.certified_distances.
  - exact (CageC.certified_count _ CageC.certified_transmissions).
  - vm_compute. reflexivity.
Qed.
Theorem D : Verified288 CageD.G 528848%N.
Proof.
  apply (assemble CageD.G CageD.Faces CageD.D 528848%N).
  - exact CageD.certified_cage.
  - exact CageD.certified_distances.
  - exact (CageD.certified_count _ CageD.certified_transmissions).
  - vm_compute. reflexivity.
Qed.

Theorem only_pairs_in_B : forall t, Transmissions CageB.G t ->
  summary t = (276,12,0,0,1144886%N).
Proof.
  apply (summary_sound _ _ _ CageB.certified_distances). vm_compute. reflexivity.
Qed.
Theorem summary_C : forall t, Transmissions CageC.G t ->
  summary t = (279,7,1,1,1109592%N).
Proof.
  apply (summary_sound _ _ _ CageC.certified_distances). vm_compute. reflexivity.
Qed.
Theorem summary_D : forall t, Transmissions CageD.G t ->
  summary t = (278,8,2,0,1057696%N).
Proof.
  apply (summary_sound _ _ _ CageD.certified_distances). vm_compute. reflexivity.
Qed.
Definition DifferentFour (a b c d : Graph) :=
  ~Isomorphic a b /\ ~Isomorphic a c /\ ~Isomorphic a d /\
  ~Isomorphic b c /\ ~Isomorphic b d /\ ~Isomorphic c d.
Theorem pairwise_nonisomorphic : DifferentFour Reference.G CageB.G CageC.G CageD.G.
Proof.
  unfold DifferentFour. repeat split.
  - apply (separate _ _ _ _ A B). discriminate.
  - apply (separate _ _ _ _ A C). discriminate.
  - apply (separate _ _ _ _ A D). discriminate.
  - apply (separate _ _ _ _ B C). discriminate.
  - apply (separate _ _ _ _ B D). discriminate.
  - apply (separate _ _ _ _ C D). discriminate.
Qed.
Theorem four_examples :
  exists a b c d, Verified288 a 601331%N /\ Verified288 b 572443%N /\
    Verified288 c 554796%N /\ Verified288 d 528848%N /\ DifferentFour a b c d.
Proof.
  exists Reference.G, CageB.G, CageC.G, CageD.G.
  exact (conj A (conj B (conj C (conj D pairwise_nonisomorphic)))).
Qed.
Print Assumptions only_pairs_in_B.
Print Assumptions summary_C.
Print Assumptions summary_D.
Print Assumptions pairwise_nonisomorphic.
Print Assumptions four_examples.
