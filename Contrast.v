(* Profile separation is necessary but not sufficient. This example
   passes even the sum-of-squares test but fails the ordinary target.
   Direction: Steve Altes and Remy Altes. Proofs: Perplexity Computer. *)
From Coq Require Import List Arith NArith Permutation Lia.
Require Import Certificate Invariants Profiles Family Batch.
Require Control.
Import ListNotations.

Definition squares d x :=
  fold_right N.add 0%N (map (fun k => N.square (N.of_nat k)) (row d x)).
Definition InjectiveSquares (g : Graph) :=
  forall d, Exact g d -> forall x y, valid x -> valid y ->
    squares d x = squares d y -> x = y.

Local Opaque vertices.
Theorem squares_sound : forall g d, Exact g d ->
  length (nodup N.eq_dec (map (squares d) vertices)) = size -> InjectiveSquares g.
Proof.
  intros g d D H p Q x y X Y S.
  assert (M : NoDup (map (squares d) vertices)).
  { eapply NoDup_incl_NoDup with (l := nodup N.eq_dec (map (squares d) vertices)).
    - apply NoDup_nodup.
    - rewrite H, length_map, vertex_count. apply Nat.le_refl.
    - intros z Z. now apply nodup_In in Z.
  }
  eapply (injective_nodup _ _ M).
  - now apply vertex_in.
  - now apply vertex_in.
  - unfold squares in S. rewrite (same_row _ _ _ Q D _ X), (same_row _ _ _ Q D _ Y) in S.
    exact S.
Qed.
Theorem squares_separate : forall g, InjectiveSquares g -> ProfilesSeparate g.
Proof.
  intros g H d D x y X Y P. apply (H d D x y X Y).
  apply binary_sum_perm, Permutation_map. exact P.
Qed.
Theorem control_is_case_70 : nth_error candidates 69 = Some Control.G.
Proof. vm_compute. reflexivity. Qed.
Theorem control_squares : InjectiveSquares Control.G.
Proof.
  apply (squares_sound _ _ Control.certified_distances).
  vm_compute. reflexivity.
Qed.
Theorem control_contrast :
  ProfilesSeparate Control.G /\ ~ Irregular Control.G /\
  (forall t, Transmissions Control.G t -> complexity t = 286).
Proof.
  split; [exact (squares_separate _ control_squares) |].
  split; [exact Control.not_irregular | exact Control.certified_count].
Qed.
(* After cancellation, the first tie of case 70 is exactly
   17+18 = 16+19. Its two sums of squares differ by four. *)
Theorem balanced_pair : forall p, Exact Control.G p ->
  Permutation (16::19::row p 148) (17::18::row p 153).
Proof.
  intros p P.
  assert (X : valid 148) by (unfold valid, size; lia).
  assert (Y : valid 153) by (unfold valid, size; lia).
  rewrite (same_row _ _ _ P Control.certified_distances _ X),
          (same_row _ _ _ P Control.certified_distances _ Y).
  eapply Permutation_trans; [apply arrange_perm |].
  apply Permutation_sym.
  eapply Permutation_trans; [apply arrange_perm |].
  vm_compute. apply Permutation_refl.
Qed.
Theorem two_moments :
  squares Control.D 148 = 40351%N /\ squares Control.D 153 = 40355%N.
Proof. vm_compute. split; reflexivity. Qed.
Print Assumptions control_is_case_70.
Print Assumptions control_squares.
Print Assumptions control_contrast.
Print Assumptions balanced_pair.
Print Assumptions two_moments.
