(* Invariance of the sum of transmissions under vertex relabeling.
   Direction: Steve Altes and Remy Altes. Proofs: Perplexity Computer. *)
From Coq Require Import List Arith NArith Permutation Lia.
Require Import Certificate MapProof.
Import ListNotations.
Local Opaque vertices.

(* The binary representation used by the fast count is injective. *)
Lemma map_nodup_binary : forall l,
  nodup N.eq_dec (map N.of_nat l) = map N.of_nat (nodup Nat.eq_dec l).
Proof.
  induction l as [|x xs IH]; [reflexivity |].
  cbn [map nodup].
  destruct (in_dec N.eq_dec (N.of_nat x) (map N.of_nat xs)) as [A | A];
    destruct (in_dec Nat.eq_dec x xs) as [B | B]; simpl; try now rewrite IH.
  - exfalso. apply B. apply in_map_iff in A as [y [E Y]].
    apply Nat2N.inj in E. now subst y.
  - exfalso. apply A. now apply in_map.
Qed.
Theorem count_unary : forall t,
  complexity t = length (nodup Nat.eq_dec (map t vertices)).
Proof.
  intros t. unfold complexity.
  rewrite <- (map_map t N.of_nat vertices), map_nodup_binary, length_map.
  reflexivity.
Qed.

(* A permutation of all 300 vertices with a left inverse on that set
   and edge preservation in both directions. *)
Definition Isomorphic (g h : Graph) :=
  exists f b : nat -> nat,
    Permutation (map f vertices) vertices /\
    (forall i, valid i -> b (f i) = i) /\
    (forall x y, edge g x y -> edge h (f x) (f y)) /\
    (forall x y, edge h x y -> edge g (b x) (b y)).

Lemma mapped_vertex : forall f, Permutation (map f vertices) vertices ->
  forall x, valid x -> valid (f x).
Proof.
  intros f P x V. apply vertex_in. eapply Permutation_in; [exact P |].
  apply in_map. now apply vertex_in.
Qed.
Lemma mapped_walk : forall g h f,
  (forall x y, edge g x y -> edge h (f x) (f y)) ->
  forall x y n, Walk g x y n -> Walk h (f x) (f y) n.
Proof.
  intros g h f E x y n W. induction W; [constructor |].
  eapply wstep; [apply E; eassumption | assumption].
Qed.

Lemma nat_sum_perm : forall xs ys, Permutation xs ys ->
  fold_right Nat.add 0 xs = fold_right Nat.add 0 ys.
Proof. intros xs ys H. induction H; simpl; lia. Qed.
Lemma binary_sum_perm : forall xs ys, Permutation xs ys ->
  fold_right N.add 0%N xs = fold_right N.add 0%N ys.
Proof.
  intros xs ys H. induction H; cbn [fold_right].
  - reflexivity.
  - now rewrite IHPermutation.
  - rewrite !N.add_assoc, (N.add_comm y x). reflexivity.
  - now rewrite IHPermutation1, IHPermutation2.
Qed.

Definition mass (d : Labels) :=
  fold_right N.add 0%N (map (fun i => N.of_nat (totals d i)) vertices).

Lemma relabel_totals : forall g h d p (f b : nat -> nat),
  Exact g d -> Exact h p ->
  Permutation (map f vertices) vertices ->
  (forall i, valid i -> b (f i) = i) ->
  (forall x y, edge g x y -> edge h (f x) (f y)) ->
  (forall x y, edge h x y -> edge g (b x) (b y)) ->
  forall s, valid s -> totals d s = totals p (f s).
Proof.
  intros g h d p f b D Q P L F B.
  pose proof (mapped_vertex f P) as V.
  assert (R : forall s x, valid s -> valid x -> d s x = p (f s) (f x)).
  { intros s x S X. destruct (D s S x X) as [W A].
    destruct (Q (f s) (V s S) (f x) (V x X)) as [U C].
    apply Nat.le_antisymm.
    - apply A. pose proof (mapped_walk h g b B _ _ _ U) as Z.
      now rewrite (L x X), (L s S) in Z.
    - apply C. exact (mapped_walk g h f F _ _ _ W).
  }
  intros s S. unfold totals, sumrow. apply nat_sum_perm.
  eapply Permutation_trans; [| exact (Permutation_map (p (f s)) P)].
  rewrite map_map.
  assert (A : map (d s) vertices = map (fun i => p (f s) (f i)) vertices).
  { apply map_ext_in. intros i I. apply R; [exact S | now apply vertex_in]. }
  rewrite A. apply Permutation_refl.
Qed.

Theorem mass_invariant : forall g h d p, Exact g d -> Exact h p ->
  Isomorphic g h -> mass d = mass p.
Proof.
  intros g h d p D Q [f [b [P [L [F B]]]]].
  pose proof (relabel_totals g h d p f b D Q P L F B) as T.
  unfold mass. apply binary_sum_perm.
  eapply Permutation_trans; [| exact (Permutation_map (fun i => N.of_nat (totals p i)) P)].
  rewrite map_map.
  assert (A : map (fun i => N.of_nat (totals d i)) vertices =
              map (fun i => N.of_nat (totals p (f i))) vertices).
  { apply map_ext_in. intros i I. f_equal. apply T. now apply vertex_in. }
  rewrite A. apply Permutation_refl.
Qed.

Definition Verified288 (g : Graph) (w : N) :=
  exists fs d, CageData g fs /\ Exact g d /\ Transmissions g (totals d) /\
    length (nodup Nat.eq_dec (map (totals d) vertices)) = 288 /\ mass d = (w+w)%N.

Theorem assemble : forall g fs d w,
  Cubic g /\ ThreeConnected g /\ faceb g fs = true ->
  Exact g d -> complexity (totals d) = 288 -> mass d = (w+w)%N ->
  Verified288 g w.
Proof.
  intros g fs d w K E C M. exists fs,d. rewrite <- count_unary.
  exact (conj (data_sound g fs K) (conj E (conj (exact_totals _ _ E) (conj C M)))).
Qed.
Theorem separate : forall g h w z,
  Verified288 g w -> Verified288 h z -> w <> z -> ~ Isomorphic g h.
Proof.
  intros g h w z [fs [d [_ [D [_ [_ M]]]]]] [gs [p [_ [P [_ [_ U]]]]]] Nw I.
  pose proof (mass_invariant g h d p D P I) as A.
  rewrite M, U in A. lia.
Qed.
Print Assumptions count_unary.
Print Assumptions mass_invariant.
Print Assumptions separate.
