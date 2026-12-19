(* Equality of entire distance multisets can obstruct transmission
   irregularity even in a graph with trivial automorphism group.
   Direction: Steve Altes and Remy Altes. Proofs: Perplexity Computer. *)
From Coq Require Import List Arith Bool NArith Lia Permutation.
Require Import Certificate Invariants.
Require Reference CageB CageC CageD.
Import ListNotations.

Definition row (d : Labels) x := map (d x) vertices.
Definition ProfileTie (g : Graph) x y :=
  valid x /\ valid y /\ x <> y /\
  forall d, Exact g d -> Permutation (row d x) (row d y).
Definition ProfilesSeparate (g : Graph) :=
  forall d, Exact g d -> forall x y, valid x -> valid y ->
    Permutation (row d x) (row d y) -> x = y.

Local Opaque vertices.
Lemma same_row : forall g d p, Exact g d -> Exact g p ->
  forall s, valid s -> row d s = row p s.
Proof.
  intros g d p D Q s S. unfold row. apply map_ext_in.
  intros x X. apply vertex_in in X.
  destruct (D s S x X) as [W A]. destruct (Q s S x X) as [Z B].
  apply Nat.le_antisymm; [apply A, Z | apply B, W].
Qed.
Theorem irregular_separates : forall g, Irregular g -> ProfilesSeparate g.
Proof.
  intros g [t [T I]] d D x y X Y P. apply I; [exact X | exact Y |].
  pose proof (unique_total _ _ _ T (exact_totals g d D)) as E.
  rewrite (E x X), (E y Y). exact (nat_sum_perm _ _ P).
Qed.
Definition weighted (w : nat -> nat) d s := fold_right Nat.add 0 (map w (row d s)).
Theorem every_weight_tied : forall g x y, ProfileTie g x y ->
  forall d, Exact g d -> forall w, weighted w d x = weighted w d y.
Proof.
  intros g x y [_ [_ [_ H]]] d D w.
  apply nat_sum_perm. exact (Permutation_map w (H d D)).
Qed.

(* Only the permutation lemma is needed. No appeal to sorting correctness. *)
Fixpoint insert (x : nat) (l : list nat) :=
  match l with
  | [] => [x]
  | y :: ys => if x <=? y then x :: l else y :: insert x ys
  end.
Fixpoint arrange (l : list nat) :=
  match l with [] => [] | x :: xs => insert x (arrange xs) end.
Lemma insert_perm : forall x l, Permutation (x::l) (insert x l).
Proof.
  intros x l. induction l as [|y ys IH]; [constructor; constructor |].
  cbn [insert]. destruct (x <=? y); [apply Permutation_refl |].
  eapply Permutation_trans; [apply perm_swap | now apply perm_skip].
Qed.
Lemma arrange_perm : forall l, Permutation l (arrange l).
Proof.
  induction l as [|x xs IH]; [constructor |].
  cbn [arrange]. eapply Permutation_trans; [apply perm_skip; exact IH | apply insert_perm].
Qed.
Theorem tie_sound : forall g d x y, Exact g d ->
  valid x -> valid y -> x <> y ->
  arrange (row d x) = arrange (row d y) -> ProfileTie g x y.
Proof.
  intros g d x y D X Y E H. split; [exact X |]. split; [exact Y |].
  split; [exact E |]. intros p Q.
  rewrite (same_row _ _ _ Q D x X), (same_row _ _ _ Q D y Y).
  eapply Permutation_trans; [apply arrange_perm |].
  rewrite H. apply Permutation_sym, arrange_perm.
Qed.

Theorem peak_profile_ties :
  ProfileTie Reference.G 136 139 /\
  ProfileTie CageB.G 93 295 /\ ProfileTie CageB.G 97 299 /\
  ProfileTie CageC.G 141 149 /\ ProfileTie CageD.G 145 148.
Proof.
  split.
  - apply (tie_sound _ _ _ _ Reference.certified_distances);
      [unfold valid, size; lia | unfold valid, size; lia | discriminate | vm_compute; reflexivity].
  - split.
    + apply (tie_sound _ _ _ _ CageB.certified_distances);
        [unfold valid, size; lia | unfold valid, size; lia | discriminate | vm_compute; reflexivity].
    + split.
      * apply (tie_sound _ _ _ _ CageB.certified_distances);
          [unfold valid, size; lia | unfold valid, size; lia | discriminate | vm_compute; reflexivity].
      * split.
        -- apply (tie_sound _ _ _ _ CageC.certified_distances);
             [unfold valid, size; lia | unfold valid, size; lia | discriminate | vm_compute; reflexivity].
        -- apply (tie_sound _ _ _ _ CageD.certified_distances);
             [unfold valid, size; lia | unfold valid, size; lia | discriminate | vm_compute; reflexivity].
Qed.
Print Assumptions irregular_separates.
Print Assumptions every_weight_tied.
Print Assumptions peak_profile_ties.
