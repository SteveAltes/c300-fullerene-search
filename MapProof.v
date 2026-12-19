(* What the face computation implies as propositions over the lists.
   Direction: Steve Altes and Remy Altes. Proofs: Perplexity Computer. *)
From Coq Require Import Arith Bool Lia List NArith.
Require Import Certificate.
Import ListNotations.

Definition hits (ds : list (nat * nat)) x :=
  map (@snd nat nat) (filter (fun p => fst p =? x) ds).
Definition FaceSystem (g : Graph) (fs : list (list nat)) :=
  let ds := flat_map darts fs in
  length fs = 152 /\
  length (filter (fun f => length f =? 5) fs) = 12 /\
  length (filter (fun f => length f =? 6) fs) = 140 /\
  (forall f, In f fs -> NoDup f /\ (length f = 5 \/ length f = 6)) /\
  length ds = 900 /\
  (forall x y, In (x,y) ds -> edge g x y) /\
  (forall x y, edge g x y -> count_occ Nat.eq_dec (hits ds x) y = 1).

Theorem face_sound : forall g fs, faceb g fs = true -> FaceSystem g fs.
Proof.
  intros g fs H. unfold faceb in H. unfold FaceSystem. cbn zeta in H |- *.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[[[[L P] X] S] D] E] O].
  split; [now apply Nat.eqb_eq |]. split; [now apply Nat.eqb_eq |].
  split; [now apply Nat.eqb_eq |]. split.
  - intros f F. rewrite forallb_forall in S. specialize (S f F).
    apply andb_true_iff in S as [N A]. split; [now apply distinct_sound |].
    apply orb_true_iff in A. now rewrite !Nat.eqb_eq in A.
  - split; [now apply Nat.eqb_eq |]. split.
    + intros x y I. rewrite forallb_forall in E.
      exact (edge_sound _ _ _ (E (x,y) I)).
    + intros x y [V M]. pose proof (every _ O x V) as A. cbn zeta in A.
      apply andb_true_iff in A as [A All]. apply andb_true_iff in A as [_ U].
      apply distinct_sound in U. apply (proj1 (NoDup_count_occ' Nat.eq_dec _) U).
      rewrite forallb_forall in All. apply mem_true. exact (All y M).
Qed.

(* Sphere interpretation of these data uses the usual surface theorem
   outside Coq. No postulate about surfaces is assumed in these files. *)
Definition CageData (g : Graph) (fs : list (list nat)) :=
  Cubic g /\ ThreeConnected g /\ FaceSystem g fs.
Theorem data_sound : forall g fs, Cubic g /\ ThreeConnected g /\ faceb g fs = true ->
  CageData g fs.
Proof.
  intros g fs [C [T F]]. exact (conj C (conj T (face_sound _ _ F))).
Qed.
Definition summary (t : nat -> nat) :=
  let ts := map (fun i => N.of_nat (t i)) vertices in
  let ms := map (count_occ N.eq_dec ts) (nodup N.eq_dec ts) in
  let n := fun a => count_occ Nat.eq_dec ms a in
  (n 1, n 2, n 3, length (filter (fun a => 3 <? a) ms), fold_right N.add 0%N ts).
Definition span (d : Labels) :=
  list_max (map (fun s => list_max (map (d s) vertices)) vertices).
Local Opaque vertices.
Theorem summary_sound : forall g d data, Exact g d -> summary (totals d) = data ->
  forall t, Transmissions g t -> summary t = data.
Proof.
  intros g d data H D t T. unfold summary in *.
  assert (K : map (fun i => N.of_nat (t i)) vertices =
              map (fun i => N.of_nat (totals d i)) vertices).
  { apply map_ext_in. intros i V. f_equal. apply vertex_in in V.
    exact (unique_total _ _ _ T (exact_totals g d H) i V). }
  rewrite K. exact D.
Qed.
Print Assumptions face_sound.
