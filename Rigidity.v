(* A repeated transmission is not necessarily the result of a symmetry.
   Research direction: Steve Altes and Remy Altes.
   Mathematical development and verification: Perplexity Computer. *)
From Coq Require Import List Arith NArith Bool Permutation.
Require Import Certificate Invariants.
Require Reference CageB CageC CageD.
Import ListNotations.

Definition Rigid (g : Graph) :=
  forall f b : nat -> nat,
    Permutation (map f vertices) vertices ->
    (forall i, valid i -> b (f i) = i) ->
    (forall x y, edge g x y -> edge g (f x) (f y)) ->
    (forall x y, edge g x y -> edge g (b x) (b y)) ->
    forall x, valid x -> f x = x.

(* An automorphism must preserve T and map each neighbor to a neighbor
   with the same T. Even one-way inclusion suffices to refute an image. *)
Definition Tag := (nat * N * list N)%type.
Definition tag (g : Graph) (t : nat -> nat) x : Tag :=
  (x, N.of_nat (t x), map (fun y => N.of_nat (t y)) (g x)).
Definition possible (u v : Tag) :=
  N.eqb (snd (fst u)) (snd (fst v)) &&
  forallb (fun n => existsb (N.eqb n) (snd v)) (snd u).
Definition rigidb (g : Graph) (t : nat -> nat) :=
  let l := map (tag g t) vertices in
  forallb (fun u => forallb (fun v => negb (possible u v) ||
                           Nat.eqb (fst (fst u)) (fst (fst v))) l) l.

Local Opaque vertices.
Lemma possible_image : forall g t f, Cubic g ->
  (forall x y, edge g x y -> edge g (f x) (f y)) ->
  (forall x, valid x -> t x = t (f x)) ->
  forall x, valid x -> possible (tag g t x) (tag g t (f x)) = true.
Proof.
  intros g t f C F T x X. unfold possible, tag. cbn [fst snd].
  apply andb_true_iff. split.
  - apply N.eqb_eq. now rewrite (T x X).
  - apply forallb_forall. intros n I.
    apply in_map_iff in I as [y [<- Y]].
    assert (E : edge g x y) by now split.
    apply existsb_exists. exists (N.of_nat (t (f y))). split.
    + apply in_map_iff. exists (f y). split; [reflexivity | exact (proj2 (F _ _ E))].
    + apply N.eqb_eq. f_equal. apply T. exact (proj1 (symmetric_edge _ C _ _ E)).
Qed.

Theorem rigidb_sound : forall g d, Cubic g -> Exact g d ->
  rigidb g (totals d) = true -> Rigid g.
Proof.
  intros g d C D H f b P L F B x X.
  pose proof (relabel_totals g g d d f b D D P L F B) as T.
  pose proof (possible_image g _ f C F T x X) as K.
  unfold rigidb in H. cbn zeta in H.
  assert (A : In (tag g (totals d) x) (map (tag g (totals d)) vertices)).
  { apply in_map. now apply vertex_in. }
  assert (U : In (tag g (totals d) (f x)) (map (tag g (totals d)) vertices)).
  { apply in_map. apply vertex_in. exact (mapped_vertex f P x X). }
  rewrite forallb_forall in H. specialize (H _ A).
  rewrite forallb_forall in H. specialize (H _ U).
  rewrite K in H. symmetry. now apply Nat.eqb_eq.
Qed.

Theorem all_rigid :
  Rigid Reference.G /\ Rigid CageB.G /\ Rigid CageC.G /\ Rigid CageD.G.
Proof.
  split.
  - apply (rigidb_sound _ _ (proj1 Reference.certified_cage) Reference.certified_distances).
    vm_compute. reflexivity.
  - split.
    + apply (rigidb_sound _ _ (proj1 CageB.certified_cage) CageB.certified_distances).
      vm_compute. reflexivity.
    + split.
      * apply (rigidb_sound _ _ (proj1 CageC.certified_cage) CageC.certified_distances).
        vm_compute. reflexivity.
      * apply (rigidb_sound _ _ (proj1 CageD.certified_cage) CageD.certified_distances).
        vm_compute. reflexivity.
Qed.
Print Assumptions rigidb_sound.
Print Assumptions all_rigid.
