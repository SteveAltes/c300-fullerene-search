(* Transmission certificates on the fixed set {0,...,299}.
   Research direction: Steve Altes and Remy Altes.
   Mathematics, code, computation and initial review: Perplexity Computer.

   No trust in the search program, the distance algorithm or the serializer
   is needed for the theorems on the graph as defined in the Coq instance. *)
From Coq Require Import String Ascii Arith Bool NArith Lia List.
Import ListNotations.
Open Scope nat_scope.

Definition size := 300.
Definition valid (v : nat) := v < size.
Definition vertices := seq 0 size.
Definition Graph := nat -> list nat.
Definition Labels := nat -> nat -> nat.
Definition lookupRows (g : list (list nat)) : Graph := fun x => nth x g [].

Fixpoint digits (s : string) : list nat :=
  match s with
  | EmptyString => []
  | String c rest => (nat_of_ascii c - 48) :: digits rest
  end.
Definition decode (s : string) :=
  let a := digits s in fun i => nth i a 0.
Definition unpack (rows : list string) : Labels :=
  let ds := map decode rows in fun s => nth s ds (fun _ => 0).

Lemma vertex_in : forall x, In x vertices <-> valid x.
Proof.
  intros x. unfold vertices, valid. rewrite in_seq, Nat.add_0_l. lia.
Qed.
Lemma every : forall (P : nat -> bool), forallb P vertices = true ->
  forall x, valid x -> P x = true.
Proof.
  intros P H x Hx. rewrite forallb_forall in H. apply H, vertex_in, Hx.
Qed.
Definition mem (x : nat) (xs : list nat) := existsb (Nat.eqb x) xs.
Lemma mem_true : forall x xs, mem x xs = true <-> In x xs.
Proof.
  intros x xs. unfold mem. rewrite existsb_exists. split.
  - intros [a [Ha He]]. apply Nat.eqb_eq in He. now subst a.
  - intros H. exists x. split; [exact H | apply Nat.eqb_refl].
Qed.
Lemma absent : forall x l, negb (mem x l) = true -> ~ In x l.
Proof.
  intros x l H I. apply mem_true in I.
  rewrite I in H. discriminate.
Qed.
Definition distinctb (l : list nat) :=
  Nat.eqb (length (nodup Nat.eq_dec l)) (length l).
Lemma distinct_sound : forall l, distinctb l = true -> NoDup l.
Proof.
  intros l H. apply Nat.eqb_eq in H.
  eapply NoDup_incl_NoDup with (l := nodup Nat.eq_dec l).
  - apply NoDup_nodup.
  - now rewrite H.
  - intros x I. now apply nodup_In in I.
Qed.

(* A graph has exactly the vertices in [vertices]. An edge is usable
   only at a valid starting vertex. The cubic check ensures closure. *)
Definition edge (g : Graph) x y := valid x /\ In y (g x).
Definition Cubic (g : Graph) :=
  forall x, valid x ->
    length (g x) = 3 /\ NoDup (g x) /\ ~ In x (g x) /\
    forall y, In y (g x) -> valid y /\ In x (g y).
Definition cubicb (g : Graph) :=
  forallb (fun x =>
    Nat.eqb (length (g x)) 3 && distinctb (g x) && negb (mem x (g x)) &&
    forallb (fun y => (y <? size) && mem x (g y)) (g x)) vertices.

Theorem cubic_sound : forall g, cubicb g = true -> Cubic g.
Proof.
  intros g H x Hx. unfold cubicb in H.
  pose proof (every _ H x Hx) as Ht.
  repeat rewrite andb_true_iff in Ht.
  destruct Ht as [[[L D] A] R]. split; [now apply Nat.eqb_eq |].
  split; [now apply distinct_sound |]. split; [now apply absent |].
  intros y Hy. rewrite forallb_forall in R.
  specialize (R y Hy). apply andb_true_iff in R as [V M].
  split; [now apply Nat.ltb_lt | now apply mem_true].
Qed.
Lemma symmetric_edge : forall g, Cubic g -> forall x y, edge g x y -> edge g y x.
Proof.
  intros g C x y [V E]. exact (proj2 (proj2 (proj2 (C x V))) y E).
Qed.
Lemma no_loop : forall g, Cubic g -> forall x y, edge g x y -> x <> y.
Proof.
  intros g C x y [V E] ->. exact (proj1 (proj2 (proj2 (C y V))) E).
Qed.

(* Walks are counted in edges. A distance is both attainable and a
   lower bound on the length of EVERY walk to the specified endpoint. *)
Inductive Walk (g : Graph) : nat -> nat -> nat -> Prop :=
| wzero : forall x, Walk g x x 0
| wstep : forall x y z n, edge g x y -> Walk g y z n -> Walk g x z (S n).
Definition Shortest (g : Graph) x s m :=
  Walk g x s m /\ (forall n, Walk g x s n -> m <= n).
Definition Exact (g : Graph) (d : Labels) :=
  forall s, valid s -> forall x, valid x -> Shortest g x s (d s x).

Definition cellb (g : Graph) s (d : nat -> nat) x :=
  match d x with
  | 0 => Nat.eqb x s
  | S n => forallb (fun y => n <=? d y) (g x) &&
           existsb (fun y => Nat.eqb n (d y)) (g x)
  end.
Definition rowb (g : Graph) s d :=
  Nat.eqb (d s) 0 && forallb (cellb g s d) vertices.
Definition matrixb (g : Graph) (d : Labels) :=
  forallb (fun s => rowb g s (d s)) vertices.

Lemma row_lower : forall g s d, rowb g s d = true ->
  forall x n, Walk g x s n -> d x <= n.
Proof.
  intros g s d H x n W.
  induction W as [a | a b c k E W IH].
  - apply andb_true_iff in H as [Z _]. apply Nat.eqb_eq in Z. lia.
  - specialize (IH H). apply andb_true_iff in H as [_ A].
    destruct E as [V E]. pose proof (every _ A a V) as B.
    unfold cellb in B. destruct (d a) as [|j]; [lia |].
    apply andb_true_iff in B as [B _]. rewrite forallb_forall in B.
    specialize (B b E). apply Nat.leb_le in B. lia.
Qed.

Lemma row_upper : forall g s d, Cubic g -> rowb g s d = true ->
  forall x, valid x -> Walk g x s (d x).
Proof.
  intros g s d C H. apply andb_true_iff in H as [_ A].
  assert (go : forall n x, valid x -> d x = n -> Walk g x s n).
  { induction n as [|n IH]; intros x V E;
      pose proof (every _ A x V) as B; unfold cellb in B; rewrite E in B.
    - apply Nat.eqb_eq in B. subst x. constructor.
    - apply andb_true_iff in B as [_ B]. apply existsb_exists in B.
      destruct B as [y [M Y]]. apply Nat.eqb_eq in Y.
      assert (e : edge g x y) by now split.
      eapply wstep; [exact e |]. apply IH.
      + exact (proj1 (symmetric_edge g C x y e)).
      + symmetry. exact Y.
  }
  intros x V. apply go; [assumption | reflexivity].
Qed.

Lemma row_sound : forall g s d, Cubic g -> rowb g s d = true ->
  forall x, valid x -> Shortest g x s (d x).
Proof.
  intros g s d C H x V. split.
  - now apply row_upper.
  - exact (row_lower g s d H x).
Qed.
Theorem matrix_sound : forall g d, cubicb g = true -> matrixb g d = true -> Exact g d.
Proof.
  intros g d C H s V. apply row_sound; [now apply cubic_sound |].
  exact (every _ H s V).
Qed.

(* Transmission sums use unbounded natural numbers. N.of_nat below is
   the exact binary representation, used to speed up equality tests. *)
Definition sumrow (d : nat -> nat) := fold_right Nat.add 0 (map d vertices).
Definition totals (d : Labels) s := sumrow (d s).
Definition IsTotal (g : Graph) s t :=
  exists d : nat -> nat,
    (forall x, valid x -> Shortest g x s (d x)) /\ t = sumrow d.
Definition Transmissions (g : Graph) (t : nat -> nat) :=
  forall s, valid s -> IsTotal g s (t s).
Definition Irregular (g : Graph) :=
  exists t, Transmissions g t /\
    (forall x y, valid x -> valid y -> t x = t y -> x = y).
Definition complexity (t : nat -> nat) :=
  length (nodup N.eq_dec (map (fun i => N.of_nat (t i)) vertices)).

Lemma total_unique_at : forall g s a b, IsTotal g s a -> IsTotal g s b -> a = b.
Proof.
  intros g s a b [d [H ->]] [p [K ->]]. unfold sumrow.
  f_equal. apply map_ext_in. intros x V. apply vertex_in in V.
  destruct (H x V) as [W L]. destruct (K x V) as [U M].
  apply Nat.le_antisymm; [apply L, U | apply M, W].
Qed.
Lemma unique_total : forall g t p, Transmissions g t -> Transmissions g p ->
  forall x, valid x -> t x = p x.
Proof.
  intros g t p H K x V. exact (total_unique_at g x _ _ (H x V) (K x V)).
Qed.
Lemma exact_totals : forall g d, Exact g d -> Transmissions g (totals d).
Proof.
  intros g d H s V. exists (d s). split; [apply H, V | reflexivity].
Qed.
Theorem count_sound : forall g d n, Exact g d -> complexity (totals d) = n ->
  forall t, Transmissions g t -> complexity t = n.
Proof.
  intros g d n H C t T. rewrite <- C. unfold complexity.
  f_equal. f_equal. apply map_ext_in. intros x V. f_equal.
  apply vertex_in in V. apply (unique_total g t (totals d) T (exact_totals g d H) x V).
Qed.

Lemma injective_nodup : forall (f : nat -> N) xs,
  NoDup (map f xs) -> forall x y, In x xs -> In y xs -> f x = f y -> x = y.
Proof.
  intros f xs. induction xs as [|z zs IH]; intros H x y X Y E; [contradiction |].
  simpl in H. apply NoDup_cons_iff in H as [A B].
  destruct X as [<- | X]; destruct Y as [<- | Y]; try reflexivity.
  - exfalso. apply A. rewrite E. now apply in_map.
  - exfalso. apply A. rewrite <- E. now apply in_map.
  - exact (IH B x y X Y E).
Qed.
Lemma vertex_count : length vertices = size.
Proof. apply length_seq. Qed.
Local Opaque vertices.
Theorem full_score : forall g t, Transmissions g t -> complexity t = size -> Irregular g.
Proof.
  intros g t T C. exists t. split; [apply T |].
  unfold complexity in C. set (f := fun x => N.of_nat (t x)) in C.
  assert (M : NoDup (map f vertices)).
  { eapply NoDup_incl_NoDup with (l := nodup N.eq_dec (map f vertices)).
    - apply NoDup_nodup.
    - rewrite C, length_map, vertex_count. apply Nat.le_refl.
    - intros x I. now apply nodup_In in I.
  }
  intros x y V W E. eapply (injective_nodup _ _ M).
  - now apply vertex_in.
  - now apply vertex_in.
  - unfold f. now rewrite E.
Qed.

(* Connectivity after removing up to two vertices. For each vertex x
   and distinct neighbors u,v, two internally disjoint u-v routes
   avoiding x suffice. At least one survives any ONE other deletion. *)
Inductive Route (g : Graph) (bad : list nat) : nat -> nat -> Prop :=
| rend : forall a, ~ In a bad -> Route g bad a a
| rstep : forall a b c, ~ In a bad -> edge g a b ->
    Route g bad b c -> Route g bad a c.
Definition Connected (g : Graph) (bad : list nat) :=
  forall a b, valid a -> valid b -> ~ In a bad -> ~ In b bad -> Route g bad a b.
Definition ThreeConnected (g : Graph) :=
  forall bad, length bad <= 2 -> Connected g bad.
Definition Bypass (g : Graph) :=
  forall x u v, edge g x u -> edge g x v ->
  forall bad, length bad <= 1 -> ~ In u bad -> ~ In v bad ->
    Route g (x :: bad) u v.

Lemma route_start : forall g bad u v, Route g bad u v -> ~ In u bad.
Proof. intros g bad u v H. inversion H; assumption. Qed.
Lemma route_append : forall g bad u v w,
  Route g bad u v -> Route g bad v w -> Route g bad u w.
Proof.
  intros g bad u v w H. induction H; intros K; [assumption |].
  eapply rstep; [eassumption | eassumption | now apply IHRoute].
Qed.
Lemma remove_one : forall g, Cubic g -> Bypass g ->
  forall bad, length bad <= 1 -> Connected g bad ->
  forall x, Connected g (x :: bad).
Proof.
  intros g C B bad L K x a b Va Vb Na Nb.
  assert (P : Route g bad a b).
  { apply K; try assumption; intro I; [apply Na | apply Nb]; now right. }
  assert (Surgery : forall u v, Route g bad u v -> x <> v ->
      (x <> u -> Route g (x :: bad) u v) /\
      (x = u -> forall w, edge g x w -> ~ In w bad -> Route g (x :: bad) w v)).
  { intros u v H. induction H as [z A | z y t A E R IH]; intros T.
    - split.
      + intros Z. constructor. simpl. tauto.
      + intros Z. contradiction.
    - destruct (IH T) as [F J]. split.
      + intros Z. destruct (Nat.eq_dec x y) as [D|D].
        * subst y. apply J; [reflexivity | now apply symmetric_edge | exact A].
        * eapply rstep; [simpl; tauto | exact E | now apply F].
      + intros Z w X W. subst z.
        pose proof (route_start g bad y t R) as M.
        eapply route_append.
        * exact (B x w y X E bad L W M).
        * apply F. exact (no_loop g C x y E).
  }
  apply (proj1 (Surgery a b P ltac:(intro E; apply Nb; now left))).
  intro E. apply Na. now left.
Qed.
Theorem deletion_sound : forall g d, Exact g d -> Cubic g -> Bypass g -> ThreeConnected g.
Proof.
  intros g d D C B.
  assert (K : Connected g []).
  { intros a b Va Vb _ _. destruct (D b Vb a Va) as [P _].
    clear Va Vb. induction P.
    - constructor. simpl. tauto.
    - eapply rstep; [simpl; tauto | eassumption | exact IHP].
  }
  intros bad L. destruct bad as [|x [|y rest]]; [exact K | |].
  - apply (remove_one g C B []); [simpl; lia | exact K].
  - assert (E : rest = []) by (destruct rest; [reflexivity | simpl in L; lia]).
    subst rest. apply (remove_one g C B [y]); [simpl; lia |].
    apply (remove_one g C B []); [simpl; lia | exact K].
Qed.

(* A ring is merely a convenient way to propose two routes. We verify
   the internal vertices, edges and disjointness from scratch. *)
Fixpoint after (u : nat) (r : list nat) : list nat :=
  match r with
  | [] => []
  | z::zs => if u =? z then zs else after u zs
  end.
Fixpoint before (v : nat) (r : list nat) : list nat :=
  match r with
  | [] => []
  | z::zs => if v =? z then [] else z :: before v zs
  end.
Definition arc (r : list nat) u v := before v (after u (r ++ r)).
Definition edgeb (g : Graph) x y := (x <? size) && mem y (g x).
Fixpoint chainb (g : Graph) u v (p : list nat) :=
  match p with
  | [] => edgeb g u v
  | z::zs => edgeb g u z && chainb g z v zs
  end.
Definition pairb (g : Graph) x u v p q :=
  chainb g u v p && chainb g u v q && negb (mem x p) && negb (mem x q) &&
  forallb (fun z => negb (mem z q)) p.
Definition bypassb (g rings : Graph) :=
  forallb (fun x =>
    let r := rings x in
    forallb (fun u => forallb (fun v =>
      Nat.eqb u v || pairb g x u v (arc r u v) (arc (rev r) u v))
      (g x)) (g x)) vertices.

Lemma edge_sound : forall g x y, edgeb g x y = true -> edge g x y.
Proof.
  intros g x y H. apply andb_true_iff in H as [V E].
  split; [now apply Nat.ltb_lt | now apply mem_true].
Qed.
Lemma chain_sound : forall g v p u bad, chainb g u v p = true ->
  ~ In u bad -> ~ In v bad -> (forall z, In z p -> ~ In z bad) -> Route g bad u v.
Proof.
  intros g v p. induction p as [|z zs IH]; intros u bad H U V A.
  - eapply rstep; [exact U | exact (edge_sound g u v H) | now constructor].
  - simpl in H. apply andb_true_iff in H as [E H].
    eapply rstep; [exact U | exact (edge_sound g u z E) |].
    apply IH; [exact H | apply A; now left | exact V |].
    intros w W. apply A. now right.
Qed.
Lemma one_survives : forall (p q bad : list nat),
  (forall z, In z p -> ~ In z q) -> length bad <= 1 ->
  (forall z, In z p -> ~ In z bad) \/ (forall z, In z q -> ~ In z bad).
Proof.
  intros p q bad D L. destruct bad as [|z [|w ws]].
  - left. simpl. tauto.
  - destruct (in_dec Nat.eq_dec z p) as [P | P].
    + right. intros u H [E|F]; [subst u; exact (D z P H) | contradiction].
    + left. intros u H [E|F]; [subst u; contradiction | contradiction].
  - simpl in L. lia.
Qed.
Lemma pair_sound : forall g x u v p q, pairb g x u v p q = true ->
  forall bad, length bad <= 1 -> ~ In u (x :: bad) -> ~ In v (x :: bad) ->
    Route g (x :: bad) u v.
Proof.
  intros g x u v p q H bad L U V. unfold pairb in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[[P Q] A] B] D].
  apply absent in A. apply absent in B. rewrite forallb_forall in D.
  assert (T : forall z, In z p -> ~ In z q).
  { intros z Z. exact (absent _ _ (D z Z)). }
  destruct (one_survives p q bad T L) as [S | S].
  - eapply chain_sound; [exact P | exact U | exact V |].
    intros z Z [E|F]; [subst z; contradiction | exact (S z Z F)].
  - eapply chain_sound; [exact Q | exact U | exact V |].
    intros z Z [E|F]; [subst z; contradiction | exact (S z Z F)].
Qed.
Theorem bypass_sound : forall g r, Cubic g -> bypassb g r = true -> Bypass g.
Proof.
  intros g r C H x u v U V bad L A B.
  pose proof (no_loop g C _ _ U) as X. pose proof (no_loop g C _ _ V) as Y.
  assert (Na : ~ In u (x :: bad)) by (simpl; tauto).
  assert (Nb : ~ In v (x :: bad)) by (simpl; tauto).
  unfold bypassb in H. pose proof (every _ H x (proj1 U)) as J.
  cbn beta zeta in J. rewrite forallb_forall in J. specialize (J u (proj2 U)).
  rewrite forallb_forall in J. specialize (J v (proj2 V)).
  apply orb_true_iff in J as [E | P].
  - apply Nat.eqb_eq in E. subst u. now constructor.
  - exact (pair_sound g x u v _ _ P bad L Na Nb).
Qed.

(* Combinatorial oriented-face certificate. Verify simple faces, exact
   counts and that each directed edge occurs once. Relating these finite
   data to a topological sphere is discussed separately in the notes. *)
Definition darts (f : list nat) : list (nat * nat) :=
  combine f (tl f ++ firstn 1 f).
Definition faceb (g : Graph) (fs : list (list nat)) :=
  let ds := flat_map darts fs in
  Nat.eqb (length fs) 152 &&
  Nat.eqb (length (filter (fun f => length f =? 5) fs)) 12 &&
  Nat.eqb (length (filter (fun f => length f =? 6) fs)) 140 &&
  forallb (fun f => distinctb f && ((length f =? 5) || (length f =? 6))) fs &&
  Nat.eqb (length ds) 900 &&
  forallb (fun p => edgeb g (fst p) (snd p)) ds &&
  forallb (fun x =>
    let ys := map (@snd nat nat) (filter (fun p => fst p =? x) ds) in
    (length ys =? 3) && distinctb ys && forallb (fun y => mem y ys) (g x))
  vertices.
Theorem cage_sound : forall g d r fs,
  cubicb g = true -> matrixb g d = true -> bypassb g r = true -> faceb g fs = true ->
  Cubic g /\ ThreeConnected g /\ faceb g fs = true.
Proof.
  intros g d r fs C M B F. pose proof (cubic_sound g C) as G.
  split; [exact G |]. split; [| exact F].
  exact (deletion_sound g d (matrix_sound g d C M) G (bypass_sound g r G B)).
Qed.

Print Assumptions matrix_sound.
Print Assumptions count_sound.
Print Assumptions full_score.
Print Assumptions cage_sound.
