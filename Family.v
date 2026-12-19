(* Search a finite family made from two explicit cap lists per size.
   Research direction: Steve Altes and Remy Altes.
   Mathematics, code and verification: Perplexity Computer. *)
From Coq Require Import String Ascii Bool Arith Lia List.
Require Import Certificate.
Import ListNotations.
Open Scope nat_scope.

(* A cap is encoded as 9 port vertices, then triples of neighbors.
   Internal references are final vertex IDs. 300+j refers to port j
   of the opposite cap. Each number uses two big-endian base-32 digits
   at ASCII offset 48. Decoding is untrusted: the resulting adjacency
   is checked for every graph. *)
Fixpoint codes (s : string) : list nat :=
  match s with
  | String a (String b rest) =>
      ((nat_of_ascii a - 48) * 32 + (nat_of_ascii b - 48)) :: codes rest
  | _ => []
  end.
Fixpoint triples (l : list nat) : list (list nat) :=
  match l with
  | a::b::c::rest => [a;b;c] :: triples rest
  | _ => []
  end.
Definition Cap := (list nat * list (list nat))%type.
Definition cap (s : string) : Cap :=
  let xs := codes s in (firstn 9 xs, triples (skipn 9 xs)).
Definition side (a b : Cap) :=
  map (map (fun v => if v <? size then v else nth (v-size) (fst b) 0)) (snd a).
Definition glue (a b : Cap) : Graph := lookupRows (side a b ++ side b a).
Definition Group := (list Cap * list Cap)%type.
Definition products (gs : list Group) : list Graph :=
  flat_map (fun ab => flat_map (fun a => map (glue a) (snd ab)) (fst ab)) gs.

Record Witness := tie {
  u : nat; v : nat; du : string; dv : string
}.
Definition rejects (g : Graph) (w : Witness) :=
  let x := u w in let y := v w in
  let a := decode (du w) in let b := decode (dv w) in
  cubicb g && (x <? size) && (y <? size) && negb (x =? y) &&
  rowb g x a && rowb g y b && (sumrow a =? sumrow b).

Lemma walk_route : forall g x y n, Walk g x y n -> Route g [] x y.
Proof.
  intros g x y n W. induction W.
  - constructor. simpl. tauto.
  - eapply rstep; [simpl; tauto | eassumption | assumption].
Qed.
Lemma reverse_route : forall g, Cubic g -> forall x y, Route g [] x y -> Route g [] y x.
Proof.
  intros g C x y R. induction R.
  - now constructor.
  - eapply route_append; [exact IHR |].
    eapply rstep; [simpl; tauto | eapply symmetric_edge; eassumption |].
    constructor. simpl. tauto.
Qed.
Lemma one_row_connects : forall g s d, Cubic g -> rowb g s d = true -> Connected g [].
Proof.
  intros g s d C H x y X Y _ _.
  eapply route_append.
  - exact (walk_route g x s _ (row_upper g s d C H x X)).
  - apply (reverse_route g C). exact (walk_route g y s _ (row_upper g s d C H y Y)).
Qed.
Definition RuledOut g := Cubic g /\ Connected g [] /\ ~ Irregular g.
Theorem rejects_sound : forall g w, rejects g w = true -> RuledOut g.
Proof.
  intros g [x y da db] H. unfold rejects in H. cbn [u v du dv] in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[[[[C X] Y] Ne] A] B] S].
  apply cubic_sound in C. apply Nat.ltb_lt in X. apply Nat.ltb_lt in Y.
  apply negb_true_iff in Ne. apply Nat.eqb_neq in Ne. apply Nat.eqb_eq in S.
  split; [exact C |]. split.
  - exact (one_row_connects g x _ C A).
  - intros [t [T I]]. apply Ne. apply I; [exact X | exact Y |].
    assert (U : IsTotal g x (sumrow (decode da))).
    { exists (decode da). split; [exact (row_sound g x _ C A) | reflexivity]. }
    assert (V : IsTotal g y (sumrow (decode db))).
    { exists (decode db). split; [exact (row_sound g y _ C B) | reflexivity]. }
    rewrite (total_unique_at g x _ _ (T x X) U), (total_unique_at g y _ _ (T y Y) V).
    exact S.
Qed.

(* Reject any length mismatch, not just bad witnesses in the common prefix. *)
Fixpoint scan (gs : list Graph) (ws : list Witness) : bool :=
  match gs, ws with
  | [], [] => true
  | g::gs', w::ws' => rejects g w && scan gs' ws'
  | _, _ => false
  end.
Theorem scan_sound : forall gs ws, scan gs ws = true ->
  forall g, In g gs -> RuledOut g.
Proof.
  induction gs as [|a gs IH]; intros [|b ws] H g M; try contradiction; try discriminate.
  simpl in H. apply andb_true_iff in H as [P Q].
  destruct M as [<-|M]; [exact (rejects_sound a b P) | exact (IH ws Q g M)].
Qed.
Print Assumptions scan_sound.
