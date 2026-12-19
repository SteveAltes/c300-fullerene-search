(* Deliberately false certificates. All are rejected by the same tests.
   Direction: Steve Altes and Remy Altes. Tests: Perplexity Computer. *)
From Coq Require Import List Arith.
Require Import Certificate Family Reference.
Import ListNotations.

Example rejects_all_zero : rowb G 142 (fun _ => 0) = false.
Proof. vm_compute. reflexivity. Qed.
Example rejects_wrong_source : rowb G 142 (D 155) = false.
Proof. vm_compute. reflexivity. Qed.
Example rejects_overestimate :
  rowb G 142 (fun v => if v =? 142 then 0 else S (D 142 v)) = false.
Proof. vm_compute. reflexivity. Qed.
Example rejects_self_loop :
  cubicb (fun v => if v =? 0 then [0;1;2] else G v) = false.
Proof. vm_compute. reflexivity. Qed.
Example rejects_lost_face : faceb G (tl Faces) = false.
Proof. vm_compute. reflexivity. Qed.
Example rejects_empty_bypasses : bypassb G (fun _ => []) = false.
Proof. vm_compute. reflexivity. Qed.
Example rejects_missing_witness : scan [G] [] = false.
Proof. vm_compute. reflexivity. Qed.
