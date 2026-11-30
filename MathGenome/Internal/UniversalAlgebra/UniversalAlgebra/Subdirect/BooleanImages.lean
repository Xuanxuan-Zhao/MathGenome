import Mathlib.Data.Fin.VecNotation
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.BooleanImages
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Identities.Preservation
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Subdirect.BooleanSignature

universe u v

namespace UniversalAlgebra

private abbrev BooleanTerm := Term booleanSignature (Fin 3)

private def meet (p q : BooleanTerm) : BooleanTerm := .app .inf ![p, q]
private def join (p q : BooleanTerm) : BooleanTerm := .app .sup ![p, q]
private def complement (p : BooleanTerm) : BooleanTerm := .app .compl ![p]
private def bottom : BooleanTerm := .app .bot Fin.elim0
private def top : BooleanTerm := .app .top Fin.elim0

section Evaluation

variable {B : Type v} (N : Algebra booleanSignature B) (w : Fin 3 → B)

private theorem eval_meet (p q : BooleanTerm) :
    (meet p q).eval N w = N.op .inf ![p.eval N w, q.eval N w] :=
  congrArg (N.op .inf) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private theorem eval_join (p q : BooleanTerm) :
    (join p q).eval N w = N.op .sup ![p.eval N w, q.eval N w] :=
  congrArg (N.op .sup) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))

private theorem eval_complement (p : BooleanTerm) :
    (complement p).eval N w = N.op .compl ![p.eval N w] :=
  congrArg (N.op .compl) (funext (Fin.forall_fin_one.mpr rfl))

private theorem eval_bottom :
    bottom.eval N w = N.op .bot Fin.elim0 :=
  congrArg (N.op .bot) (funext fun i => Fin.elim0 i)

private theorem eval_top :
    top.eval N w = N.op .top Fin.elim0 :=
  congrArg (N.op .top) (funext fun i => Fin.elim0 i)

end Evaluation

variable {A : Type u} {B : Type v} [BooleanAlgebra A] {N : Algebra booleanSignature B}

private theorem transfer (h : Hom (booleanOperations A) N)
    (hh : Function.Surjective h.toFun) (p q : BooleanTerm)
    (law : (booleanOperations A).SatisfiesIdentity p q) (a b c : B) :
    p.eval N ![a, b, c] = q.eval N ![a, b, c] :=
  Algebra.satisfiesIdentity_of_surjective h hh law ![a, b, c]

/-- A surjective Boolean-signature homomorphism induces a Boolean algebra structure on
its codomain, with exactly the given interpretations of the five operation symbols. -/
theorem Hom.exists_booleanAlgebra_of_surjective (h : Hom (booleanOperations A) N)
    (hh : Function.Surjective h.toFun) :
    ∃ b : BooleanAlgebra B, @booleanOperations B b = N := by
  let x : BooleanTerm := .var 0
  let y : BooleanTerm := .var 1
  let z : BooleanTerm := .var 2
  -- Transport the lattice, bound, and complement equations along the given homomorphism.
  have joinComm := transfer h hh (join x y) (join y x)
    (fun w => sup_comm (w 0) (w 1))
  have joinAssoc := transfer h hh (join (join x y) z) (join x (join y z))
    (fun w => sup_assoc (w 0) (w 1) (w 2))
  have meetComm := transfer h hh (meet x y) (meet y x)
    (fun w => inf_comm (w 0) (w 1))
  have meetAssoc := transfer h hh (meet (meet x y) z) (meet x (meet y z))
    (fun w => inf_assoc (w 0) (w 1) (w 2))
  have joinMeetSelf := transfer h hh (join x (meet x y)) x
    (fun w => sup_inf_self (a := w 0) (b := w 1))
  have meetJoinSelf := transfer h hh (meet x (join x y)) x
    (fun w => inf_sup_self (a := w 0) (b := w 1))
  have joinMeetDist := transfer h hh (join x (meet y z)) (meet (join x y) (join x z))
    (fun w => sup_inf_left (w 0) (w 1) (w 2))
  have joinTop := transfer h hh (join x top) top (fun w => sup_top_eq (w 0))
  have bottomJoin := transfer h hh (join bottom x) x (fun w => bot_sup_eq (w 0))
  have meetComplement := transfer h hh (meet x (complement x)) bottom
    (fun w => inf_compl_eq_bot' (x := w 0))
  have joinComplement := transfer h hh (join x (complement x)) top
    (fun w => sup_compl_eq_top (x := w 0))
  simp only [x, y, z, eval_meet, eval_join, eval_complement, eval_bottom, eval_top, Term.eval_var,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_succ,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply] at *

  let : Max B := ⟨fun a b => N.op .sup ![a, b]⟩
  let : Min B := ⟨fun a b => N.op .inf ![a, b]⟩
  let : Top B := ⟨N.op .top Fin.elim0⟩
  let : Bot B := ⟨N.op .bot Fin.elim0⟩
  let : Compl B := ⟨fun a => N.op .compl ![a]⟩
  let : Lattice B := Lattice.mk'
    (fun a b => joinComm a b b) joinAssoc (fun a b => meetComm a b b) meetAssoc
    (fun a b => joinMeetSelf a b b) (fun a b => meetJoinSelf a b b)
  let b : BooleanAlgebra B := {
    (inferInstance : Lattice B), (inferInstance : Top B), (inferInstance : Bot B),
      (inferInstance : Compl B) with
    le_sup_inf := fun a b c => (joinMeetDist a b c).ge
    le_top := fun a => sup_eq_right.mp (joinTop a a a)
    bot_le := fun a => sup_eq_right.mp (bottomJoin a a a)
    inf_compl_le_bot := fun a => (meetComplement a a a).le
    top_le_sup_compl := fun a => (joinComplement a a a).ge
    sdiff_eq := fun _ _ => rfl
    himp_eq := fun _ _ => rfl
  }
  refine ⟨b, ?_⟩
  change Algebra.mk _ = Algebra.mk _
  apply congrArg Algebra.mk
  funext σ t
  cases σ with
  | inf =>
    change N.op .inf ![t (0 : Fin 2), t (1 : Fin 2)] = N.op .inf t
    exact congrArg (N.op .inf) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  | sup =>
    change N.op .sup ![t (0 : Fin 2), t (1 : Fin 2)] = N.op .sup t
    exact congrArg (N.op .sup) (funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩))
  | compl =>
    change N.op .compl ![t (0 : Fin 1)] = N.op .compl t
    exact congrArg (N.op .compl) (funext (Fin.forall_fin_one.mpr rfl))
  | bot =>
    change N.op .bot Fin.elim0 = N.op .bot t
    exact congrArg (N.op .bot) (funext fun i => Fin.elim0 i)
  | top =>
    change N.op .top Fin.elim0 = N.op .top t
    exact congrArg (N.op .top) (funext fun i => Fin.elim0 i)

end UniversalAlgebra
