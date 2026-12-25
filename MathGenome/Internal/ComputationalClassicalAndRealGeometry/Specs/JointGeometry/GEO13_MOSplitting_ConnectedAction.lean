import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FreeModule

noncomputable section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace JointGeometry.MOSplitting.ConnectedAction

open EM.Specs (ShiftModel ShiftedClass shiftedClassEquiv operationUnit operationAction)
open StableBasis.Specs (HClass)
open MOCoalgebra.Specs (StableModel Grade Total incl TensorDegree inclTensor)
open EMSpaces.Specs (F₂)

abbrev OpGrade := OperationCoproduct.Specs.Grade
abbrev OpTotal := OperationCoproduct.Specs.Total

/-- The direct-sum semiring and the direct-sum additive group give the operation ring. -/
abbrev opRing (S : ShiftModel.{0}) (W : StableModel)
    [∀ d, AddCommGroup (OpGrade S W.D d)] [DirectSum.GSemiring (OpGrade S W.D)] :
    Ring (OpTotal S W.D) :=
  { (inferInstance : Semiring (OpTotal S W.D)),
    (inferInstance : AddCommGroup (OpTotal S W.D)) with }

/-- The stable action formula with the degrees expressed as natural numbers. -/
def stableAction (W : StableModel) (S : ShiftModel.{0}) (p q : ℕ)
    (a : OpGrade S W.D p) (x : Grade W q) : Grade W (p + q) :=
  (shiftedClassEquiv S W.D W.E (p + q : ℕ)).symm
    (cast (congrArg (ShiftedClass S W.D W.E) (Nat.cast_add p q).symm)
      (operationAction S W.D a (shiftedClassEquiv S W.D W.E q x)))

/-- Addition inherited from stable maps, independently of the chosen operation addition. -/
abbrev stableAddGroup (W : StableModel) (S : ShiftModel.{0}) (p : ℕ) :
    AddCommGroup (OpGrade S W.D p) :=
  letI := W.preadditive
  inferInstanceAs (AddCommGroup (_ ⟶ _))

/-- Over the two-element field, an additive map is automatically linear. -/
def linearOfAddHom {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Module F₂ X] [Module F₂ Y] (f : X →+ Y) : X →ₗ[F₂] Y where
  __ := f
  map_smul' t x := by
    have ht : t = 0 ∨ t = 1 := by
      fin_cases t
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases ht with rfl | rfl <;> simp

namespace Expected

/-- The exact action and coalgebra on stable Thom cohomology satisfy the
connected graded module-coalgebra hypotheses for freeness. -/
def connectedActionOfOrbit : Prop :=
  ∀ (W : StableModel) (S : ShiftModel.{0})
    [∀ d, AddCommGroup (OpGrade S W.D d)]
    [∀ d, Module F₂ (OpGrade S W.D d)]
    [DirectSum.GSemiring (OpGrade S W.D)],
    let B := OpTotal S W.D
    letI : Ring B := opRing S W
    ∀ [b : Bialgebra F₂ B] [C : Coalgebra F₂ (Total W)]
      (act : B →ₐ[F₂] Module.End F₂ (Total W))
      (Δ : ∀ q, Grade W q →ₗ[F₂] TensorDegree W q),
      letI : Module F₂ B := Algebra.toModule
      let ι := DirectSum.of (OpGrade S W.D)
      ∀ (_scalar : ∀ q (t : F₂) a, ι q (t • a) = t • ι q a),
      letI : SMul F₂ B := Algebra.toSMul
      letI : Module B (Total W) := Module.compHom _ act.toRingHom
      letI : IsScalarTower F₂ B (Total W) := IsScalarTower.of_algebraMap_smul (A := B)
        (fun t x => show act (algebraMap F₂ B t) x = t • x by rw [AlgHom.commutes]; rfl)
      let j : ∀ q, OpGrade S W.D q →ₗ[F₂] B := fun q =>
        linearOfAddHom (ι q)
      let Agrade := fun q => (j q).range
      let Mgrade := fun q => (incl W q).range
      let u := incl W 0 W.u
      ι 0 (operationUnit S W.D) = 1 →
      (∀ p q (a : OpGrade S W.D p) (d : OpGrade S W.D q),
        ι (p + q) (cast (congrArg (HClass S W.D) (Nat.cast_add p q).symm)
          (operationAction S W.D a d)) = ι p a * ι q d) →
      (∀ p q (a : OpGrade S W.D p) (x : Grade W q),
        act (ι p a) (incl W q x) = incl W (p + q) (stableAction W S p q a x)) →
      (∀ a x, C.comul (act a x) =
        Module.endTensorEndAlgHom (R := F₂) (S := F₂) (A := F₂)
          (Algebra.TensorProduct.map act act (Bialgebra.comulAlgHom F₂ B a)) (C.comul x)) →
      (∀ q x, C.comul (incl W q x) = inclTensor W q (Δ q x)) →
      (∀ q x, C.counit (incl W (q + 1) x) = 0) →
      (∀ x : Grade W 0, ∃ t : F₂, x = t • W.u) →
      C.counit u = 1 →
      C.comul u = u ⊗ₜ[F₂] u →
      (∀ a ∈ Agrade 0, ∃ t : F₂, a = algebraMap F₂ B t) →
      (∀ p, Function.Injective (fun a => stableAction W S p 0 a W.u)) →
      Nonempty (GradedRing Agrade) ∧ Nonempty (DirectSum.Decomposition Mgrade) ∧
      GradedModule.ConnectedAction Agrade Mgrade u ∧
      Function.Injective (fun a : B => act a u) ∧
      ∀ p, ∃ e : @AddEquiv (OpGrade S W.D p) (Agrade p)
          (stableAddGroup W S p).toAdd (inferInstance : Add (Agrade p)),
        ∀ a, (e a).val = ι p a

end Expected
end JointGeometry.MOSplitting.ConnectedAction
