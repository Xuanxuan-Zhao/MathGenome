import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND01.Transport

open UniversalAlgebra

universe s u v w

namespace JointFoundations.FND01.Transport

variable {S R : Signature.{s}} {X : Type u} {Y : Type v} {Z : Type w}

/-- Conjugate every operation, including constants, along the given comparison. -/
def operations (e : X ≃ Y) (A : Algebra S X) : Algebra S Y where
  op f y := e (A.op f (e.symm ∘ y))

/-- Pull each predicate back along the inverse bijection on tuples. -/
def relations (e : X ≃ Y) (P : Relations R X) : Relations R Y :=
  fun r y => P r (e.symm ∘ y)

private theorem cancelTuple {I : Type} (e : X ≃ Y) (x : I → X) :
    e.symm ∘ (e ∘ x) = x :=
  funext fun i => e.symm_apply_apply (x i)

/-- Preservation characterizes the transported algebra. -/
theorem operationsIff (e : X ≃ Y) (A : Algebra S X) (B : Algebra S Y) :
    B = operations e A ↔ ∀ f x, e (A.op f x) = B.op f (e ∘ x) := by
  constructor
  · rintro rfl f x
    change e (A.op f x) = e (A.op f (e.symm ∘ (e ∘ x)))
    rw [cancelTuple]
  · intro h
    have hop : B.op = (operations e A).op := by
      funext f y
      have hy : e ∘ (e.symm ∘ y) = y := cancelTuple e.symm y
      exact (congrArg (B.op f) hy.symm).trans (h f (e.symm ∘ y)).symm
    exact congrArg (Algebra.mk (S := S) (A := Y)) hop

/-- Preservation and reflection characterize the transported predicates. -/
theorem relationsIff (e : X ≃ Y) (P : Relations R X) (Q : Relations R Y) :
    Q = relations (R := R) e P ↔ ∀ r x, P r x ↔ Q r (e ∘ x) := by
  constructor
  · rintro rfl r x
    change P r x ↔ P r (e.symm ∘ (e ∘ x))
    rw [cancelTuple]
  · intro h
    funext r y
    have hy : e ∘ (e.symm ∘ y) = y := cancelTuple e.symm y
    exact (congrArg (Q r) hy.symm).trans (propext (h r (e.symm ∘ y)).symm)

theorem operationsRefl (A : Algebra S X) : operations (Equiv.refl X) A = A := rfl

theorem relationsRefl (P : Relations R X) : relations (R := R) (Equiv.refl X) P = P := rfl

theorem operationsTrans (e : X ≃ Y) (d : Y ≃ Z) (A : Algebra S X) :
    operations (e.trans d) A = operations d (operations e A) := rfl

theorem relationsTrans (e : X ≃ Y) (d : Y ≃ Z) (P : Relations R X) :
    relations (R := R) (e.trans d) P =
      relations (R := R) d (relations (R := R) e P) := rfl

end JointFoundations.FND01.Transport
