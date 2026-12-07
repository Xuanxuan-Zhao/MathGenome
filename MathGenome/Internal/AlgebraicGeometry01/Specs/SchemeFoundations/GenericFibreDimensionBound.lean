import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups

open AlgebraicGeometry CategoryTheory

namespace SchemeFoundations.Specs.GenericFibreDimensionBound

universe u

/-- The fibre dimension of a finite type scheme over an integral affine base is
bounded on a nonempty open by the total dimension bound minus the base dimension. -/
def genericFibreDimensionBoundType : Prop :=
  ∀ (k : Type u) [Field k] (Y B : Scheme.{u}) [IsIntegral B] [IsAffine B]
    (π : B ⟶ Spec (.of k)) [LocallyOfFiniteType π]
    (f : Y ⟶ B) [LocallyOfFiniteType (f ≫ π)] [QuasiCompact (f ≫ π)]
    (m b : ℕ),
    topologicalKrullDim B = (b : WithBot ℕ∞) →
    topologicalKrullDim Y ≤ (m : WithBot ℕ∞) →
    ∃ U : B.Opens, Nonempty U ∧
      ∀ y : B, y ∈ U →
        topologicalKrullDim (f.fiber y) ≤ SchemeFoundations.ChowCycleSpecs.dimBound ((m : ℤ) - b)

end SchemeFoundations.Specs.GenericFibreDimensionBound
