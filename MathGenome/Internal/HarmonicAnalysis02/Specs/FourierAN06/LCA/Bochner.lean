import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData

/-! Bochner's theorem for arbitrary locally compact Hausdorff abelian groups. -/
open MeasureTheory

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

/-- A continuous positive-definite function has a unique finite positive Radon
representative on the dual, whose mass is the function's value at the identity. -/
def bochnerProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (b : G → ℂ), Continuous b →
    (isPositiveDefiniteValue b ↔
      ∃! ν : Measure (PontryaginDual G),
        ∃ _ : IsFiniteMeasure ν, ν.Regular ∧ b = inversePositiveValue ν) ∧
    (∀ (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν], ν.Regular →
      b = inversePositiveValue ν → ((ν Set.univ).toReal : ℂ) = b 1)

end Specs.FourierAN06.LCA
