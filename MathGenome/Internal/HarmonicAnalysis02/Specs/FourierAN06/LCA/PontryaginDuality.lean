import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData

/-! Pontryagin duality and the normalization of the measure on the double dual. -/

open MeasureTheory

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

local instance {G : Type u} [Monoid G] [TopologicalSpace G] :
    BorelSpace (PontryaginDual G) := ⟨rfl⟩

/-- Evaluation is a topological group isomorphism onto the full double dual. -/
def pontryaginDualityProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G],
    ∃ e : G ≃ₜ* PontryaginDual (PontryaginDual G),
      ∀ x : G, e x = bidualEvalValue x

/-- The compatible measure on the double dual is transported by evaluation. -/
def bidualHaarNormalizationProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)) (hm : isCompatibleDualHaarValue μ m),
      letI : m.IsHaarMeasure := hm.1
      letI : m.Regular := hm.2.1
      ∀ d : Measure (PontryaginDual (PontryaginDual G)),
        isCompatibleDualHaarValue m d → d = Measure.map (bidualEvalValue (G := G)) μ

end Specs.FourierAN06.LCA
