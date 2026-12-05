import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PlancherelIsometry

/-! Surjectivity and the unitary extension of the integral Fourier transform. -/

open MeasureTheory

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

/-- Every agreeing isometry for a compatible dual Haar measure is onto. -/
def plancherelSurjectiveProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)), isCompatibleDualHaarValue μ m →
    ∀ T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 m,
      agreesWithFourierIntegral μ m T → Function.Surjective T

/-- The unique unitary extending the integral transform on `L¹ ∩ L²`. -/
def existsUniquePlancherelEquivProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)), isCompatibleDualHaarValue μ m →
    ∃! T : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 m, agreesWithFourierIntegral μ m T.toLinearIsometry

end Specs.FourierAN06.LCA
