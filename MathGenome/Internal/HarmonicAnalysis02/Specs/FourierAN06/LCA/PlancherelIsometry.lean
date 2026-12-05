import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.CompatibleDualHaar
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! The extension of the integral transform to a linear isometry on `L²`. -/

open MeasureTheory

namespace Specs.FourierAN06.LCA

universe u

attribute [local instance] dualBorelValue

/-- Agreement with the integral Fourier transform on every representative in `L¹ ∩ L²`. -/
def agreesWithFourierIntegral {G : Type u} [Monoid G] [TopologicalSpace G]
    [MeasurableSpace G] (μ : Measure G) (m : Measure (PontryaginDual G))
    (T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 m) : Prop :=
  ∀ (f : G → ℂ) (_ : Integrable f μ) (hf : MemLp f 2 μ),
    (T (hf.toLp f) : PontryaginDual G → ℂ) =ᵐ[m] fourierIntegralValue μ f

/-- For each compatible dual Haar measure, the agreeing complex linear isometry exists
and is unique. -/
def existsUniquePlancherelIsometryProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)), isCompatibleDualHaarValue μ m →
    ∃! T : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 m, agreesWithFourierIntegral μ m T

end Specs.FourierAN06.LCA
