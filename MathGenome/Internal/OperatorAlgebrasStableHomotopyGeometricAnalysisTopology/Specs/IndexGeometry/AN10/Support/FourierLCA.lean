import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Haar
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PontryaginDuality
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.PlancherelAndInversion
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

noncomputable section
namespace IndexGeometry.AN10.FourierLCA.Spec
open MeasureTheory Haar.Spec Specs.FourierAN06.LCA
open scoped ZeroAtInfty ComplexConjugate
universe u
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
local instance {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

def coordinates : Prop :=
  pontryaginDualityProp.{u} ∧ bidualHaarNormalizationProp.{u} ∧
  plancherelAndInversionProp.{u} ∧
  ∀ {G : Type u} [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ),
    ∃ (_ : μ.IsHaarMeasure) (_ : μ.Regular)
      (m : Measure (PontryaginDual G)) (_ : isCompatibleDualHaarValue μ m)
      (T : ScalarLp μ 2 ≃ₗᵢ[ℂ] ScalarLp m 2)
      (F : ScalarLp μ 1 →L[ℂ] C₀(PontryaginDual G, ℂ))
      (R : ScalarLp μ 1 →L[ℂ] ScalarLp μ 2 →L[ℂ] ScalarLp μ 2),
      agreesWithFourierIntegral μ m T.toLinearIsometry ∧ DenseRange F ∧ ‖F‖ ≤ 1 ∧
      (∀ f χ, F f χ = ∫ t, f t * conj (χ t : ℂ) ∂μ) ∧
      (∀ f x, R f x = ∫ t, f t • leftRegular μ hμ t x ∂μ) ∧
      ∀ f, (∀ x, ⇑(T (R f x)) =ᵐ[m] fun χ => F f χ * T x χ) ∧
        ‖R f‖ = ‖F f‖ ∧
        ∃ M : ScalarLp m 2 →L[ℂ] ScalarLp m 2,
          (∀ y, ⇑(M y) =ᵐ[m] fun χ => F f χ * y χ) ∧
          (∀ x, T (R f x) = M (T x)) ∧ ‖M‖ = ‖F f‖

end IndexGeometry.AN10.FourierLCA.Spec
