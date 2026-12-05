import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! Approximate identities on an arbitrary locally compact Hausdorff abelian group. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Pointwise Topology

namespace Specs.FourierAN06.LCA.ApproximateUnits

universe u

/-- Ordered by inclusion, with `atBot` giving the net over shrinking neighborhoods. -/
abbrev IdentityNeighborhoods (G : Type u) [One G] [TopologicalSpace G] :=
  {V : Set G // V ∈ 𝓝 (1 : G)}

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

abbrev TranslateLpType :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant]
    {p : ℝ≥0∞}, G → Lp ℂ p μ → Lp ℂ p μ

/-- Translation by a group element on the native a.e. classes. -/
def translateLpValue : TranslateLpType.{u} := by
  intro G _ _ _ _ _ _ _ μ _ p y f
  exact Lp.compMeasurePreserving (fun x => y⁻¹ * x) (measurePreserving_mul_left μ y⁻¹) f

abbrev KernelAverageType :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant]
    {p : ℝ≥0∞} [Fact (1 ≤ p)], (G → ℂ) → Lp ℂ p μ → Lp ℂ p μ

/-- Convolution with a scalar kernel as the average of the translation orbit. -/
def kernelAverageValue : KernelAverageType.{u} := by
  intro G _ _ _ _ _ _ _ μ _ p _ v f
  exact ∫ y, v y • translateLpValue μ y f ∂μ

/-- Integration of the translation orbit agrees with the scalar convolution formula. -/
def kernelAverageProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ →
    ∀ (v : CompactlySupportedContinuousMap G ℂ) (f : Lp ℂ p μ),
      Integrable (fun y => v y • translateLpValue μ y f) μ ∧
      (∀ᵐ x ∂μ, Integrable (fun y => v y * f (y⁻¹ * x)) μ) ∧
      kernelAverageValue μ v f =ᵐ[μ] convolutionIntegralValue μ v f

def NormalizedKernel (μ : Measure G) (v : G → ℂ) : Prop :=
  (∀ x, (v x).im = 0 ∧ 0 ≤ (v x).re) ∧ (∫ x, v x ∂μ) = 1

def approximateUnitsProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    ∃ u k : IdentityNeighborhoods G → CompactlySupportedContinuousMap G ℂ,
      (∀ V, NormalizedKernel μ (u V) ∧ tsupport (u V) ⊆ V.1 ∧
        NormalizedKernel μ (k V) ∧ tsupport (k V) ⊆ V.1 * V.1⁻¹ ∧
        (k V : G → ℂ) = convolutionIntegralValue μ (u V) (involutionValue (u V))) ∧
      (∀ {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ → ∀ f : Lp ℂ p μ,
        Tendsto (fun V => kernelAverageValue μ (u V) f) atBot (𝓝 f) ∧
        Tendsto (fun V => kernelAverageValue μ (k V) f) atBot (𝓝 f) ∧
        Tendsto (fun V => kernelAverageValue μ (involutionValue (u V)) f) atBot (𝓝 f)) ∧
      (∀ (V : IdentityNeighborhoods G) (χ : PontryaginDual G),
        ‖fourierIntegralValue μ (u V) χ‖ ≤ 1 ∧ ‖fourierIntegralValue μ (k V) χ‖ ≤ 1) ∧
      (∀ K : Set (PontryaginDual G), IsCompact K →
        TendstoUniformlyOn (fun V => fourierIntegralValue μ (u V)) 1 atBot K ∧
        TendstoUniformlyOn (fun V => fourierIntegralValue μ (k V)) 1 atBot K)

end Specs.FourierAN06.LCA.ApproximateUnits
