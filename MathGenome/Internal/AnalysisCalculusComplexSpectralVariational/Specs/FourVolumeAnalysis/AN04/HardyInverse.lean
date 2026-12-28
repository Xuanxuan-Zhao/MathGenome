import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_04

noncomputable section
open MeasureTheory ExpandedFA.PartIV.PositiveHarmonic Filter
open scoped ENNReal Topology
namespace FourVolumeAnalysis.AN04.HardyInverseSpec
open CircleMeasureSpec

def extension (h : Circle → ℂ) (z : ℂ) : ℂ :=
  ∫ η, P z η • h η ∂circleHaar

def coeff (h : Circle → ℂ) (k : ℤ) : ℂ :=
  ∫ η : Circle, (η : ℂ) ^ (-k) * h η ∂circleHaar

def inverse : Prop :=
  ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ {h : Circle → ℂ}, MemLp h p circleHaar →
    (∀ k : ℤ, k < 0 → coeff h k = 0) →
    let f : HardySpec.Disk → ℂ := fun z => extension h z
    HardySpec.holomorphic f ∧
    (∀ R : ℝ, 0 ≤ R → R < 1 →
      TendstoUniformlyOn (fun N : ℕ => fun z : ℂ =>
        ∑ n ∈ Finset.range N, coeff h n * z ^ n)
        (extension h) atTop (Metric.closedBall 0 R)) ∧
    (p ≠ ∞ → ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HardySpec.Mp p.toReal f r ≤ (eLpNorm h p circleHaar).toReal) ∧
    (p = ∞ → ∀ z : HardySpec.Disk, ‖f z‖ ≤ (eLpNorm h p circleHaar).toReal) ∧
    (∀ᵐ ζ ∂circleHaar, HardySpec.NTLimit f (circleEquiv.symm ζ) (h ζ))

end FourVolumeAnalysis.AN04.HardyInverseSpec
