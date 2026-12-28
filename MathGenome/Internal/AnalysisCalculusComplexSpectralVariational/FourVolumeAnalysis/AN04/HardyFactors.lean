import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyFactors
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.CircleMeasure
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyLogModulus
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.Herglotz

noncomputable section
open MeasureTheory ExpandedFA.PartIV ExpandedFA.PartIV.PositiveHarmonic
namespace FourVolumeAnalysis.AN04.HardyFactors

def K : HardyFactorsSpec.KType := HardyFactorsSpec.K
def outer : HardyFactorsSpec.outerType := HardyFactorsSpec.outer
def outerOf : HardyFactorsSpec.outerOfType := HardyFactorsSpec.outerOf
def singular : HardyFactorsSpec.singularType := HardyFactorsSpec.singular
def SingularMeasure : HardyFactorsSpec.SingularMeasureType := HardyFactorsSpec.SingularMeasure

theorem K_angle : ∀ z t, K z (CircleMeasure.circleEquiv t) =
    (Hardy.η t + z) / (Hardy.η t - z) := by
  intro z t
  simp only [K, HardyFactorsSpec.K, CircleMeasure.coe_circleEquiv]

theorem outer_formula : ∀ h z, outer h z =
    Complex.exp (∫ t, K z (CircleMeasure.circleEquiv t) * (h t : ℂ) ∂Hardy.dm) := by
  intro h z
  simp only [K_angle]
  rfl

theorem singular_formula : ∀ σ z, singular σ z =
    Complex.exp (-(∫ ζ, K z ζ ∂σ)) := by
  intro σ z
  simp [singular, HardyFactorsSpec.singular, HardyFactorization.singularFactor,
    Herglotz.herglotzTransform, K, HardyFactorsSpec.K]

open HardyLogModulus in
theorem outer_properties : ∀ h, Integrable h Hardy.dm →
    DifferentiableOn ℂ (outer h) HardySpec.disk ∧
    (∃ a : ℝ, 0 < a ∧ outer h 0 = (a : ℂ)) ∧
    ∀ z : ℂ, ‖z‖ < 1 → outer h z ≠ 0 ∧
      Real.log ‖outer h z‖ =
        ∫ t, CircleMeasure.P z (CircleMeasure.circleEquiv t) * h t ∂Hardy.dm := by
  intro h hh
  refine ⟨(integral_holomorphic h hh).cexp, ?_, ?_⟩
  · refine ⟨Real.exp (∫ t, h t ∂Hardy.dm), Real.exp_pos _, ?_⟩
    rw [outer_formula, Complex.ofReal_exp]
    simp [K, HardyFactorsSpec.K, Circle.coe_ne_zero, integral_complex_ofReal]
  · intro z hz
    refine ⟨Complex.exp_ne_zero _, ?_⟩
    have hd : z ∈ HardySpec.disk := by simpa [HardyDiskSpec.disk] using hz
    have he := exponential_norm h hh 1 norm_one z hd
    rw [exponentialFactor, one_mul] at he
    change Real.log ‖Complex.exp (logarithmicIntegral h z)‖ = _
    rw [he, Real.log_exp]
    simp only [CircleMeasure.P, CircleMeasureSpec.P, circlePoissonKernel,
      CircleMeasure.coe_circleEquiv]
    rfl

theorem singular_properties : ∀ σ, IsFiniteMeasure σ →
    DifferentiableOn ℂ (singular σ) HardySpec.disk ∧
    (∃ a : ℝ, 0 < a ∧ singular σ 0 = (a : ℂ)) ∧
    ∀ z : ℂ, ‖z‖ < 1 → singular σ z ≠ 0 ∧ ‖singular σ z‖ ≤ 1 ∧
      Real.log ‖singular σ z‖ = -(∫ ζ, CircleMeasure.P z ζ ∂σ) := by
  intro σ hσ
  have h := (Herglotz.converse σ 0 hσ).1
  have hd : HardySpec.disk = unitDisk := by
    ext z
    simp [HardyDiskSpec.disk, unitDisk]
  have hs : singular σ = fun z => Complex.exp (-Herglotz.herglotzTransform σ 0 z) := by
    funext z
    simp [singular, HardyFactorsSpec.singular, HardyFactorization.singularFactor]
  rw [hs, hd]
  refine ⟨h.1.neg.cexp, ?_, ?_⟩
  · refine ⟨Real.exp (-σ.real Set.univ), Real.exp_pos _, ?_⟩
    simp [Herglotz.herglotzTransform_zero, Complex.ofReal_exp]
  · intro z hz
    refine ⟨Complex.exp_ne_zero _, ?_, ?_⟩
    · rw [Complex.norm_exp, Complex.neg_re, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (h.2 z hz)
    · rw [Complex.norm_exp, Real.log_exp, Complex.neg_re, Herglotz.herglotzTransform_re σ 0 hz]
      rfl

end FourVolumeAnalysis.AN04.HardyFactors
