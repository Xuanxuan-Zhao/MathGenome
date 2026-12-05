import MathGenome.Internal.HarmonicAnalysis01.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.Balls
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SingularIntegrals.MaximalWeakBound

/-! Centered and uncentered Hardy–Littlewood maximal functions over Euclidean
open balls, with native Lebesgue measure. -/

open MeasureTheory Metric
open scoped ENNReal

namespace AN06.Maximal

noncomputable section

universe v

variable {d : ℕ} {F : Type v} [NormedAddCommGroup F]

/-- The extended average of the norm of a function on a ball. -/
abbrev ballAverage (f : Fourier.Euclidean d → F) (c : Fourier.Euclidean d) (r : ℝ) :
    ℝ≥0∞ :=
  Specs.AN06.Maximal.ballAverage f c r

/-- The supremum over all positive-radius balls centered at the evaluation point. -/
abbrev centeredBallMaximal (f : Fourier.Euclidean d → F) (x : Fourier.Euclidean d) :
    ℝ≥0∞ :=
  ExpandedFA.SingularIntegrals.MaximalWeakBoundSpec.MaximalValue volume f x

/-- The supremum over all positive-radius balls containing the evaluation point. -/
def uncenteredBallMaximal (f : Fourier.Euclidean d → F) (x : Fourier.Euclidean d) :
    ℝ≥0∞ :=
  ⨆ c, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨆ (_ : x ∈ ball c r), ballAverage f c r

/-- For locally integrable input the extended average equals the ordinary norm integral
divided by the ball's volume. -/
theorem ballAverage_eq_integral (f : Fourier.Euclidean d → F)
    (hf : LocallyIntegrable f volume) (c : Fourier.Euclidean d) {r : ℝ}
    (hr : 0 < r) :
    ballAverage f c r =
      ENNReal.ofReal ((volume.real (ball c r))⁻¹ * ∫ y in ball c r, ‖f y‖) := by
  have hfi : IntegrableOn f (ball c r) volume :=
    (hf.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hvol : 0 < (volume : Measure (Fourier.Euclidean d)).real (ball c r) :=
    ENNReal.toReal_pos (measure_ball_pos volume c hr).ne' measure_ball_lt_top.ne
  change (∫⁻ y in ball c r, ‖f y‖ₑ) / volume (ball c r) = _
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hvol.le),
    ofReal_integral_norm_eq_lintegral_enorm hfi, ENNReal.ofReal_inv_of_pos hvol,
    Measure.real, ENNReal.ofReal_toReal measure_ball_lt_top.ne, ENNReal.div_eq_inv_mul]

theorem centeredBallMaximal_eq_integral (f : Fourier.Euclidean d → F)
    (hf : LocallyIntegrable f volume) (x : Fourier.Euclidean d) :
    centeredBallMaximal f x =
      ⨆ r : ℝ, ⨆ (_ : 0 < r),
        ENNReal.ofReal ((volume.real (ball x r))⁻¹ * ∫ y in ball x r, ‖f y‖) :=
  ExpandedFA.SingularIntegrals.centeredMaximal_ballIntegral d f hf x

theorem uncenteredBallMaximal_eq_integral (f : Fourier.Euclidean d → F)
    (hf : LocallyIntegrable f volume) (x : Fourier.Euclidean d) :
    uncenteredBallMaximal f x =
      ⨆ c, ⨆ r : ℝ, ⨆ (_ : 0 < r), ⨆ (_ : x ∈ ball c r),
        ENNReal.ofReal ((volume.real (ball c r))⁻¹ * ∫ y in ball c r, ‖f y‖) := by
  unfold uncenteredBallMaximal
  refine iSup_congr fun c => iSup_congr fun r => iSup_congr fun hr => iSup_congr fun _ => ?_
  exact ballAverage_eq_integral f hf c hr

theorem centeredBallMaximal_congr {f g : Fourier.Euclidean d → F}
    (hfg : f =ᵐ[volume] g) :
    centeredBallMaximal f = centeredBallMaximal g :=
  ExpandedFA.SingularIntegrals.centeredMaximal_congr volume f g hfg

theorem uncenteredBallMaximal_congr {f g : Fourier.Euclidean d → F}
    (hfg : f =ᵐ[volume] g) :
    uncenteredBallMaximal f = uncenteredBallMaximal g := by
  funext x
  unfold uncenteredBallMaximal
  refine iSup_congr fun c => iSup_congr fun r => iSup_congr fun _ => iSup_congr fun _ => ?_
  change (∫⁻ y in ball c r, ‖f y‖ₑ) / volume (ball c r) =
    (∫⁻ y in ball c r, ‖g y‖ₑ) / volume (ball c r)
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hfg] with y hy
  rw [hy]

end

end AN06.Maximal
