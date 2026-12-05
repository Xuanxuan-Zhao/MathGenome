import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Definitions
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Norm preservation and strong continuity of Lebesgue `Lp` translations. -/

open Filter MeasureTheory
open scoped ENNReal Topology
open AN06.Fourier (Euclidean)

namespace AN06.Convolution

noncomputable section

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- Translate a Lebesgue `Lp` class by `y`. -/
def lpTranslate (y : Euclidean d) (f : Lp E p (volume : Measure (Euclidean d))) :
    Lp E p (volume : Measure (Euclidean d)) :=
  Lp.compMeasurePreserving (fun x => x - y) (measurePreserving_sub_right volume y) f

/-- Translation of an `Lp` class agrees a.e. with pointwise translation. -/
theorem lpTranslate_ae (y : Euclidean d) (f : Lp E p (volume : Measure (Euclidean d))) :
    (lpTranslate y f : Euclidean d → E) =ᵐ[volume] translate y (f : Euclidean d → E) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume y)

@[simp] theorem norm_lpTranslate (y : Euclidean d)
    (f : Lp E p (volume : Measure (Euclidean d))) : ‖lpTranslate y f‖ = ‖f‖ :=
  Lp.norm_compMeasurePreserving f (measurePreserving_sub_right volume y)

private theorem lpTranslate_zero (f : Lp E p (volume : Measure (Euclidean d))) :
    lpTranslate 0 f = f := by
  apply Lp.ext
  filter_upwards [lpTranslate_ae 0 f] with x hx
  simpa only [translate, sub_zero] using hx

/-- The translation error tends to zero in every finite `Lp` norm with `1 ≤ p`. -/
theorem lpTranslation_norm_tendsto_zero [Fact (1 ≤ p)] (_hd : 1 ≤ d) (hp : p < ∞)
    (f : Lp E p (volume : Measure (Euclidean d))) :
    Tendsto (fun y : Euclidean d => ‖lpTranslate y f - f‖) (𝓝 0) (𝓝 0) := by
  let shifts (y : Euclidean d) : C(Euclidean d, Euclidean d) :=
    ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have hshifts : Continuous shifts :=
    ContinuousMap.continuous_of_continuous_uncurry shifts (continuous_snd.sub continuous_fst)
  have htranslate : Continuous (fun y : Euclidean d => lpTranslate y f) :=
    continuous_const.compMeasurePreservingLp hshifts
      (fun y => measurePreserving_sub_right volume y) hp.ne
  simpa only [Pi.sub_apply, lpTranslate_zero, sub_self, norm_zero] using
    ((htranslate.sub (continuous_const (y := f))).norm.tendsto (0 : Euclidean d))

end

end AN06.Convolution
