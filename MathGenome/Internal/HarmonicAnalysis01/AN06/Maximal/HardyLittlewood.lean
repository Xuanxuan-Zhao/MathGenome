import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Balls
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.SingularIntegrals.MaximalStrongBoundsAndDifferentiation

/-! Centered Hardy–Littlewood maximal estimates on Euclidean space. -/

open MeasureTheory Metric
open scoped ENNReal NNReal

namespace AN06.Maximal

universe v

theorem centeredBallMaximal_measurable (d : ℕ) (_hd : 0 < d)
    {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F) :
    Measurable (centeredBallMaximal f) :=
  ExpandedFA.SingularIntegrals.centeredMaximal_measurable d f

theorem centeredBallMaximal_weak_one (d : ℕ) (_hd : 0 < d)
    {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F)
    (hf : Integrable f volume) (a : ℝ) (ha : 0 < a) :
    volume {x | ENNReal.ofReal a < centeredBallMaximal f x} ≤
      (5 : ℝ≥0∞) ^ d * ENNReal.ofReal (∫ x, ‖f x‖) / ENNReal.ofReal a :=
  ExpandedFA.SingularIntegrals.centeredMaximal_weak d f hf a ha

theorem centeredBallMaximal_strong_finite (d : ℕ) (hd : 0 < d) (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F),
      MemLp f (ENNReal.ofReal p) volume →
      (∫⁻ x, centeredBallMaximal f x ^ p) ^ (1 / p) ≤
          (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume ∧
      (∀ᵐ x ∂volume, centeredBallMaximal f x < ∞) ∧
      MemLp (fun x => (centeredBallMaximal f x).toReal) (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x => (centeredBallMaximal f x).toReal) (ENNReal.ofReal p) volume ≤
          (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := by
  obtain ⟨C, hC⟩ := ExpandedFA.SingularIntegrals.centeredMaximal_strong_finite.{v} d p hp
  refine ⟨C, ?_⟩
  intro F _ f hf
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hbound : (∫⁻ x, centeredBallMaximal f x ^ p) ^ (1 / p) ≤
      (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume := hC f hf
  have hnorm : (∫⁻ x, centeredBallMaximal f x ^ p) ^ (1 / p) < ∞ :=
    hbound.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top)
  have hmoment : (∫⁻ x, centeredBallMaximal f x ^ p) < ∞ :=
    (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp0)).mp hnorm
  have hm := centeredBallMaximal_measurable d hd f
  have hfinite : ∀ᵐ x ∂volume, centeredBallMaximal f x < ∞ := by
    filter_upwards [ae_lt_top (hm.pow_const p) hmoment.ne] with x hx
    exact (ENNReal.rpow_lt_top_iff_of_pos hp0).mp hx
  have hg := hm.ennreal_toReal.aestronglyMeasurable (μ := volume)
  have heq : eLpNorm (fun x => (centeredBallMaximal f x).toReal) (ENNReal.ofReal p) volume =
      (∫⁻ x, centeredBallMaximal f x ^ p) ^ (1 / p) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp0.le]
    congr 1
    apply lintegral_congr_ae
    filter_upwards [hfinite] with x hx
    rw [Real.enorm_toReal hx.ne]
  exact ⟨hbound, hfinite, heq.trans_lt hnorm, heq.trans_le hbound⟩

theorem centeredBallMaximal_strong_infinity (d : ℕ) (_hd : 0 < d)
    {F : Type v} [NormedAddCommGroup F] (f : Fourier.Euclidean d → F)
    (hf : MemLp f ∞ volume) :
    essSup (centeredBallMaximal f) volume ≤ eLpNorm f ∞ volume :=
  ExpandedFA.SingularIntegrals.centeredMaximal_strong_infinity d f hf

theorem centeredBallMaximal_not_strong_one (d : ℕ) (hd : 0 < d) :
    let f : Fourier.Euclidean d → ℝ := (ball 0 1).indicator (fun _ => 1)
    Integrable f volume ∧ (∫⁻ x, centeredBallMaximal f x) = ∞ :=
  ExpandedFA.SingularIntegrals.centeredMaximal_not_strong_one d hd

end AN06.Maximal
