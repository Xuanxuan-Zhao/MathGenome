import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.OffDiagonalMarcinkiewicz
import MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.OffDiagonalLorentz
import Batteries.Tactic.OpenPrivate

open MeasureTheory
open scoped ENNReal NNReal

namespace AN06.Interpolation

open OffDiagonalLorentzSpec (MemLorentz size WeakBound)
open OffDiagonalMarcinkiewiczSpec

open private sumDomain_of_left sumDomain_of_right from MathGenome.Internal.HarmonicAnalysis01.AN06.Interpolation.OffDiagonalLorentz

universe u v w

/-- The full Lorentz interpolation bound for the off-diagonal couple. -/
theorem offDiagonal_marcinkiewicz_lorentz : LorentzInterpolation.{u, v, w} :=
  offDiagonal_lorentz_interpolation

private theorem one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : 1 ≤ ENNReal.ofReal p := by
  simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp

private theorem size_self_eq_eLpNorm {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} {a : ℝ}
    (ha : 0 < a) (ha' : a ≤ 1) (hf : AEStronglyMeasurable f μ) :
    size μ a (ENNReal.ofReal a⁻¹) f = eLpNorm f (exponent a) μ := by
  simpa only [size, exponent, ite_eq_right ha.ne'] using
    lorentzSize_self_eq_eLpNorm hf ((one_le_inv₀ ha).2 ha')

private theorem endpoint_embedding {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} {f : X → E} {a : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hf : MemLorentz μ a 1 f) :
    MemLp f (exponent a) μ ∧ eLpNorm f (exponent a) μ ≤ 4 * size μ a 1 f := by
  have hnorm : eLpNorm f (exponent a) μ ≤ 4 * size μ a 1 f := by
    by_cases hz : a = 0
    · have heq : size μ a 1 f = eLpNorm f (exponent a) μ := by
        simpa only [size, exponent, ite_eq_left hz] using lorentzEndpointSize_eq_eLpNorm hf.1
      rw [← heq]
      simpa only [one_mul] using
        mul_le_mul_left (show (1 : ℝ≥0∞) ≤ 4 by norm_num) (size μ a 1 f)
    · have hpos : 0 < a := lt_of_le_of_ne ha (Ne.symm hz)
      have hp := (one_le_inv₀ hpos).2 ha'
      rw [← size_self_eq_eLpNorm hpos ha' hf.1]
      simpa only [size, ite_eq_right hz] using
        lorentzSize_le_of_secondary_le μ f hp le_rfl (one_le_ofReal hp)
  exact ⟨hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.2), hnorm⟩

private theorem weakBound_of_lebesgueWeakBound {X Y 𝕜 : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [RCLike 𝕜]
    {μ : Measure X} {ν : Measure Y} {a b : ℝ} {M : ℝ≥0} {T : (X → 𝕜) → Y → 𝕜}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hM : LebesgueWeakBound μ ν a b M T)
    (hT : ∀ f, MemLorentz μ a 1 f → AEStronglyMeasurable (T f) ν) :
    WeakBound μ ν a b (M * 4) T := by
  intro f hf
  obtain ⟨hfLp, hnorm⟩ := endpoint_embedding ha ha' hf
  have hsize : size ν b ∞ (T f) =
      if b = 0 then eLpNorm (T f) ∞ ν else weakSize ν b⁻¹ (T f) := by
    by_cases hz : b = 0
    · simpa only [size, ite_eq_left hz] using lorentzEndpointSize_eq_eLpNorm (hT f hf)
    · have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hz)
      simpa only [size, ite_eq_right hz] using
        lorentzSize_top_eq_weakSize (hT f hf).norm.aemeasurable ((one_le_inv₀ hpos).2 hb')
  rw [hsize]
  calc
    _ ≤ (M : ℝ≥0∞) * eLpNorm f (exponent a) μ := hM f hfLp
    _ ≤ (M : ℝ≥0∞) * (4 * size μ a 1 f) := mul_le_mul_right hnorm _
    _ = _ := by push_cast; rw [mul_assoc]

/-- Weak endpoint bounds on ordinary Lebesgue inputs imply the strong interior
estimate when the interpolated input exponent is at most the output exponent. -/
theorem offDiagonal_marcinkiewicz_lebesgue : LebesgueInterpolation.{u, v, w} := by
  intro a₀ a₁ b₀ b₁ θ M₀ M₁ ha₁ ha₁₀ ha₀' hb₀ hb₀' hb₁ hb₁' hbd hθ hθ'
  let a := (1 - θ) * a₀ + θ * a₁
  let b := (1 - θ) * b₀ + θ * b₁
  change b ≤ a → ∃ C : ℝ≥0, _
  intro hba
  have ha₀ : 0 < a₀ := ha₁.trans_lt ha₁₀
  have ha₁' : a₁ ≤ 1 := ha₁₀.le.trans ha₀'
  have ha : 0 < a :=
    add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hθ') ha₀) (mul_nonneg hθ.le ha₁)
  have ha' : a ≤ 1 := by
    dsimp [a]
    nlinarith [mul_nonneg (sub_nonneg.mpr hθ'.le) (sub_nonneg.mpr ha₀'),
      mul_nonneg hθ.le (sub_nonneg.mpr ha₁')]
  have hb : 0 < b := by
    rcases lt_or_gt_of_ne hbd with h | h
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr hθ'.le) hb₀) (mul_pos hθ (hb₀.trans_lt h))
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (sub_pos.mpr hθ') (hb₁.trans_lt h)) (mul_nonneg hθ.le hb₁)
  have hb' : b ≤ 1 := hba.trans ha'
  have hr := one_le_ofReal ((one_le_inv₀ ha).2 ha')
  have hrq : ENNReal.ofReal a⁻¹ ≤ ENNReal.ofReal b⁻¹ :=
    ENNReal.ofReal_le_ofReal (inv_anti₀ hb hba)
  obtain ⟨K, hK⟩ := offDiagonal_marcinkiewicz_lorentz.{u, v, w}
    a₀ a₁ b₀ b₁ θ (ENNReal.ofReal a⁻¹) (M₀ * 4) (M₁ * 4)
    ha₁ ha₁₀ ha₀' hb₀ hb₀' hb₁ hb₁' hbd hθ hθ' hr
  refine ⟨4 * K, ?_⟩
  intro X Y 𝕜 _ _ _ μ ν _ _ T hT hM₀ hM₁ f hf
  have hdom {g : X → 𝕜} (hg : OffDiagonalLorentzSpec.sumDomain μ a₀ a₁ g) :
      MemLebesgueSum μ (exponent a₀) (exponent a₁) g := by
    obtain ⟨g₀, g₁, hg₀, hg₁, he⟩ := hg
    exact ⟨g₀, g₁, (endpoint_embedding ha₀.le ha₀' hg₀).1,
      (endpoint_embedding ha₁ ha₁' hg₁).1, he.symm⟩
  have hM₀' := weakBound_of_lebesgueWeakBound ha₀.le ha₀' hb₀ hb₀' hM₀
    (fun g hg => hT.measurable g (sumDomain_of_left hg))
  have hM₁' := weakBound_of_lebesgueWeakBound ha₁ ha₁' hb₁ hb₁' hM₁
    (fun g hg => hT.measurable g (sumDomain_of_right hg))
  have hfsize := size_self_eq_eLpNorm ha ha' hf.aestronglyMeasurable
  have hfLorentz : MemLorentz μ a (ENNReal.ofReal a⁻¹) f :=
    ⟨hf.aestronglyMeasurable, hfsize.trans_lt hf.eLpNorm_lt_top⟩
  obtain ⟨hsum, hTf, hbound⟩ := hK μ ν T hT hM₀' hM₁' f hfLorentz
  have hsecondary : size ν b (ENNReal.ofReal b⁻¹) (T f) ≤
      4 * size ν b (ENNReal.ofReal a⁻¹) (T f) := by
    simpa only [size, ite_eq_right hb.ne'] using
      lorentzSize_le_of_secondary_le ν (T f) ((one_le_inv₀ hb).2 hb') hr hrq
  have hnorm : eLpNorm (T f) (exponent b) ν ≤
      ((4 * K : ℝ≥0) : ℝ≥0∞) * eLpNorm f (exponent a) μ := by
    rw [← size_self_eq_eLpNorm hb hb' hTf.1, ← hfsize]
    calc
      _ ≤ 4 * size ν b (ENNReal.ofReal a⁻¹) (T f) := hsecondary
      _ ≤ 4 * ((K : ℝ≥0∞) * size μ a (ENNReal.ofReal a⁻¹) f) := mul_le_mul_right hbound _
      _ = _ := by push_cast; rw [mul_assoc]
  exact ⟨hsum, hdom hsum,
    hnorm.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.eLpNorm_lt_top),
    hnorm⟩

end AN06.Interpolation
