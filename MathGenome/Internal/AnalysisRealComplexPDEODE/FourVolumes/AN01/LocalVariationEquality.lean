import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D01_03
import Mathlib.Tactic.Linarith

open Set MeasureTheory

namespace FourVolumes.AN01

theorem localVariationEquality (F : ℝ → ℝ) {a b : ℝ} (hab : a < b)
    (hF : BV F a b) (_hr : RightContinuousOn F a b)
    (he : (variation F a b).toReal = (∫ x in a..b, |deriv F x|))
    {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    (variation F u v).toReal = (∫ x in u..v, |deriv F x|) ∧
    |F v - F u| ≤ (∫ x in u..v, |deriv F x|) := by
  have hav := hau.trans huv
  have hub := huv.trans hvb
  have hfin {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      variation F s t ≠ ⊤ :=
    ne_of_lt (bv_subinterval hF hs hst ht)
  have hadd {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      (variation F a t).toReal = (variation F a s).toReal + (variation F s t).toReal := by
    rw [variation_additive F hs hst,
      ENNReal.toReal_add (hfin le_rfl hs (hst.trans ht)) (hfin hs hst ht)]
  have hi := (bv_differentiation F hab hF).2.1
  have hint {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      IntervalIntegrable (fun x => |deriv F x|) volume s t := by
    apply IntervalIntegrable.abs
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
    exact hi.mono_set (Icc_subset_Icc hs ht)
  have hbound {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
      (∫ x in s..t, |deriv F x|) ≤ (variation F s t).toReal := by
    rcases hst.eq_or_lt with rfl | hlt
    · simp
    exact (bv_differentiation F hlt (bv_subinterval hF hs hlt.le ht)).2.2
  -- Each of the three deficits is nonnegative and their sum vanishes.
  rw [hadd hav hvb le_rfl, hadd hau huv hvb,
    ← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hav hvb)
      (hint hav hvb le_rfl),
    ← intervalIntegral.integral_add_adjacent_intervals (hint le_rfl hau hub)
      (hint hau huv hvb)] at he
  have hlocal : (variation F u v).toReal = (∫ x in u..v, |deriv F x|) := by
    linarith only [he, hbound le_rfl hau hub, hbound hau huv hvb, hbound hav hvb le_rfl]
  refine ⟨hlocal, ?_⟩
  have hg := (variation_growth F hab hF).2 u ⟨hau, hub⟩ v ⟨hav, hvb⟩ huv
  dsimp only at hg
  rw [hadd hau huv hvb, add_sub_cancel_left, hlocal] at hg
  exact hg

end FourVolumes.AN01
