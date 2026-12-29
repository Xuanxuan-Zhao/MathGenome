import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.LocalVariationEquality
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D01_02

open Set MeasureTheory

namespace FourVolumes.AN01

/-- AN-01, Corollary 3.15. -/
theorem variation_eq_integral_abs_deriv_iff_ac (F : ℝ → ℝ) {a b : ℝ}
    (hab : a < b) (hF : BV F a b) (hr : RightContinuousOn F a b) :
    (variation F a b).toReal = (∫ t in a..b, |deriv F t|) ↔ AC F a b := by
  have hi := (bv_differentiation F hab hF).2.1
  constructor
  · intro he
    have hg : IntegrableOn (fun t => |deriv F t|) (Icc a b) := hi.abs
    have hint {u v : ℝ} (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
        IntervalIntegrable (fun t => |deriv F t|) volume u v :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le huv).2
        (hg.mono_set (Icc_subset_Icc hau hvb))
    -- Use the same delta as for the primitive on the given family.
    intro ε hε
    obtain ⟨δ, hδ, hsmall⟩ := (ac_primitive 0 hab hg).1 ε hε
    refine ⟨δ, hδ, ?_⟩
    intro m u v huv hmem hdis hlen
    refine lt_of_le_of_lt (Finset.sum_le_sum ?_) (hsmall m u v huv hmem hdis hlen)
    intro j _
    obtain ⟨⟨hau, hub⟩, ⟨_, hvb⟩⟩ := hmem j
    have hstep := (localVariationEquality F hab hF hr he hau (huv j).le hvb).2
    simp only [Real.norm_eq_abs, zero_add]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint le_rfl hau hub) (hint hau (huv j).le hvb), add_sub_cancel_left]
    exact hstep.trans (le_abs_self _)
  · intro hac
    have hrep := ((D11.Ch12.AcFtc.ftc_real F hab).2.1.mp hac).2.2
    rw [variation_of_representation hab hi hrep le_rfl hab.le le_rfl,
      ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg_of_forall hab.le
        (fun t => abs_nonneg (deriv F t)))]

end FourVolumes.AN01
