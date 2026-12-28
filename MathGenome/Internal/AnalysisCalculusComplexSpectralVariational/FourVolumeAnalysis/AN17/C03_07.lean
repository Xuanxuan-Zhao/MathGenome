import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C03_07
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace FourVolumeAnalysis.AN17.C03_07

private theorem dual_pos_arg (q : ℝ) (hq : 0 < q) :
    dual q = ((-1 / (4 * q) : ℝ) : EReal) := by
  unfold dual
  apply le_antisymm
  · refine (iInf_le _ (1 / (2 * q))).trans ?_
    apply EReal.coe_le_coe
    exact le_of_eq (by field_simp; ring)
  · refine le_iInf fun x => EReal.coe_le_coe ?_
    rw [div_le_iff₀ (by positivity : 0 < 4 * q)]
    nlinarith [sq_nonneg (2 * q * x - 1)]

private theorem dual_zero : dual 0 = ⊥ := by
  refine (EReal.eq_bot_iff_forall_lt _).2 fun y => ?_
  unfold dual
  refine lt_of_le_of_lt (iInf_le _ (1 - y)) (EReal.coe_lt_coe ?_)
  linarith

theorem finiteOptimum : finiteOptimumSpec := by
  have feasible : ∀ x : ℝ, x ^ 2 ≤ 0 ↔ x = 0 := by
    intro x
    constructor
    · intro h
      exact sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg x))
    · rintro rfl
      simp
  have strict : ∀ q : ℝ, 0 ≤ q → dual q < 0 := by
    intro q hq
    rcases hq.eq_or_lt with h | h
    · subst q
      rw [dual_zero]
      exact EReal.bot_lt_coe 0
    rw [dual_pos_arg q h]
    exact EReal.coe_lt_coe (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have obj : HasDerivAt (fun x : ℝ => -x) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have con : HasDerivAt (fun x : ℝ => x ^ 2) 0 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).pow 2
  refine ⟨feasible, ?_, dual_pos_arg, dual_zero, ?_, strict, obj, con, ?_⟩
  · refine ⟨⟨0, (feasible 0).2 rfl, neg_zero⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simp [(feasible x).1 hx]
  · refine le_antisymm (iSup_le fun q => iSup_le fun h => (strict q h).le) ?_
    by_contra! h
    obtain ⟨y, hy, hy0⟩ := EReal.exists_between_coe_real h
    have hn : y < 0 := EReal.coe_lt_coe_iff.mp hy0
    let q := 1 / (4 * -y)
    have hq : 0 < q := div_pos one_pos (mul_pos (by norm_num) (neg_pos.mpr hn))
    apply hy.not_ge
    refine le_iSup_of_le q (le_iSup_of_le hq.le ?_)
    rw [dual_pos_arg q hq]
    apply EReal.coe_le_coe
    exact le_of_eq (by unfold q; field_simp)
  · rintro ⟨q, _, h⟩
    rw [obj.deriv, con.deriv] at h
    norm_num at h

end FourVolumeAnalysis.AN17.C03_07
