import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_D03_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D03_02
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRelativeEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Topology
namespace A056.OT

private theorem curvatureLimit {K D H : ℝ} (hK : 0 < K)
    (h : ∀ t : unitInterval, 0 ≤ (t : ℝ) * H - K / 2 * t * (1 - t) * D) :
    D ≤ 2 / K * H := by
  have hc : Continuous (fun t : ℝ => K / 2 * (1 - t) * D) := by fun_prop
  have bound : K / 2 * (1 - (0 : ℝ)) * D ≤ H := by
    apply le_of_tendsto (hc.continuousWithinAt (s := Set.Ioi 0) (x := 0))
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    apply le_of_mul_le_mul_left _ ht.1
    have hi := h ⟨t, ht.1.le, ht.2⟩
    change 0 ≤ t * H - K / 2 * t * (1 - t) * D at hi
    linarith only [hi]
  rw [div_mul_eq_mul_div, le_div_iff₀ hK]
  linarith only [bound]

theorem transportEntropy : Spec.transportEntropy := by
  intro X _ _ _ _ K m hK hCD μ
  letI : Nonempty X := m.nonempty
  let a : Pp X 2 (by norm_num) := ⟨m, compactMoment m⟩
  let b : Pp X 2 (by norm_num) := ⟨μ, compactMoment μ⟩
  refine ⟨compactMoment μ, compactMoment m, ?_⟩
  change ((Wp b a ^ 2 : ℝ) : EReal) ≤ ((2 / K : ℝ) : EReal) * relativeEntropy μ m
  by_cases htop : relativeEntropy μ m = ⊤
  · rw [htop, EReal.coe_mul_top_of_pos (by positivity)]
    exact le_top
  have hbot := EReal.bot_lt_zero.trans_le (relativeEntropy_nonneg μ m)
  have hm : ⊥ < relativeEntropy m m ∧ relativeEntropy m m < ⊤ := by
    rw [relativeEntropy_self]
    exact ⟨EReal.bot_lt_zero, EReal.zero_lt_top⟩
  obtain ⟨γ, _, hγ⟩ := hCD.2.2 a b hm ⟨hbot, lt_top_iff_ne_top.mpr htop⟩
  have hreal := EReal.coe_toReal htop hbot.ne'
  rw [wp_symm b a, ← hreal, ← EReal.coe_mul, EReal.coe_le_coe_iff]
  apply curvatureLimit hK
  intro t
  have he := (relativeEntropy_nonneg (γ t).law m).trans (hγ t)
  change 0 ≤ ((1 - (t : ℝ) : ℝ) : EReal) * relativeEntropy m m +
      ((t : ℝ) : EReal) * relativeEntropy μ m -
      ((K / 2 * (t : ℝ) * (1 - t) * Wp a b ^ 2 : ℝ) : EReal) at he
  rw [relativeEntropy_self, mul_zero, zero_add, ← hreal, ← EReal.coe_mul,
    ← EReal.coe_sub, EReal.coe_nonneg] at he
  exact he

end A056.OT
