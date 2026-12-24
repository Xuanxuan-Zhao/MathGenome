import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTimeSum
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MDoubling
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Orbit
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Filter.Finite

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MDoubling
open Filter
open scoped BigOperators ENNReal

namespace YeChenExp

open Specs.YeChenExp

theorem mem_effectiveTimes_of_le_conditional : MTimeSum.mem_effectiveTimes_of_le_type := by
  intro c U r i j hij hj
  obtain ⟨δ, hδ, hj⟩ := hj
  exact ⟨δ, hδ, (hj.and hij).mono fun n ⟨hn, hle⟩ => hn.trans (b_antitone c hle)⟩

private theorem closest_return_pow_two_le (c : ℂ) {C : ℝ} (hC : 0 < C)
    (hd : ∀ N : ℕ, 1 ≤ N → (b c N).toReal ≤ C * (b c (2 * N)).toReal)
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    (b c N).toReal ≤ C ^ m * (b c (2 ^ m * N)).toReal := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpos : 1 ≤ 2 ^ m * N := Nat.mul_pos (pow_pos (by decide) m) hN
    calc
      (b c N).toReal ≤ C ^ m * (b c (2 ^ m * N)).toReal := ih
      _ ≤ C ^ m * (C * (b c (2 * (2 ^ m * N))).toReal) :=
        mul_le_mul_of_nonneg_left (hd _ hpos) (pow_nonneg hC.le _)
      _ = C ^ (m + 1) * (b c (2 ^ (m + 1) * N)).toReal := by
        simp only [pow_succ C, pow_succ' (2 : ℕ), mul_assoc]

theorem sum_mem_effectiveTimes_conditional
    (doubling : MDoubling.closest_return_doubling_type) :
    MTimeSum.sum_mem_effectiveTimes_type := by
  intro c μ U r hreg hr k i hi
  change (fun n => ∑ j, i j n) ∈ effectiveTimes c U r
  by_cases hk : k = 0
  · subst k
    simpa using zero_mem_effectiveTimes c U r
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hi' : ∀ j, ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n in freeFilter U, ENNReal.ofReal (δ * r n) ≤ b c (i j n) := hi
  choose δ hδ hbound using hi'
  -- Take a common lower bound for the family before passing to its pointwise maximum.
  obtain ⟨jmin, hjmin⟩ := Finite.exists_min δ
  obtain ⟨C, κ, β, hC, _, _, hd⟩ := doubling c μ hreg
  refine ⟨δ jmin / C ^ k, div_pos (hδ jmin) (pow_pos hC _), ?_⟩
  filter_upwards [Filter.eventually_all.mpr hbound] with n hn
  obtain ⟨jmax, hjmax⟩ := Finite.exists_max (fun j => i j n)
  have hsum : (∑ j, i j n) ≤ 2 ^ k * i jmax n := calc
    (∑ j, i j n) ≤ ∑ _j : Fin k, i jmax n := Finset.sum_le_sum fun j _ => hjmax j
    _ = k * i jmax n := by simp
    _ ≤ 2 ^ k * i jmax n := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
  change ENNReal.ofReal (δ jmin / C ^ k * r n) ≤ b c (∑ j, i j n)
  apply le_trans _ (b_antitone c hsum)
  by_cases hzero : i jmax n = 0
  · simp [hzero, b_zero]
  have hpos : 1 ≤ i jmax n := Nat.pos_of_ne_zero hzero
  have hscaled : δ jmin * r n ≤ (b c (i jmax n)).toReal := by
    refine (mul_le_mul_of_nonneg_right (hjmin jmax) (hr.1 n).le).trans ?_
    exact (ENNReal.ofReal_le_iff_le_toReal (b_finite c hpos).ne).mp (hn jmax)
  apply (ENNReal.ofReal_le_iff_le_toReal
    (b_finite c (Nat.mul_pos (pow_pos (by decide) k) hpos)).ne).mpr
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (pow_pos hC k)).mpr
  rw [mul_comm _ (C ^ k)]
  exact hscaled.trans (closest_return_pow_two_le c hC (fun N hN => (hd N hN).2.1) hpos k)

end YeChenExp

theorem _root_.«YeChenExp».«mem_effectiveTimes_of_le» : _root_.«Specs».«YeChenExp».«MTimeSum».«mem_effectiveTimes_of_le_type» :=
  @_root_.«YeChenExp».«mem_effectiveTimes_of_le_conditional»
theorem _root_.«YeChenExp».«sum_mem_effectiveTimes» : _root_.«Specs».«YeChenExp».«MTimeSum».«sum_mem_effectiveTimes_type» :=
  @_root_.«YeChenExp».«sum_mem_effectiveTimes_conditional» (@_root_.«YeChenExp».«closest_return_doubling»)
