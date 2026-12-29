import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.D03_01
import Mathlib.Analysis.SpecificLimits.Basic

open SingleVariableAnalysis Filter Finset
open scoped Topology

namespace FourVolumes.AN01

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem scaled_mean (s : ℕ → E) (k n : ℕ) :
    ((k : ℝ) / n + (n : ℝ)⁻¹) •
        (((k : ℝ) + 1)⁻¹ • ∑ j ∈ range (k + 1), s j) =
      (n : ℝ)⁻¹ • ∑ j ∈ range (k + 1), s j := by
  rw [smul_smul, ← one_div, ← add_div, div_eq_mul_inv, mul_right_comm,
    mul_inv_cancel₀ (by positivity), one_mul, one_div]

theorem tendsto_of_cesaro_slowOscillation (s : ℕ → E) (S : E)
    (h : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ • ∑ j ∈ range (n + 1), s j)
      atTop (𝓝 S))
    (osc : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 < L ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n → n ≤ k → (k : ℝ) ≤ L * n → ‖s k - s n‖ ≤ ε) :
    Tendsto s atTop (𝓝 S) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨L, hL, N, hN⟩ := osc (ε / 2) (half_pos hε)
  let m (n : ℕ) := ⌊L * n⌋₊
  have hr : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 L) :=
    (tendsto_nat_floor_mul_div_atTop (zero_le_one.trans hL.le)).comp
      tendsto_natCast_atTop_atTop
  have hlt : ∀ᶠ n in atTop, n < m n := by
    filter_upwards [hr.eventually (lt_mem_nhds hL), eventually_gt_atTop 0] with n hn hn0
    have hn' : 1 < (m n : ℝ) / n := hn
    rw [lt_div_iff₀ (by positivity), one_mul] at hn'
    exact_mod_cast hn'
  have hm : Tendsto m atTop atTop :=
    tendsto_atTop_mono' _ (hlt.mono fun _ hn => hn.le) tendsto_id
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hd := hr.sub (tendsto_const_nhds (x := (1 : ℝ)))
  let B (n : ℕ) := ((m n : ℝ) - n)⁻¹ • ∑ j ∈ Ico (n+1) (m n+1), s j
  have hb : Tendsto B atTop (𝓝 S) := by
    have ht := (hd.inv₀ (sub_ne_zero.mpr hL.ne')).smul
      (((hr.add hi).smul (h.comp hm)).sub
        (((tendsto_const_nhds (x := (1 : ℝ))).add hi).smul h))
    rw [add_zero, add_zero, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr hL.ne')] at ht
    apply ht.congr'
    filter_upwards [hlt, eventually_gt_atTop 0] with n hn hn0
    simp only [Function.comp_apply, B]
    have hn' : (n : ℝ) ≠ 0 := by positivity
    have hs := scaled_mean s n n
    rw [div_self hn'] at hs
    rw [scaled_mean, hs,
      ← smul_sub, sum_Ico_eq_sub s (by omega), smul_smul]
    congr 1
    have hmn : (n : ℝ) < m n := by exact_mod_cast hn
    field_simp
    <;> ring
  filter_upwards [hlt, eventually_ge_atTop N,
    Metric.tendsto_nhds.mp hb (ε / 2) (half_pos hε)] with n hn hnN hB
  have hdpos : 0 < (m n : ℝ) - n := sub_pos.mpr (by exact_mod_cast hn)
  let I := Ico (n+1) (m n+1)
  have hc : (I.card : ℝ) = (m n : ℝ) - n := by
    simp [I, Nat.card_Ico, Nat.cast_sub hn.le]
  have hsum : ‖∑ k ∈ I, (s k - s n)‖ ≤ ((m n : ℝ) - n) * (ε / 2) := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ I, ε / 2 := by
        apply sum_le_sum
        intro k hk
        obtain ⟨hk₁,hk₂⟩ := mem_Ico.mp hk
        apply hN n k hnN (by omega)
        have hkm : k ≤ m n := by omega
        have hL0 := zero_le_one.trans hL.le
        exact (Nat.cast_le.mpr hkm).trans (Nat.floor_le (mul_nonneg hL0 (Nat.cast_nonneg n)))
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc]
  have hclose : dist (s n) (B n) ≤ ε / 2 := by
    have he : B n - s n = ((m n : ℝ) - n)⁻¹ • ∑ k ∈ I, (s k - s n) := by
      rw [sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hc, smul_sub,
        inv_smul_smul₀ hdpos.ne']
    rw [dist_comm, dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hdpos)]
    exact (mul_le_mul_of_nonneg_left hsum (inv_pos.mpr hdpos).le).trans_eq
      (inv_mul_cancel_left₀ hdpos.ne' _)
  exact (dist_triangle _ (B n) _).trans_lt
    ((add_lt_add_of_le_of_lt hclose hB).trans_eq (add_halves ε))

theorem realSeriesHasSum_of_cesaro_slowOscillation (a : ℕ → ℝ) (S : ℝ) (h : RealSeriesCesaroHasSum a S)
    (osc : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 < L ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n → n ≤ k → (k : ℝ) ≤ L * n →
        ‖realPartialSum a k - realPartialSum a n‖ ≤ ε) :
    RealSeriesHasSum a S := by
  apply (realSeriesHasSum_iff a S).mpr
  apply tendsto_of_cesaro_slowOscillation _ _ _ osc
  have ht := (realSeriesCesaroHasSum_iff a S).mp h
  exact ht

theorem complexSeriesHasSum_of_cesaro_slowOscillation (a : ℕ → ℂ) (S : ℂ) (h : ComplexSeriesCesaroHasSum a S)
    (osc : ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 1 < L ∧ ∃ N : ℕ,
      ∀ n k : ℕ, N ≤ n → n ≤ k → (k : ℝ) ≤ L * n →
        ‖complexPartialSum a k - complexPartialSum a n‖ ≤ ε) :
    ComplexSeriesHasSum a S := by
  apply (complexSeriesHasSum_iff a S).mpr
  apply tendsto_of_cesaro_slowOscillation _ _ _ osc
  have ht := (complexSeriesCesaroHasSum_iff a S).mp h
  apply ht.congr'
  filter_upwards with n
  simp [complexSeriesCesaroMean_eq, Complex.real_smul]

end FourVolumes.AN01
