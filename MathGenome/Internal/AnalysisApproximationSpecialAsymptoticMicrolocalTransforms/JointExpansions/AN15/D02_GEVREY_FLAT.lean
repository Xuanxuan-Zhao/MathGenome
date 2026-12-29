import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GevreyData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D02_GEVREY_FLAT
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace JointExpansions.AN15
open FlatSpec

theorem gevreyCoeff : FlatSpec.gevreyCoeff := by
  intro S F a C D r hC hD hr h near n hn
  let A := C * D ^ n * (n.factorial : ℝ)
  let B := C * D ^ (n+1) * ((n+1).factorial : ℝ)
  have hB : 0 < B := by unfold B; positivity
  change ‖a n‖ ≤ A
  by_contra! bad
  obtain ⟨z, hz, hp, hs⟩ := near (min r ((‖a n‖ - A) / B))
    (lt_min hr (div_pos (sub_pos.mpr bad) hB))
  obtain ⟨hzr, hzB⟩ := lt_min_iff.mp hs
  have h₁ := h n hn z hz hp hzr
  have h₂ := h (n+1) (by omega) z hz hp hzr
  rw [Finset.sum_range_succ, pow_succ ‖z‖] at h₂
  let P := ∑ i ∈ Finset.range n, a i * z ^ i
  have hu : ‖a n‖ * ‖z‖ ^ n ≤ (A + ‖z‖ * B) * ‖z‖ ^ n := by
    calc
      _ = ‖(F z - P) - (F z - (P + a n * z ^ n))‖ := by
        rw [show F z - P - (F z - (P + a n * z ^ n)) = a n * z ^ n by ring,
          norm_mul, norm_pow]
      _ ≤ _ := (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans (by
        unfold A B
        exact le_of_eq (by ring)))
  have := le_of_mul_le_mul_right hu (pow_pos hp n)
  linarith [(lt_div_iff₀ hB).mp hzB]

theorem gevreyTruncate : FlatSpec.gevreyTruncate := by
  intro S F a C D r hC hD hr h
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨C, Real.log 2 / (4 * D), min r (1 / (4 * D)), hC, by positivity,
    lt_min hr (by positivity), ?_⟩
  intro z hz hp hs
  obtain ⟨hzr, hsmall⟩ := lt_min_iff.mp hs
  let x := 1 / (2 * D * ‖z‖)
  let N := ⌊x⌋₊
  have hx : 2 ≤ x := by
    unfold x
    rw [le_div_iff₀ (by positivity)]
    linarith [(lt_div_iff₀ (by positivity : 0 < 4 * D)).mp hsmall]
  have hu : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hd : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hn : 1 ≤ N := by exact_mod_cast (show (1 : ℝ) ≤ N by linarith)
  have hf : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
  have hb : D * N * ‖z‖ ≤ 2⁻¹ := by
    unfold x at hu
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * D * ‖z‖)).mp hu]
  refine (h N hn z hz hp hzr).trans ?_
  calc
    _ ≤ C * D ^ N * (N : ℝ) ^ N * ‖z‖ ^ N := by gcongr
    _ = C * (D * N * ‖z‖) ^ N := by simp only [mul_pow]; ring
    _ ≤ C * (2⁻¹ : ℝ) ^ N := by gcongr
    _ = C * Real.exp (N * (-Real.log 2)) := by
      rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
    _ ≤ C * Real.exp (-(Real.log 2 / (4 * D)) / ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      rw [Real.exp_le_exp]
      calc
        _ ≤ x / 2 * (-Real.log 2) :=
          mul_le_mul_of_nonpos_right (by linarith) (by linarith)
        _ = _ := by unfold x; field_simp; norm_num

theorem gevreyDifference (S T : Set ℂ) (F G : ℂ → ℂ) (a : ℕ → ℂ)
    (hF : UniformGevreyOne S F a) (hG : UniformGevreyOne T G a) :
    Decays (S ∩ T) (fun z => F z - G z) := by
  obtain ⟨C,D,r,hC,hD,hr,f⟩ := hF
  obtain ⟨A,B,s,hA,hB,hs,g⟩ := hG
  have H : Bound (S ∩ T) (fun z => F z - G z) (fun _ => 0)
      (C + A) (max D B) (min r s) := by
    intro N hN z hz hp hzrs
    obtain ⟨hzr,hzs⟩ := lt_min_iff.mp hzrs
    simp only [zero_mul, Finset.sum_const_zero, sub_zero]
    let P := ∑ i ∈ Finset.range N, a i * z ^ i
    rw [← sub_sub_sub_cancel_right (F z) (G z) P]
    refine (norm_sub_le _ _).trans ((add_le_add (f N hN z hz.1 hp hzr)
      (g N hN z hz.2 hp hzs)).trans ?_)
    simp only [add_mul]
    gcongr <;> simp
  simpa using gevreyTruncate _ _ _ _ _ _ (add_pos hC hA) (lt_max_of_lt_left hD)
    (lt_min hr hs) H

private lemma expNegBound (x : ℝ) (hx : 0 < x) (N : ℕ) :
    Real.exp (-x) ≤ (N.factorial : ℝ) / x ^ N := by
  rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hx N)]
  have hh := (div_le_iff₀ (by positivity : 0 < (N.factorial : ℝ))).mp
    (Real.pow_div_factorial_le_exp x hx.le N)
  linarith

theorem gevreyExp (γ : ℝ) (hγ : 0 ≤ γ) (hπ : γ < Real.pi / 2) :
    0 < 1 / Real.cos γ ∧
    Bound {z | |Complex.arg z| ≤ γ} (fun z => Complex.exp (-1 / z))
      (fun _ => 0) 1 (1 / Real.cos γ) 1 ∧
    UniformGevreyOne {z | |Complex.arg z| ≤ γ}
      (fun z => Complex.exp (-1 / z)) (fun _ => 0) := by
  have hc := Real.cos_pos_of_mem_Ioo (x := γ) ⟨by linarith [Real.pi_pos], hπ⟩
  have hd : 0 < 1 / Real.cos γ := by positivity
  refine ⟨hd, ?_⟩
  suffices H : Bound {z | |Complex.arg z| ≤ γ} (fun z => Complex.exp (-1 / z))
      (fun _ => 0) 1 (1 / Real.cos γ) 1 from
    ⟨H, 1, _, 1, one_pos, hd, one_pos, H⟩
  intro N _ z hz hp _
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z.arg)
    (show γ ≤ Real.pi by linarith [Real.pi_pos]) hz
  rw [Real.cos_abs, Complex.cos_arg (norm_pos_iff.mp hp)] at hcos
  simp only [zero_mul, Finset.sum_const_zero, sub_zero, one_mul, neg_div,
    one_div, Complex.norm_exp, Complex.neg_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
  calc
    _ ≤ Real.exp (-(Real.cos γ / ‖z‖)) := by
      rw [Real.exp_le_exp, neg_le_neg_iff, sq, ← div_div]
      exact div_le_div_of_nonneg_right hcos hp.le
    _ ≤ _ := (expNegBound _ (div_pos hc hp) N).trans (by
      rw [div_pow, inv_pow]
      exact le_of_eq (by field_simp))
end JointExpansions.AN15
