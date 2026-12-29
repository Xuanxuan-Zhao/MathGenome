import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C04_01
import Mathlib.Tactic.Linarith

noncomputable section
namespace JointExpansions.AN19.C04_01

abbrev rapidOn : JointExpansions.AN19.Expected.rapidOnType := @JointExpansions.AN19.rapidOn

abbrev weightedSquareFiniteOn : JointExpansions.AN19.Expected.weightedSquareFiniteOnType := @JointExpansions.AN19.weightedSquareFiniteOn

abbrev smoothRegularAt : JointExpansions.AN19.Expected.smoothRegularAtType := @JointExpansions.AN19.smoothRegularAt

abbrev sobolevRegularAt : JointExpansions.AN19.Expected.sobolevRegularAtType := @JointExpansions.AN19.sobolevRegularAt

abbrev smoothWavefrontSet : JointExpansions.AN19.Expected.smoothWavefrontSetType := @JointExpansions.AN19.smoothWavefrontSet

abbrev sobolevWavefrontSet : JointExpansions.AN19.Expected.sobolevWavefrontSetType := @JointExpansions.AN19.sobolevWavefrontSet

abbrev microlocallySmoothOn : JointExpansions.AN19.Expected.microlocallySmoothOnType := @JointExpansions.AN19.microlocallySmoothOn

abbrev microlocallySobolevOn : JointExpansions.AN19.Expected.microlocallySobolevOnType := @JointExpansions.AN19.microlocallySobolevOn

abbrev symbolConditionAtInfinity : JointExpansions.AN19.Expected.symbolConditionAtInfinityType := @JointExpansions.AN19.symbolConditionAtInfinity

private lemma transfer {x w v K C : ℝ} {N : ℕ} (hx : 0 ≤ x) (hw : 0 ≤ w)
    (hK : 0 ≤ K) (hle : w ≤ v * K) (h : x * v ^ N ≤ C) :
    x * w ^ N ≤ C * K ^ N := by
  calc
    _ ≤ x * (v * K) ^ N := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hle N) hx
    _ = x * v ^ N * K ^ N := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right h (pow_nonneg hK N)

private lemma compareWeights {n : ℕ} (η : E n) {a : ℝ} (ha : 0 < a) :
    1 + ‖η‖ ≤ rho (a • η) * (1 + a⁻¹) ∧
    rho (a • η) ≤ (1 + ‖η‖) * (1 + a) := by
  unfold rho
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  have h₁ : 1 ≤ Real.sqrt (1 + (a * ‖η‖) ^ 2) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (a * ‖η‖)])
  have h₂ : a * ‖η‖ ≤ Real.sqrt (1 + (a * ‖η‖) ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  constructor
  · rw [mul_add, mul_one]
    apply add_le_add h₁
    rw [← div_eq_mul_inv, le_div_iff₀ ha, mul_comm]
    exact h₂
  · refine le_trans (b := 1 + a * ‖η‖) ?_ ?_
    · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg ha.le (norm_nonneg η)]⟩
    · nlinarith [norm_nonneg η]

theorem rapidOn_iff_an11 : Expected.rapidOn_iff_an11 := by
  intro n Ω u χ Γ hΓ
  let a := 2 * Real.pi
  have ha : 0 < a := by unfold a; positivity
  have scale (η : E n) : localizedFourier u χ (a • η) =
      JointAnalysis.AN11.localizedFourier u χ η := by
    change JointAnalysis.AN11.localizedFourier u χ (a⁻¹ • a • η) = _
    rw [inv_smul_smul₀ ha.ne']
  constructor
  · intro h N
    obtain ⟨C, hC⟩ := h N
    refine ⟨C * (1 + a⁻¹) ^ N, fun η hη => ?_⟩
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hb := hC _ (hΓ.2.2 η hη a ha)
    rw [scale] at hb
    exact transfer (norm_nonneg _) (by positivity) (by positivity) (compareWeights η ha).1 hb
  · intro h N
    obtain ⟨C, hC⟩ := h N
    refine ⟨C * (1 + a) ^ N, fun ξ hξ => ?_⟩
    let η := a⁻¹ • ξ
    have hb := hC η (hΓ.2.2 ξ hξ _ (inv_pos.mpr ha))
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)] at hb
    have he : a • η = ξ := smul_inv_smul₀ ha.ne' ξ
    rw [← he, scale]
    exact transfer (norm_nonneg _) (Real.sqrt_nonneg _) (by positivity) (compareWeights η ha).2 hb

theorem notMem_smoothWavefrontSet_iff : Expected.notMem_smoothWavefrontSet_iff := by
  intro n Ω u q hx hξ
  constructor
  · intro h
    by_contra hs
    apply h
    refine ⟨hx, hξ, ?_⟩
    rintro ⟨χ, hχ, Γ, hΓ, hq, hd⟩
    exact hs ⟨χ, hχ, Γ, hΓ, hq, (rapidOn_iff_an11 u χ Γ hΓ).mpr hd⟩
  · rintro ⟨χ, hχ, Γ, hΓ, hq, hd⟩ h
    exact h.2.2 ⟨χ, hχ, Γ, hΓ, hq, (rapidOn_iff_an11 u χ Γ hΓ).mp hd⟩

theorem notMem_sobolevWavefrontSet_iff : Expected.notMem_sobolevWavefrontSet_iff := by
  intro n Ω s u q hx hξ
  simp [JointExpansions.AN19.sobolevWavefrontSet, hx, hξ]

end JointExpansions.AN19.C04_01
