import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CommonColumns
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.BoxCoefficients
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter LocalUniformity.Eisenstein LocalUniformity.Eisenstein.SeparationSpec
open scoped ContDiff Topology BigOperators
open Specs.ComplexShiftLimits.Companion.BoxCoefficients

namespace ComplexShiftLimits.Companion.CommonColumns

open Specs.ComplexShiftLimits.Companion.CommonColumns (window mode growth)

open private cutoff derivBound cutoffMul phase phase_bound smoothCharacter
  rowNorm_scale row_cs from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate
open private summable_weight_product from MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.BoxCoefficients

private lemma mode_eq_phase (a b : ℝ) (r : ℤ) (x : ℝ) :
    mode a b r x = phase ((r : ℝ) / (b - a)) (x - a) := by
  rw [mode, fourier_coe_apply]
  change _ = (Real.fourierChar (inner ℝ ((r : ℝ) / (b - a)) (x - a)) : ℂ)
  rw [Real.fourierChar_apply]
  congr 1
  simp [div_eq_mul_inv]
  ring

private lemma mode_smooth (a b : ℝ) (r : ℤ) : ContDiff ℝ ∞ (mode a b r) := by
  have he : mode a b r = (fun t : ℝ => (Real.fourierChar t : ℂ)) ∘
      (fun x => inner ℝ ((r : ℝ) / (b - a)) (x - a)) := by
    funext x
    exact mode_eq_phase a b r x
  rw [he]
  apply smoothCharacter.comp
  simp only [Real.inner_apply]
  fun_prop

private lemma norm_mode (a b : ℝ) (r : ℤ) (x : ℝ) : ‖mode a b r x‖ = 1 := by
  exact Circle.norm_coe _

private lemma mode_bound (a b : ℝ) (j : ℕ) (r : ℤ) :
    HasCjBound j univ (mode a b r)
      (((2 * Real.pi)^j * (max 1 |(b - a)⁻¹|)^j) * growth j r) := by
  intro x _
  refine ⟨((mode_smooth a b r).of_le (by simp)).contDiffAt, fun k hk => ?_⟩
  have hh := (phase_bound j ((r : ℝ) / (b - a))) (x - a) (mem_univ _)
  have he : mode a b r = phase ((r : ℝ) / (b - a)) ∘ (fun t => t - a) := by
    funext t
    exact mode_eq_phase a b r t
  rw [he]
  change ‖iteratedFDeriv ℝ k (fun t => phase ((r : ℝ) / (b - a)) (t - a)) x‖ ≤ _
  rw [iteratedFDeriv_comp_sub]
  refine (hh.2 k hk).trans ?_
  rw [growth, mul_assoc, ← mul_pow (max 1 |(b - a)⁻¹|)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _))
  rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul]
  have hr : 1 ≤ 1 + |(r : ℝ)| := by linarith [abs_nonneg (r : ℝ)]
  apply max_le
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) hr
  · rw [mul_comm |(r : ℝ)|]
    exact mul_le_mul (le_max_right _ _) (by linarith) (abs_nonneg _)
      (le_trans zero_le_one (le_max_left _ _))

private lemma interior_of_support {a b c d : ℝ} (hac : a < c) (hdb : d < b)
    {K : Kernel} (hS : Function.support K ⊆ Icc c d ×ˢ Icc c d) :
    interiorSupport a b K := by
  let δ := min (c - a) (b - d)
  have hδ : 0 < δ := lt_min (sub_pos.mpr hac) (sub_pos.mpr hdb)
  have hc : a + δ ≤ c := by dsimp [δ]; linarith [min_le_left (c - a) (b - d)]
  have hd : d ≤ b - δ := by dsimp [δ]; linarith [min_le_right (c - a) (b - d)]
  exact ⟨δ, hδ, hS.trans (Set.prod_mono (Icc_subset_Icc hc hd) (Icc_subset_Icc hc hd))⟩

private lemma cutoff_modes_expansion {a b c d : ℝ} (hac : a < c) (hcd : c ≤ d) (hdb : d < b)
    {χ : ℝ → ℂ} (hχ : tsupport χ ⊆ Ioo a b) (hχ1 : ∀ x ∈ Icc c d, χ x = 1)
    (j : ℕ) (K : Kernel) (B : ℝ) (hB : 0 ≤ B)
    (hK : ContDiff ℝ (↑(2 * j + 4 : ℕ)) K)
    (hS : Function.support K ⊆ Icc c d ×ˢ Icc c d) (hbound : derivativeBound a b B j K)
    (x y : ℝ) :
    let term := fun n : Fin 2 → ℤ =>
      coefficientValue a b K n * ((χ x * mode a b (n 0) x) * (χ y * mode a b (n 1) y))
    Summable (fun n => ‖term n‖) ∧ HasSum term (K (x, y)) := by
  dsimp
  have hab : a < b := (hac.trans_le hcd).trans hdb
  obtain ⟨F, _, hnorm, hs, hrecover⟩ :=
    BoxCoefficients.fourier_expansion a b hab j K B hB hK (interior_of_support hac hdb hS) hbound
  constructor
  · simpa only [norm_mul, norm_mode, mul_one, norm_smul, UnitAddTorus.mFourier_norm]
      using hnorm.mul_right (‖χ x‖ * ‖χ y‖)
  · by_cases hz : (x, y) ∈ Icc a b ×ˢ Icc a b
    · let t : Torus := fun i =>
        ((if i = 0 then (x - a) / (b - a) else (y - a) / (b - a) : ℝ) : UnitAddCircle)
      have he (n : Fin 2 → ℤ) : UnitAddTorus.mFourier n t =
          mode a b (n 0) x * mode a b (n 1) y := by
        simp [UnitAddTorus.mFourier, Fin.prod_univ_two, t, mode]
      have hs' : HasSum (fun n => coefficientValue a b K n *
          (mode a b (n 0) x * mode a b (n 1) y)) (K (x, y)) := by
        have hat := (ContinuousMap.evalCLM ℂ t).hasSum hs
        change HasSum (fun n => coefficientValue a b K n * UnitAddTorus.mFourier n t) (F t) at hat
        have hFt : F t = K (x, y) := hrecover (x, y) hz
        simpa only [he, hFt] using hat
      have hc : χ x * χ y * K (x, y) = K (x, y) := by
        by_cases hk : (x, y) ∈ Function.support K
        · obtain ⟨hx, hy⟩ := hS hk
          simp [hχ1 x hx, hχ1 y hy]
        · have hzero : K (x, y) = 0 := Function.notMem_support.mp hk
          simp [hzero]
      rw [← hc]
      convert hs'.mul_left (χ x * χ y) using 1
      ext n
      ring
    · have hzero : K (x, y) = 0 := by
        apply Function.notMem_support.mp
        intro hk
        obtain ⟨hx, hy⟩ := hS hk
        exact hz ⟨Ioo_subset_Icc_self (Icc_subset_Ioo hac hdb hx),
          Ioo_subset_Icc_self (Icc_subset_Ioo hac hdb hy)⟩
      have hcut : χ x = 0 ∨ χ y = 0 := by
        by_cases hx : x ∈ Icc a b
        · right
          exact image_eq_zero_of_notMem_tsupport fun hy => hz ⟨hx, Ioo_subset_Icc_self (hχ hy)⟩
        · left
          exact image_eq_zero_of_notMem_tsupport fun ht => hx (Ioo_subset_Icc_self (hχ ht))
      rcases hcut with hx | hy
      · simp [hx, hzero]
      · simp [hy, hzero]

private lemma cutoff_mode_support {χ : ℝ → ℂ} {a b : ℝ}
    (hχ : tsupport χ ⊆ Ioo a b) (r : ℤ) :
    tsupport (fun t => χ t * mode a b r t) ⊆ Ioo a b := by
  refine (closure_mono (show Function.support (fun t => χ t * mode a b r t) ⊆
    Function.support χ from ?_)).trans hχ
  intro t ht
  contrapose! ht
  simp only [Function.notMem_support] at ht ⊢
  simp [ht]

/-- One smooth cutoff gives exact discrete Fourier expansions for all supported kernels. -/
theorem common_tests : Specs.ComplexShiftLimits.Companion.CommonColumns.commonTests := by
  intro a b c d hac hcd hdb j
  obtain ⟨χ, hχc, hχcompact, hχs, hχ1⟩ := cutoff (window a b c d hac hdb)
  obtain ⟨M, hM, hMb⟩ := derivBound j hχc hχcompact
  let P : ℝ := (2 * Real.pi)^j * (max 1 |(b - a)⁻¹|)^j
  let D : ℝ := 2^j * M * P
  refine ⟨χ, D, by dsimp [D, P]; positivity, hχc, hχs, hχ1, ?_,
    cutoff_modes_expansion hac hcd hdb hχs hχ1 j⟩
  intro r
  refine ⟨hχc.mul (mode_smooth a b r), cutoff_mode_support hχs r, ?_⟩
  intro x _
  have hP : 0 ≤ P * growth j r := by unfold P growth; positivity
  obtain ⟨hgc, hgb⟩ := cutoffMul isOpen_univ hχc (subset_univ _)
    (mode_bound a b j r) hP (zero_le_one.trans hM) hMb
  exact ⟨hgc.contDiffAt, fun k hk => by simpa only [D, P, mul_assoc] using hgb k hk x⟩

private lemma test_row_bound {ι β : Type} {W : Window ℝ} {j : ℕ}
    (rows : Finset ι) (cols : Finset β) (A : ι → β → ℂ) (x : β → ℝ) {L : ℝ}
    (hL : SmoothRows W j rows cols A x L) {f : ℝ → ℂ} {Q : ℝ} (hQ : 0 < Q)
    (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ W.outer) (hfb : HasCjBound j univ f Q) :
    rowNorm rows (columnSum cols A x f) ≤ Q * L := by
  let g : ℝ → ℂ := fun v => ((Q⁻¹ : ℝ) : ℂ) • f v
  have hg : ContDiff ℝ ∞ g := hf.const_smul ((Q⁻¹ : ℝ) : ℂ)
  have hgs : tsupport g ⊆ W.outer := by
    refine (closure_mono (show Function.support g ⊆ Function.support f from ?_)).trans hfs
    intro v hv
    contrapose! hv
    simp only [Function.notMem_support] at hv ⊢
    simp [g, hv]
  have hgb : HasCjBound j univ g 1 := by
    intro v hv
    refine ⟨(hg.of_le (by simp)).contDiffAt, fun k hk => ?_⟩
    have hf' : ContDiffAt ℝ k f v :=
      ((hfb v hv).1.of_le (by exact_mod_cast hk))
    change ‖iteratedFDeriv ℝ k (((Q⁻¹ : ℝ) : ℂ) • f) v‖ ≤ 1
    rw [iteratedFDeriv_const_smul_apply hf', norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hQ.le), ← inv_mul_cancel₀ hQ.ne']
    exact mul_le_mul_of_nonneg_left ((hfb v hv).2 k hk) (inv_nonneg.mpr hQ.le)
  have hsum : columnSum cols A x f = fun h => (Q : ℂ) * columnSum cols A x g h := by
    funext h
    rw [columnSum, columnSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hQc : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
    have hgf : (Q : ℂ) * g (x i) = f (x i) := by
      change (Q : ℂ) * ((↑(Q⁻¹) : ℂ) * f (x i)) = f (x i)
      rw [← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hQc, one_mul]
    rw [mul_left_comm (Q : ℂ), hgf]
  rw [hsum, rowNorm_scale _ _ _ hQ.le]
  exact mul_le_mul_of_nonneg_left (hL.2 g hg hgs hgb) hQ.le

private lemma weight_growth (j : ℕ) (r : ℤ) : weight j r * growth j r = weight 0 r := by
  unfold weight growth
  simp only [zero_add, pow_add (1 + |(r : ℝ)|) j 2]
  have h : 0 < 1 + |(r : ℝ)| := by positivity
  field_simp

/-- The row estimate follows from finite Fourier sums with a summable majorant independent of the row. -/
theorem bilinear : Specs.ComplexShiftLimits.Companion.CommonColumns.bilinear := by
  intro a b c d hac hcd hdb j
  have hab : a < b := (hac.trans_le hcd).trans hdb
  obtain ⟨χ, D, hD, _, _, _, htests, hseries⟩ := common_tests a b c d hac hcd hdb j
  obtain ⟨C, hC, hcoeff⟩ := BoxCoefficients.coefficient_bound a b hab j
  let w := fun n : Fin 2 → ℤ => weight 0 (n 0) * weight 0 (n 1)
  have hw : Summable w := summable_weight_product 0
  have hw₀ (n) : 0 ≤ w n := by unfold w weight; positivity
  refine ⟨C * D^2 * (1 + ∑' n, w n), ?_, ?_⟩
  · have hws : 0 ≤ ∑' n, w n := tsum_nonneg hw₀
    positivity
  intro ι β γ rows cols₁ cols₂ A E x y K B L R hB hK hL hR
  let g := fun (r : ℤ) (t : ℝ) => χ t * mode a b r t
  let S := fun r => columnSum cols₁ A x (g r)
  let T := fun s => columnSum cols₂ E y (g s)
  have hQ (r : ℤ) : 0 < D * growth j r := by unfold growth; positivity
  have hSL (r : ℤ) : rowNorm rows (S r) ≤ D * growth j r * L :=
    test_row_bound rows cols₁ A x hL (hQ r) (htests r).1 (htests r).2.1 (htests r).2.2
  have hTR (s : ℤ) : rowNorm rows (T s) ≤ D * growth j s * R :=
    test_row_bound rows cols₂ E y hR (hQ s) (htests s).1 (htests s).2.1 (htests s).2.2
  let term := fun h (n : Fin 2 → ℤ) => coefficientValue a b (K h) n * S (n 0) h * T (n 1) h
  have ht h (hh : h ∈ rows) : HasSum (term h)
      (∑ i ∈ cols₁, ∑ k ∈ cols₂, A h i * E h k * K h (x i, y k)) := by
    obtain ⟨hkc, hks, hkb⟩ := hK h hh
    have hp i k := (hseries (K h) B hB hkc hks hkb (x i) (y k)).2.mul_left (A h i * E h k)
    convert (hasSum_sum fun i (_ : i ∈ cols₁) =>
      hasSum_sum fun k (_ : k ∈ cols₂) => hp i k) using 1
    ext n
    simp only [term, S, T, columnSum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [g]
    ring
  have hbound (n : Fin 2 → ℤ) : (∑ h ∈ rows, ‖term h n‖) ≤
      (C * D^2 * B * L * R) * w n := by
    let U := C * B * weight j (n 0) * weight j (n 1)
    have hU : 0 ≤ U := by unfold U weight; positivity
    calc
      _ ≤ ∑ h ∈ rows, U * (‖S (n 0) h‖ * ‖T (n 1) h‖) := by
        apply Finset.sum_le_sum
        intro h hh
        obtain ⟨hkc, hks, hkb⟩ := hK h hh
        simp only [term, norm_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (hcoeff (K h) B hB hkc (interior_of_support hac hdb hks) hkb n) (by positivity)
      _ = U * ∑ h ∈ rows, ‖S (n 0) h‖ * ‖T (n 1) h‖ := by rw [Finset.mul_sum]
      _ ≤ U * (rowNorm rows (S (n 0)) * rowNorm rows (T (n 1))) :=
        mul_le_mul_of_nonneg_left (row_cs rows _ _) hU
      _ ≤ U * ((D * growth j (n 0) * L) * (D * growth j (n 1) * R)) := by
        have hLn := hL.1
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hSL _) (hTR _) (Real.sqrt_nonneg _) (mul_nonneg (hQ _).le hLn)) hU
      _ = _ := by
        unfold U w
        rw [← weight_growth j (n 0), ← weight_growth j (n 1)]
        ring
  have hlim : Tendsto (fun s : Finset (Fin 2 → ℤ) => ∑ h ∈ rows, ‖∑ n ∈ s, term h n‖)
      atTop (𝓝 (∑ h ∈ rows, ‖∑ i ∈ cols₁, ∑ k ∈ cols₂, A h i * E h k * K h (x i, y k)‖)) :=
    tendsto_finsetSum _ fun h hh => (ht h hh).norm
  apply le_of_tendsto' hlim
  intro s
  have hLn := hL.1
  have hRn := hR.1
  calc
    _ ≤ ∑ h ∈ rows, ∑ n ∈ s, ‖term h n‖ :=
      Finset.sum_le_sum fun h _ => norm_sum_le _ _
    _ = ∑ n ∈ s, ∑ h ∈ rows, ‖term h n‖ := Finset.sum_comm
    _ ≤ ∑ n ∈ s, (C * D^2 * B * L * R) * w n := Finset.sum_le_sum fun n _ => hbound n
    _ = (C * D^2 * B * L * R) * ∑ n ∈ s, w n := by rw [Finset.mul_sum]
    _ ≤ (C * D^2 * B * L * R) * (1 + ∑' n, w n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hw.sum_le_tsum s fun n _ => hw₀ n).trans (by linarith)
    _ = _ := by ring

end ComplexShiftLimits.Companion.CommonColumns
