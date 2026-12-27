import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_TYPE_DEF
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_KHINTCHINE
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SignSquare
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace JointAnalysis.AN08.SignSquare
open Rademacher SignLaw
universe u
variable {α : Type u} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} {N : ℕ}

def square (x : Fin N → Lp ℝ p μ) (t : α) : ℝ :=
  Real.sqrt (∑ i, (x i t)^2)

variable {ι : Type} [Fintype ι]

private theorem memRoot {f : ι → α → ℝ} (hf : ∀ i, MemLp (f i) p μ) :
    MemLp (fun t => Real.sqrt (∑ i, f i t ^ 2)) p μ := by
  let F : α → PiLp 2 (fun _ : ι => ℝ) := fun t => WithLp.toLp 2 (fun i => f i t)
  have h : MemLp F p μ := memLp_piLp_iff.mpr hf
  simpa [PiLp.norm_eq_of_L2, Real.norm_eq_abs, F] using h.norm

variable [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
theorem mem_square (x : Fin N → Lp ℝ p μ) : MemLp (square x) p μ :=
  memRoot (f := fun i => ⇑(x i)) fun i => Lp.memLp (x i)

private def Z (x : Fin N → Lp ℝ p μ) (w : Fin N → Bool) (t : α) :=
  signSum (fun i => x i t) w

private theorem Z_ae (x : Fin N → Lp ℝ p μ) (w : Fin N → Bool) :
    ⇑(signSum x w) =ᵐ[μ] Z x w := by
  refine (Lp.coeFn_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (sign i w) (x i))] with t ht
  simp only [Z, signSum, Finset.sum_apply, ht, Pi.smul_apply]

private theorem Z_mem (x : Fin N → Lp ℝ p μ) (w : Fin N → Bool) :
    MemLp (Z x w) p μ := (Lp.memLp _).ae_eq (Z_ae x w)

private theorem Z_norm (x : Fin N → Lp ℝ p μ) (w : Fin N → Bool) :
    lpNorm (Z x w) p μ = ‖signSum x w‖ := by
  rw [← toReal_eLpNorm, ← eLpNorm_congr_ae (Z_ae x w), Lp.norm_def]

private theorem lower (x : Fin N → Lp ℝ p μ) {A : ℝ} (hA : 0 < A)
    (ha : ∀ (n : ℕ) (a : Fin n → ℝ), A * Real.sqrt (∑ i, a i ^ 2) ≤ moment 1 (signSum a)) :
    A * lpNorm (square x) p μ ≤ quadraticMean x := by
  refine le_trans ?_ (D01_KAHANE.moment_mono (signSum x) (q := 1) (by norm_num) (by norm_num : (1:ℝ) ≤ 2))
  simp only [moment, Real.rpow_one, div_one, expectation_eq]
  let f : (Fin N → Bool) → α → ℝ := fun w t => ‖Z x w t‖
  have hf : ∀ w ∈ Finset.univ, MemLp (f w) p μ := fun w _ => (Z_mem x w).norm
  rw [le_div_iff₀ (by positivity), mul_comm, ← mul_assoc]
  calc
    _ = lpNorm (((2:ℝ)^N * A) • square x) p μ := by
      rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (by positivity)]
    _ ≤ lpNorm (∑ w, f w) p μ := by
      apply lpNorm_mono_real (memLp_finsetSum' _ hf)
      intro t
      have h := ha N (fun i => x i t)
      simp only [moment, Real.rpow_one, div_one, expectation_eq] at h
      rw [Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg (by unfold square; positivity),
        Finset.sum_apply, mul_assoc, mul_comm]
      exact (le_div_iff₀ (by positivity)).mp h
    _ ≤ _ := by
      refine (lpNorm_sum_le hf Fact.out).trans ?_
      apply Finset.sum_le_sum
      intro w _
      exact le_of_eq ((lpNorm_norm (Z_mem x w).aestronglyMeasurable p).trans (Z_norm x w))

private theorem lpPow (hp : p ≠ ∞) {f : α → ℝ} (hf : MemLp f p μ) :
    lpNorm f p μ ^ p.toReal = ∫ t, ‖f t‖ ^ p.toReal ∂μ := by
  have hr := (p.toReal_pos_iff_ne_top).mpr hp
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact ne_of_gt (zero_lt_one.trans_le Fact.out))
    hp hf.aestronglyMeasurable, Real.rpow_inv_rpow _ hr.ne']
  exact integral_nonneg fun t => by positivity

private theorem powerNorm {r : ℝ} (hr : 0 < r) (g : ι → ℝ) :
    ‖(WithLp.toLp (ENNReal.ofReal (2/r)) (fun i => ‖g i‖ ^ r) :
      PiLp (ENNReal.ofReal (2/r)) (fun _ : ι => ℝ))‖ =
      Real.sqrt (∑ i, g i ^ 2) ^ r := by
  have he : (ENNReal.ofReal (2/r)).toReal = 2/r := ENNReal.toReal_ofReal (by positivity)
  rw [PiLp.norm_eq_sum (by rw [he]; positivity), he, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), show (1:ℝ) / 2 * r = 1 / (2/r) by field_simp]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖‖g i‖ ^ r‖ ^ (2/r) = _
  rw [Real.norm_of_nonneg (by positivity), ← Real.rpow_mul (norm_nonneg _),
    show r * (2/r) = 2 by field_simp, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem mixed (hp : p ≠ ∞) (h2 : p ≤ 2)
    (f : ι → α → ℝ) (hf : ∀ i, MemLp (f i) p μ) :
    Real.sqrt (∑ i, lpNorm (f i) p μ ^ 2) ≤
      lpNorm (fun t => Real.sqrt (∑ i, f i t ^ 2)) p μ := by
  have hr := p.toReal_pos_iff_ne_top.mpr hp
  have hr2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) h2
  let q := ENNReal.ofReal (2/p.toReal)
  have : Fact (1 ≤ q) := ⟨ENNReal.one_le_ofReal.mpr ((one_le_div hr).mpr hr2)⟩
  let F : α → PiLp q (fun _ : ι => ℝ) :=
    fun t => WithLp.toLp q (fun i => ‖f i t‖ ^ p.toReal)
  have hi : ∀ i, Integrable (fun t => F t i) μ := fun i =>
    (hf i).integrable_norm_rpow (ne_of_gt (zero_lt_one.trans_le Fact.out)) hp
  have he : (∫ t, F t ∂μ) = WithLp.toLp q (fun i => ‖lpNorm (f i) p μ‖ ^ p.toReal) := by
    ext i
    rw [eval_integral_piLp hi]
    change _ = ‖lpNorm (f i) p μ‖ ^ p.toReal
    rw [Real.norm_of_nonneg lpNorm_nonneg, lpPow hp (hf i)]
  apply (Real.rpow_le_rpow_iff (Real.sqrt_nonneg _) lpNorm_nonneg hr).mp
  rw [lpPow hp (memRoot hf), ← powerNorm hr (fun i => lpNorm (f i) p μ), ← he]
  refine (norm_integral_le_integral_norm F).trans (le_of_eq ?_)
  apply integral_congr_ae
  filter_upwards with t
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact powerNorm hr (fun i => f i t)

private theorem point_bound {r : ℝ} (hr : 0 < r) (h2 : r ≤ 2)
    (a : Fin N → ℝ) (s : Finset (Fin N)) :
    Real.sqrt (∑ i ∈ s, a i ^ 2) ^ r ≤ ∑ i ∈ s, ‖a i‖ ^ r := by
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul (show 0 ≤ ∑ i ∈ s, a i ^ 2 by positivity)]
  have h : 0 < (1:ℝ)/2 * r := by positivity
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, le_refl, Real.zero_rpow h.ne']
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (Real.rpow_add_le_add_rpow (sq_nonneg _) (by positivity) h.le (by linarith)).trans
      (add_le_add (le_of_eq ?_) ih)
    rw [Real.rpow_mul (sq_nonneg _), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs, Real.norm_eq_abs]

private theorem upper (hp : p ≠ ∞) (h2 : p ≤ 2) (x : Fin N → Lp ℝ p μ) :
    lpNorm (square x) p μ ≤ listNorm p.toReal x := by
  have hr := p.toReal_pos_iff_ne_top.mpr hp
  have hr2 : p.toReal ≤ 2 := by simpa using ENNReal.toReal_mono (by norm_num) h2
  have h0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le Fact.out)
  let f := fun i t => ‖x i t‖ ^ p.toReal
  have hi : ∀ i ∈ Finset.univ, Integrable (f i) μ := fun i _ =>
    (Lp.memLp (x i)).integrable_norm_rpow h0 hp
  apply (Real.rpow_le_rpow_iff lpNorm_nonneg (by unfold listNorm; positivity) hr).mp
  rw [lpPow hp (mem_square x), listNorm, one_div, Real.rpow_inv_rpow (by positivity) hr.ne']
  calc
    _ ≤ ∫ t, ∑ i, f i t ∂μ := by
      apply integral_mono ((mem_square x).integrable_norm_rpow h0 hp) (integrable_finsetSum _ hi)
      intro t
      simp only [square, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact point_bound hr hr2 (fun i => x i t) _
    _ = _ := by
      rw [integral_finsetSum _ hi]
      apply Finset.sum_congr rfl
      intro i _
      rw [Lp.norm_def, toReal_eLpNorm, lpPow hp (Lp.memLp (x i))]

private theorem two_formula {E : Type*} [NormedAddCommGroup E] (g : (Fin N → Bool) → E) :
    moment 2 g = Real.sqrt (∑ w, ‖g w‖ ^ 2) / Real.sqrt (2 ^ N) := by
  simp only [moment, expectation_eq, Real.rpow_two, ← Real.sqrt_eq_rpow,
    Real.sqrt_div (by positivity : 0 ≤ ∑ w, ‖g w‖ ^ 2)]

private theorem sign_upper (hp : p ≠ ∞) (h2 : p ≤ 2) (x : Fin N → Lp ℝ p μ) :
    quadraticMean x ≤ lpNorm (square x) p μ := by
  have hm := mixed hp h2 (Z x) (Z_mem x)
  simp_rw [Z_norm] at hm
  have he : (fun t => Real.sqrt (∑ w, Z x w t ^ 2)) =
      Real.sqrt ((2:ℝ)^N) • square x := by
    funext t
    have h := D01_KHINTCHINE.moment_two N (fun i => x i t)
    rw [two_formula, div_eq_iff (by positivity), mul_comm] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  rw [he, lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hm
  rw [quadraticMean, two_formula, div_le_iff₀ (by positivity), mul_comm]
  exact hm

theorem bounds :
  ∃ A : ℝ, 0 < A ∧
    (∀ (N : ℕ) (a : Fin N → ℝ), A * Real.sqrt (∑ i, a i ^ 2) ≤ moment 1 (signSum a)) ∧
    ∀ {α : Type u} [MeasurableSpace α] {μ : Measure α}
      {p : ℝ≥0∞} [Fact (1 ≤ p)], p ≠ ∞ → ∀ {N : ℕ} (x : Fin N → Lp ℝ p μ),
      MemLp (square x) p μ ∧
      A * lpNorm (square x) p μ ≤ quadraticMean x ∧
      (p ≤ 2 → quadraticMean x ≤ lpNorm (square x) p μ ∧
        lpNorm (square x) p μ ≤ listNorm p.toReal x ∧
        listNorm 2 x ≤ lpNorm (square x) p μ) := by

  obtain ⟨A, _, hA, _, h⟩ := D01_KHINTCHINE.khintchine 1 zero_lt_one
  have ha := fun n a => (h n a).1
  refine ⟨A, hA, ha, ?_⟩
  intro α _ μ p _ hp N x
  refine ⟨mem_square x, lower x hA ha, fun h2 => ⟨sign_upper hp h2 x, upper hp h2 x, ?_⟩⟩
  have hm := mixed hp h2 (fun i => ⇑(x i)) (fun i => Lp.memLp (x i))
  simp only [listNorm, Real.rpow_two, ← Real.sqrt_eq_rpow, Lp.norm_def, toReal_eLpNorm]
  exact hm

end JointAnalysis.AN08.SignSquare
