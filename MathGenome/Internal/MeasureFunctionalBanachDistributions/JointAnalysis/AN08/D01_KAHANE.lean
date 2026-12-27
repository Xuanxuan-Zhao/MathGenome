import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.NoiseProduct
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.MeanInequalitiesPow

noncomputable section
namespace JointAnalysis.AN08.D01_KAHANE
open SignLaw NoisePair NoiseProduct
universe u
variable {N : ℕ} {E : Type u} [NormedAddCommGroup E]

theorem moment_mono (Z : (Fin N → Bool) → E) {q r : ℝ} (hq : 0 < q) (hqr : q ≤ r) :
    moment q Z ≤ moment r Z := by
  have hr := hq.trans_le hqr
  let w := fun _ : Fin N → Bool => ((2 : ℝ)^N)⁻¹
  have hw : ∑ i, w i = 1 := by
    simp [w]
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ w
    (fun i => ‖Z i‖ ^ q) (fun i _ => by unfold w; positivity) hw
    (fun i _ => by positivity) ((one_le_div hq).mpr hqr)
  have he : q * (r / q) = r := by field_simp
  simp only [← Real.rpow_mul (norm_nonneg _), he, w, ← Finset.sum_div,
    ← div_eq_inv_mul, ← expectation_eq] at h
  have hn : 0 ≤ expectation (fun i => ‖Z i‖ ^ q) :=
    Finset.expect_nonneg fun i _ => by positivity
  have t := Real.rpow_le_rpow (Real.rpow_nonneg hn _) h (show 0 ≤ 1/r by positivity)
  rw [← Real.rpow_mul hn, show r/q * (1/r) = 1/q by field_simp] at t
  exact t

variable [NormedSpace ℝ E]

private theorem rho_pos (m : ℕ) (hm : 1 ≤ m) : 0 < rho m := by
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by linarith : 0 < 2*(m : ℝ)-1))

theorem noise_bound (m : ℕ) (hm : 1 ≤ m) (x : Fin N → E) (a : Fin N → Bool) :
    rho m * ‖signSum x a‖ ≤ operator m (fun b => ‖signSum x b‖) a := by
  have he : (∑ b, weight m a b • signSum x b) = rho m • signSum x a := by
    simp only [signSum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_smul, ← eigen m hm i a]
    rfl
  rw [← Real.norm_of_nonneg (rho_pos m hm).le, ← norm_smul, ← he]
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl ?_)
  intro b _
  rw [norm_smul, Real.norm_of_nonneg (weight_nonneg m hm a b)]

theorem even_bound (m : ℕ) (hm : 1 ≤ m) (x : Fin N → E) :
    moment ((2*m : ℕ) : ℝ) (signSum x) ≤ (rho m)⁻¹ * moment 2 (signSum x) := by
  let r : ℝ := ((2*m : ℕ) : ℝ)
  have hr : 0 < r := by unfold r; positivity
  have hp := rho_pos m hm
  let Z := signSum x
  let f := fun b => ‖Z b‖
  have h : expectation (fun b => (rho m * ‖Z b‖)^r) ≤
      expectation (fun b => ‖operator m f b‖^r) := by
    apply Finset.expect_le_expect
    intro b _
    exact Real.rpow_le_rpow (by positivity)
      ((noise_bound m hm x b).trans (Real.le_norm_self _)) hr.le
  have hn : 0 ≤ expectation (fun b => ‖Z b‖^r) :=
    Finset.expect_nonneg fun i _ => by positivity
  simp only [Real.mul_rpow hp.le (norm_nonneg _), expectation, ← Finset.mul_expect] at h
  have ht := Real.rpow_le_rpow (mul_nonneg (Real.rpow_nonneg hp.le r) hn) h
    (show 0 ≤ 1/r by positivity)
  rw [Real.mul_rpow (Real.rpow_nonneg hp.le r) hn, one_div, Real.rpow_rpow_inv hp.le hr.ne'] at ht
  rw [← one_div] at ht
  apply (le_inv_mul_iff₀ hp).mpr
  refine ht.trans ((NoiseProduct.contraction m hm f).trans_eq ?_)
  simp [moment, f, Z]

omit [NormedSpace ℝ E] in
private theorem moment_four (Z : (Fin N → Bool) → E) :
    moment (↑(2*2 : ℕ)) Z ^ 4 = expectation (fun i => ‖Z i‖ ^ 4) := by
  have h : 0 ≤ expectation (fun i => ‖Z i‖ ^ 4) :=
    Finset.expect_nonneg fun i _ => by positivity
  simp only [moment, Real.rpow_natCast, one_div]
  exact Real.rpow_inv_natCast_pow h (by decide : (4 : ℕ) ≠ 0)

omit [NormedSpace ℝ E] in
private theorem moment_two (Z : (Fin N → Bool) → E) :
    moment 2 Z ^ 2 = expectation (fun i => ‖Z i‖ ^ 2) := by
  have h : 0 ≤ expectation (fun i => ‖Z i‖ ^ 2) :=
    Finset.expect_nonneg fun i _ => by positivity
  simp only [moment, Real.rpow_two, ← Real.sqrt_eq_rpow, Real.sq_sqrt h]

theorem fourth_bound (x : Fin N → E) :
    expectation (fun i => ‖signSum x i‖ ^ 4) ≤ 9 * moment 2 (signSum x) ^ 4 := by
  rw [← moment_four]
  have h : 0 ≤ moment (↑(2*2 : ℕ)) (signSum x) := by
    unfold moment expectation
    positivity
  refine (pow_le_pow_left₀ h (even_bound 2 (by decide) x) 4).trans_eq ?_
  rw [mul_pow, rho, Specs.JointAnalysis.AN08.NoisePair.rho, inv_inv,
    show (4 : ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt (by norm_num)]
  norm_num

theorem lower_bound (x : Fin N → E) {p : ℝ} (hp : 0 < p) :
    ((1/36 : ℝ) ^ (1/p) / Real.sqrt 2) * moment 2 (signSum x) ≤
      moment p (signSum x) := by
  let Z := signSum x
  let R := moment 2 Z
  have hR : 0 ≤ R := by unfold R moment expectation; positivity
  have hn : 0 ≤ moment p Z := by unfold moment expectation; positivity
  change _ * R ≤ moment p Z
  rcases hR.eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact hn
  let t := R / Real.sqrt 2
  have ht : 0 ≤ t := by unfold t; positivity
  have ht2 : t^2 = R^2 / 2 := by
    unfold t
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  let d := fun i => if t ≤ ‖Z i‖ then (1 : ℝ) else 0
  have hd : 0 ≤ expectation d := by
    apply Finset.expect_nonneg
    intro i _
    unfold d
    split <;> norm_num
  have hl : R^2 / 2 ≤ expectation (fun i => ‖Z i‖^2 * d i) := by
    have ha : expectation (fun i => ‖Z i‖^2) ≤
        expectation (fun i => t^2 + ‖Z i‖^2 * d i) := by
      apply Finset.expect_le_expect
      intro i _
      unfold d
      split
      · rw [mul_one]; exact le_add_of_nonneg_left (sq_nonneg _)
      · next hi =>
          rw [mul_zero, add_zero]
          exact pow_le_pow_left₀ (norm_nonneg _) (le_of_not_ge hi) _
    rw [← moment_two Z] at ha
    unfold expectation at ha ⊢
    rw [Finset.expect_add_distrib, Fintype.expect_const, ht2] at ha
    change R^2 ≤ _ at ha
    linarith
  have hc := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖Z i‖^2) d
  have hds : ∀ i, d i ^ 2 = d i := by
    intro i
    unfold d
    split <;> norm_num
  simp only [hds, ← pow_mul, show 2*2 = (4 : ℕ) by decide] at hc
  have hprob : 1/36 ≤ expectation d := by
    have hu : (R^2 / 2)^2 ≤ 9 * R^4 * expectation d :=
      (pow_le_pow_left₀ (by positivity) hl 2).trans
        (hc.trans (mul_le_mul_of_nonneg_right (fourth_bound x) hd))
    apply le_of_mul_le_mul_left _ (show 0 < R^4 by positivity)
    linarith
  have ha : (1/36) * t^p ≤ expectation (fun i => ‖Z i‖^p) := by
    refine (mul_le_mul_of_nonneg_right hprob (Real.rpow_nonneg ht p)).trans ?_
    unfold expectation
    rw [Finset.expect_mul]
    apply Finset.expect_le_expect
    intro i _
    unfold d
    split
    · next hi => rw [one_mul]; exact Real.rpow_le_rpow ht hi hp.le
    · rw [zero_mul]; positivity
  refine le_trans ?_ (Real.rpow_le_rpow (by positivity) ha (show 0 ≤ 1/p by positivity))
  rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht _), one_div p,
    Real.rpow_rpow_inv ht hp.ne']
  unfold t
  apply le_of_eq; ring

theorem kahane (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (N : ℕ) (x : Fin N → E), moment q (signSum x) ≤ K * moment p (signSum x) := by
  obtain ⟨m, hm⟩ := exists_nat_gt q
  have hm' : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (by
    intro he
    rw [he, Nat.cast_zero] at hm
    exact lt_asymm hq hm)
  have hq' : q ≤ ((2*m : ℕ) : ℝ) := by push_cast; linarith
  let c := (1/36 : ℝ) ^ (1/p) / Real.sqrt 2
  have hc : 0 < c := by unfold c; positivity
  have hr := rho_pos m hm'
  refine ⟨(rho m)⁻¹ * c⁻¹, by positivity, ?_⟩
  intro F _ _ n x
  rw [mul_assoc]
  exact (moment_mono _ hq hq').trans ((even_bound m hm' x).trans
    (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hc).mpr (lower_bound x hp))
      (inv_pos.mpr hr).le))

end JointAnalysis.AN08.D01_KAHANE
