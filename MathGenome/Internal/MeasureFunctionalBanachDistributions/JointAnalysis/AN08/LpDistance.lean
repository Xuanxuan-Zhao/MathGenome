import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_DEF
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.HilbertSigns
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Algebra.Order.BigOperators.Expect

open scoped ENNReal BigOperators
open WithLp
noncomputable section
namespace JointAnalysis.AN08.BM
open SignLaw
variable {n : ℕ} [NeZero n] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
private abbrev V (p : ℝ≥0∞) (n : ℕ) := PiLp p (fun _ : Fin n => ℝ)

omit [NeZero n] in
private lemma powers (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) {r : ℝ} (hr : 1 ≤ r)
    (s : Finset (Fin n)) : ∑ i ∈ s, a i ^ r ≤ (∑ i ∈ s, a i) ^ r := by
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (show r ≠ 0 by linarith)]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans
      (Real.add_rpow_le_rpow_add (ha i) (Finset.sum_nonneg fun j _ => ha j) hr)

private lemma compareNorm (h : p ≤ q) (x : V p n) (y : V q n)
    (e : ∀ i, x i = y i) :
    ‖y‖ ≤ ‖x‖ ∧ ‖x‖ ≤ (n : ℝ) ^ (1 / p.toReal - 1 / q.toReal) * ‖y‖ := by
  by_cases hp : p = ∞
  · subst p
    have := top_unique h
    subst q
    have : x = y := by ext i; exact e i
    simp [this]
  have a := p.toReal_pos_iff_ne_top.mpr hp
  by_cases hq : q = ∞
  · subst q
    constructor
    · rw [PiLp.norm_eq_ciSup]
      exact ciSup_le fun i => (e i ▸ PiLp.norm_apply_le x i : ‖y i‖ ≤ ‖x‖)
    · simp only [ENNReal.toReal_top, div_zero, sub_zero]
      rw [PiLp.norm_eq_sum a]
      calc
        _ ≤ (∑ _i : Fin n, ‖y‖ ^ p.toReal) ^ (1 / p.toReal) := by
          apply Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) _ (by positivity)
          apply Finset.sum_le_sum
          intro i _
          rw [e]
          exact Real.rpow_le_rpow (norm_nonneg _) (PiLp.norm_apply_le y i) a.le
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Real.mul_rpow (by positivity) (by positivity), one_div,
            Real.rpow_rpow_inv (norm_nonneg _) a.ne']
  have b := q.toReal_pos_iff_ne_top.mpr hq
  have hr : 1 ≤ q.toReal / p.toReal := (one_le_div a).mpr (ENNReal.toReal_mono hq h)
  let f := fun i => ‖x i‖ ^ p.toReal
  have hf (i) : 0 ≤ f i := by unfold f; positivity
  have hx : ‖x‖ ^ q.toReal = (∑ i, f i) ^ (q.toReal / p.toReal) := by
    rw [PiLp.norm_eq_sum a, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)]
    rw [show 1 / p.toReal * q.toReal = q.toReal / p.toReal by ring]
  have hy : ‖y‖ ^ q.toReal = ∑ i, f i ^ (q.toReal / p.toReal) := by
    rw [PiLp.norm_eq_sum b, one_div, Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (norm_nonneg _) _) b.ne']
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    rw [e, ← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ a.ne']
  constructor
  · rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) b, hx, hy]
    exact powers f hf hr _
  · rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) b, hx,
      Real.mul_rpow (by positivity) (norm_nonneg _), hy, ← Real.rpow_mul (by positivity),
      show (1 / p.toReal - 1 / q.toReal) * q.toReal = q.toReal / p.toReal - 1 by
        field_simp]
    simpa using Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg Finset.univ
      (f := f) hr (fun i _ => hf i)

private def ident (p q : ℝ≥0∞) (n : ℕ) : V p n ≃L[ℝ] V q n :=
  (PiLp.continuousLinearEquiv p ℝ _).trans (PiLp.continuousLinearEquiv q ℝ _).symm

private lemma upper (h : p ≤ q) :
    ‖(ident p q n).toContinuousLinearMap‖ * ‖(ident q p n).toContinuousLinearMap‖ ≤
      (n : ℝ) ^ |1 / p.toReal - 1 / q.toReal| := by
  have h₁ : ‖(ident p q n).toContinuousLinearMap‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact (compareNorm h x (ident p q n x) (fun _ => rfl)).1
  have h₂ : ‖(ident q p n).toContinuousLinearMap‖ ≤
      (n : ℝ) ^ (1 / p.toReal - 1 / q.toReal) := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    exact (compareNorm h (ident q p n x) x (fun _ => rfl)).2
  have hn : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans
    (h₂.trans (Real.rpow_le_rpow_of_exponent_le hn (le_abs_self _)))

private def axis (p : ℝ≥0∞) (i : Fin n) : V p n := PiLp.single p i 1

private lemma signNorm (ω : Fin n → Bool) :
    ‖signSum (axis p) ω‖ = (n : ℝ) ^ (1 / p.toReal) := by
  have he (j : Fin n) : ‖signSum (axis p) ω j‖ = ‖(1 : ℝ)‖ := by
    simp [signSum, axis, ofLp_sum, Pi.single_apply]
    simp [sign, apply_ite]
  have hc := PiLp.norm_toLp_const' (ι := Fin n) (p := p) (1 : ℝ)
  simp only [Fintype.card_fin, NNReal.coe_natCast, ENNReal.toReal_div,
    ENNReal.toReal_one, norm_one, mul_one] at hc
  rw [← hc]
  by_cases h : p = ∞
  · subst p
    simp only [PiLp.norm_eq_ciSup, he, Function.const_apply]
  · simp only [PiLp.norm_eq_sum (p.toReal_pos_iff_ne_top.mpr h), he,
      Function.const_apply]

private lemma lower (T : V p n ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    (n : ℝ) ^ |1 / p.toReal - 1 / 2| ≤
      ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ := by
  let A := ‖T.toContinuousLinearMap‖
  let B := ‖T.symm.toContinuousLinearMap‖
  let R := (n : ℝ) ^ (1 / p.toReal)
  let S := (n : ℝ) ^ (1 / 2 : ℝ)
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hR : 0 < R := by unfold R; positivity
  have hS : 0 < S := by unfold S; positivity
  have hs : S ^ 2 = (n : ℝ) := by
    unfold S
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hn.le]
  have ha : 0 ≤ A := norm_nonneg _
  have hb : 0 ≤ B := norm_nonneg _
  have up (x : V p n) : ‖T x‖ ^ 2 ≤ (A * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (T.toContinuousLinearMap.le_opNorm x) _
  have dn (x : V p n) : ‖x‖ ^ 2 ≤ B ^ 2 * ‖T x‖ ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have h : ‖T.symm (T x)‖ ≤ B * ‖T x‖ := T.symm.toContinuousLinearMap.le_opNorm _
    rwa [T.symm_apply_apply] at h
  let f := fun i : Fin n => T (axis p i)
  have he (ω : Fin n → Bool) : signSum f ω = T (signSum (axis p) ω) := by
    simp [signSum, f, map_sum]
  have hi := Rademacher.expectation_norm_signSum_sq f
  unfold expectation at hi
  have ax (i : Fin n) : ‖axis p i‖ = 1 := by
    unfold axis
    rw [PiLp.norm_single, norm_one]
  have h₁ : R ≤ A * B * S := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      R ^ 2 ≤ 𝔼 ω, B ^ 2 * ‖signSum f ω‖ ^ 2 := by
        apply Finset.le_expect Finset.univ_nonempty
        intro ω _
        rw [he]
        simpa only [signNorm, R] using dn (signSum (axis p) ω)
      _ = B ^ 2 * ∑ i, ‖f i‖ ^ 2 := by rw [← Finset.mul_expect, hi]
      _ ≤ B ^ 2 * ∑ _i : Fin n, A ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply Finset.sum_le_sum
        intro i _
        simpa only [ax, mul_one, f] using up (axis p i)
      _ = (A * B * S) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, hs]
        ring
  have h₂ : S ≤ A * B * R := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      S ^ 2 = ∑ _i : Fin n, (1 : ℝ) ^ 2 := by simp [hs]
      _ ≤ ∑ i, B ^ 2 * ‖f i‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        simpa only [ax, f] using dn (axis p i)
      _ = B ^ 2 * 𝔼 ω, ‖signSum f ω‖ ^ 2 := by rw [← Finset.mul_sum, hi]
      _ ≤ B ^ 2 * (A * R) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        apply Finset.expect_le Finset.univ_nonempty
        intro ω _
        rw [he]
        simpa only [signNorm, R] using up (signSum (axis p) ω)
      _ = (A * B * R) ^ 2 := by ring
  rcases le_total (1 / 2 : ℝ) (1 / p.toReal) with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), Real.rpow_sub hn]
    exact (div_le_iff₀ hS).mpr h₁
  · rw [abs_of_nonpos (sub_nonpos.mpr h), neg_sub, Real.rpow_sub hn]
    exact (div_le_iff₀ hR).mpr h₂

theorem lpDistance (n : ℕ) [NeZero n] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    distance ℝ (PiLp p (fun _ : Fin n => ℝ)) (EuclideanSpace ℝ (Fin n)) =
      (n : ℝ) ^ |1 / p.toReal - 1 / 2| := by
  unfold distance
  have lb : ∀ T : V p n ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (n : ℝ) ^ |1 / p.toReal - 1 / 2| ≤
        ‖T.toContinuousLinearMap‖ * ‖T.symm.toContinuousLinearMap‖ := lower
  apply le_antisymm
  · refine (csInf_le ⟨_, Set.forall_mem_range.mpr lb⟩
      (Set.mem_range_self (f := _) (ident p 2 n))).trans ?_
    change ‖(ident p 2 n).toContinuousLinearMap‖ * ‖(ident 2 p n).toContinuousLinearMap‖ ≤ _
    rcases le_total p 2 with h|h
    · simpa using upper (n := n) h
    · rw [mul_comm, abs_sub_comm]
      simpa using upper (n := n) h
  · exact le_csInf ⟨_, Set.mem_range_self (ident p 2 n)⟩ (Set.forall_mem_range.mpr lb)

end JointAnalysis.AN08.BM
