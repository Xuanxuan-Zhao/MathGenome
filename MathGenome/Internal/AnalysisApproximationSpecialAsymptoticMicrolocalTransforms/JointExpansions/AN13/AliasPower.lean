import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Aliasing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.AliasPower
import Mathlib.Analysis.PSeries

noncomputable section
namespace JointExpansions.AN13.Periodic
open Specs.JointExpansions.AN13.Periodic (NonzeroFreq energyTerm)

private theorem multipleBound (s : ℝ) (hs : 1 / 2 < s) (a : ℤ → ℂ)
    (ha : Summable (energyTerm s a)) (n : ℕ) (hn : 1 ≤ n) (S : Finset NonzeroFreq) :
    ∑ k ∈ S, ‖a (k.val * (n : ℤ))‖ ≤
      (n : ℝ) ^ (-s) * Real.sqrt (2 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-(2 * s))) *
        Real.sqrt (∑' k, energyTerm s a k) := by
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hnR : 0 < (n : ℝ) := by positivity
  let m : NonzeroFreq → NonzeroFreq := fun k => ⟨k.val * n, mul_ne_zero k.property hn'⟩
  have hm : Function.Injective m := fun _ _ h =>
    Subtype.ext (mul_right_cancel₀ hn' (congrArg Subtype.val h))
  let w (k : ℤ) := |(k : ℝ)| ^ (-(2 * s))
  have hw : Summable w := Real.summable_abs_int_rpow (by linarith)
  have he : Function.Even w := by intro k; simp [w]
  have hw' : ∑' k, w k = 2 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-(2 * s)) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat he hw,
      tsum_pnat_eq_tsum_succ (f := fun j : ℕ => w j)]
    simp only [w, Int.cast_zero, abs_zero, Real.zero_rpow (show -(2 * s) ≠ 0 by linarith),
      zero_add, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _), nsmul_eq_mul, Nat.cast_ofNat]
  have wp (k) : 0 ≤ w k := by unfold w; positivity
  have ep (k) : 0 ≤ energyTerm s a k := by unfold energyTerm; positivity
  have h₁ := hw.sum_le_tsum (S.image Subtype.val) (fun k _ => wp k)
  rw [Finset.sum_image Subtype.val_injective.injOn, hw'] at h₁
  have h₂ := ha.sum_le_tsum (S.image m) (fun k _ => ep k)
  rw [Finset.sum_image hm.injOn] at h₂
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((Real.sum_sqrt_mul_sqrt_le S (fun k => wp k.val) (fun k => ep (m k))).trans
      (mul_le_mul (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (by positivity))
  rw [Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : 0 < |(k.val : ℝ)| := abs_pos.mpr (by exact_mod_cast k.property)
  unfold w energyTerm
  dsimp [m]
  rw [← Real.sqrt_mul (by positivity), Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_pos hnR, Real.mul_rpow hk.le hnR.le, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add hk, neg_add_cancel, Real.rpow_zero, one_mul,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _),
    show 2 * s = s * ((2 : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_mul_natCast hnR.le, Real.sqrt_sq (by positivity),
    ← mul_assoc, ← Real.rpow_add hnR, neg_add_cancel, Real.rpow_zero, one_mul]

theorem aliasPower : Specs.JointExpansions.AN13.Periodic.aliasPowerType := by
  intro s hs a ha
  have h (n : ℕ) (hn : 1 ≤ n) : Summable (fun k : NonzeroFreq => ‖a (k.val * (n : ℤ))‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) (multipleBound s hs a ha n hn)
  have hab : Summable (fun k => ‖a k‖) := by
    apply (summable_subtype_and_compl (s := ({0} : Set ℤ))).mp
    refine ⟨(hasSum_fintype _).summable, ?_⟩
    change Summable (fun k : NonzeroFreq => ‖a k.val‖)
    simpa using h 1 le_rfl
  let g (k : ℤ) (x : Circle) := a k * mode k x
  have hg (k x) : ‖g k x‖ ≤ ‖a k‖ := by
    simp [g]
  let f : C(Circle, ℂ) := ⟨fun x => ∑' k, g k x,
    continuous_tsum (fun k => continuous_const.mul (mode k).continuous) hab hg⟩
  have hf (x) : HasSum (fun k => a k * mode k x) (f x) :=
    (hab.of_norm_bounded (fun k => hg k x)).hasSum
  refine ⟨hab, f, hf, ?_⟩
  intro n hn
  rw [aliasing n hn a f hab hf]
  exact (norm_tsum_le_tsum_norm (h n hn)).trans
    ((h n hn).tsum_le_of_sum_le (multipleBound s hs a ha n hn))

theorem aliasPowerWitness : Specs.JointExpansions.AN13.Periodic.aliasPowerWitnessType := by
  intro s _ n hn c f
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hnR : 0 < (n : ℝ) := by positivity
  have hne : (n : ℤ) ≠ -(n : ℤ) := by omega
  let b : ℂ := (c : ℂ) / 2
  let a (k : ℤ) := (if k = n then b else 0) + (if k = -(n : ℤ) then b else 0)
  have ha : Summable (fun k => ‖a k‖) :=
    ((hasSum_ite_eq (n : ℤ) b).add (hasSum_ite_eq (-(n : ℤ)) b)).summable.norm
  have hf (x) : HasSum (fun k => a k * mode k x) (f x) := by
    have he : f x = b * mode n x + b * mode (-(n : ℤ)) x := by
      change (↑(c * (mode n x).re) : ℂ) = _
      rw [← mul_add, show mode (-(n : ℤ)) x = starRingEnd ℂ (mode n x) from fourier_neg,
        Complex.add_conj]
      unfold b
      push_cast
      ring
    rw [he]
    refine ((hasSum_ite_eq (n : ℤ) (b * mode n x)).add
      (hasSum_ite_eq (-(n : ℤ)) (b * mode (-(n : ℤ)) x))).congr_fun fun k => ?_
    by_cases hk : k = n
    · subst k; simp [a, hne]
    by_cases hj : k = -(n : ℤ)
    · subst k; simp [a, hne.symm]
    simp [a, hk, hj]
  refine ⟨a, ha, hf, ?_, ?_⟩
  · have hb : (n : ℝ) ^ (2 * s) * ‖b‖ ^ 2 = 1 / 2 := by
      have hc : 0 ≤ c := by unfold c; positivity
      rw [show ‖b‖ = c / 2 by simp [b, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hc]]
      unfold c
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num),
        show 2 * s = s * ((2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_mul_natCast hnR.le, Real.rpow_neg hnR.le]
      have hp := Real.rpow_pos_of_pos hnR s
      field_simp
    let p : NonzeroFreq := ⟨n, hn'⟩
    let q : NonzeroFreq := ⟨-(n : ℤ), neg_ne_zero.mpr hn'⟩
    have H := (hasSum_ite_eq p (1 / 2 : ℝ)).add (hasSum_ite_eq q (1 / 2 : ℝ))
    norm_num at H
    refine H.congr_fun fun k => ?_
    simp only [Subtype.ext_iff, p, q, energyTerm, a]
    by_cases hk : k.val = n
    · simp [hk, hne, abs_of_pos hnR, hb]
    by_cases hj : k.val = -(n : ℤ)
    · simp [hj, hne.symm, abs_of_pos hnR, hb]
    simp [hk, hj]
  · rw [aliasing n hn a f ha hf]
    let u : NonzeroFreq := ⟨1, by decide⟩
    let v : NonzeroFreq := ⟨-1, by decide⟩
    have H := (hasSum_ite_eq u b).add (hasSum_ite_eq v b)
    rw [show b + b = (c : ℂ) by unfold b; ring] at H
    apply HasSum.tsum_eq
    refine H.congr_fun fun k => ?_
    have h₁ : k.val * n = (n : ℤ) ↔ k.val = 1 := by
      rw [← mul_left_inj' hn' (a := k.val) (b := 1), one_mul]
    have h₂ : k.val * n = -(n : ℤ) ↔ k.val = -1 := by
      rw [← mul_left_inj' hn' (a := k.val) (b := -1), neg_one_mul]
    simp [a, u, v, Subtype.ext_iff, h₁, h₂]

end JointExpansions.AN13.Periodic
