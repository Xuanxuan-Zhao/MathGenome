import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C01_08
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Symbols

noncomputable section
namespace FourVolumes.EQ01.DN
open FourVolumes.EQ01.Spatial.Spec FourVolumes.EQ01.Symbols.Spec
open Spec (Parts Mixed weight gradCol divRow)
abbrev parts : Spec.partsType := @Spec.parts
abbrev admissible : Spec.admissibleType := @Spec.admissible
abbrev principal : Spec.principalType := @Spec.principal
abbrev elliptic : Spec.ellipticType := @Spec.elliptic
abbrev laplace : Spec.laplaceType := Spec.laplace

private theorem scale {n N m : ℕ} {K : Type} [RCLike K]
    (A : Coefficients K n N N m) (x ξ : Space n) (r : ℝ) (k : ℤ) (i j : Fin N) :
    parts A x k (r • ξ) i j = (r : ℂ)^k.toNat * parts A x k ξ i j := by
  simp only [parts, Spec.parts]
  split
  · simp only [degreeSymbol, Matrix.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    have hc : ∑ l, a.2.val.count l = k.toNat :=
      (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).trans
        (a.2.property.trans (Finset.mem_filter.mp ha).2)
    simp only [Matrix.smul_apply, smul_eq_mul, frequencyPower, PiLp.smul_apply,
      Complex.ofReal_mul]
    simp_rw [show ∀ z : ℂ, Complex.I * (r * z) = r * (Complex.I * z) from
      fun z => mul_left_comm _ _ _, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, hc]
    ring
  · simp

theorem homogeneous : Spec.homogeneous := by
  intro n N m K inst A x s t ξ
  let d := (∑ i, s i) + ∑ i, t i
  let P := principal (parts A x) s t
  have total (σ : Equiv.Perm (Fin N)) : ∑ i, (s (σ i) + t i) = d := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp σ]
  have vanish (σ : Equiv.Perm (Fin N)) (η : Space n)
      (h : ¬ ∀ i, 0 ≤ s (σ i) + t i) : ∏ i, P η (σ i) i = 0 := by
    push Not at h
    obtain ⟨i, hi⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [P, principal, Spec.principal, Spec.parts, hi.not_ge]
  constructor
  · intro h
    by_contra hd
    apply h
    rw [Matrix.det_apply']
    apply Finset.sum_eq_zero
    intro σ _
    have hn : ¬ ∀ i, 0 ≤ s (σ i) + t i := fun he =>
      hd ((total σ) ▸ Finset.sum_nonneg (fun i _ => he i) : (0 : ℤ) ≤ d)
    rw [vanish σ ξ hn, mul_zero]
  · intro r
    rw [Matrix.det_apply', Matrix.det_apply', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    by_cases h : ∀ i, 0 ≤ s (σ i) + t i
    · have hs : ∑ i, (s (σ i) + t i).toNat = d.toNat := by
        apply Nat.cast_injective (R := ℤ)
        rw [Nat.cast_sum, Int.toNat_of_nonneg (show 0 ≤ d by
          rw [← total σ]; exact Finset.sum_nonneg fun i _ => h i), ← total σ]
        exact Finset.sum_congr rfl fun i _ => Int.toNat_of_nonneg (h i)
      simp only [Spec.principal, Matrix.of_apply]
      simp_rw [scale, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]
      exact mul_left_comm _ _ _
    · change _ * (∏ i, P (r • ξ) (σ i) i) = _ * (_ * ∏ i, P ξ (σ i) i)
      rw [vanish σ _ h, vanish σ _ h, mul_zero, mul_zero]

theorem shift : Spec.shift := by
  intro n J ft dec D s t c
  dsimp only
  have e (i j : J) : s i + c + (t j - c) = s i + t j := by abel
  simp only [Spec.elliptic, Spec.admissible, Spec.principal, e, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, iff_self, true_and]
  constructor
  · funext ξ
    ext i j
    simp [Spec.principal, e]
  abel

theorem zeroRow : Spec.zeroRow := by
  intro n hn J ft dec D i h s t he
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : Space n)
  exact he.2 ξ hξ (Matrix.det_eq_zero_of_row_eq_zero i fun j => h _ _ _)

private theorem absent {n N m : ℕ} {K : Type} [RCLike K]
    (A : Coefficients K n N N m) (x : Space n) (i j : Fin N) (k : ℤ)
    (h : ∀ a : Index n m, (a.1.val : ℤ) = k → A x a i j = 0) (ξ : Space n) :
    Spec.parts A x k ξ i j = 0 := by
  unfold Spec.parts
  split
  · rename_i hk
    simp only [degreeSymbol, Matrix.sum_apply]
    apply Finset.sum_eq_zero
    intro a ha
    have ha' := (Finset.mem_filter.mp ha).2
    have hz := h a (by rw [ha', Int.toNat_of_nonneg hk])
    simp [hz, complexify]
  · rfl

theorem orderBound : Spec.orderBound := by
  intro n N m K inst A x s t h i j k hk ξ
  exact absent A x i j k (fun a e => h i j a (e.symm ▸ hk)) ξ

theorem zeroCoefficients : Spec.zeroCoefficients := by
  intro n N m hn K inst A x i h
  exact zeroRow (Spec.parts A x) i fun k ξ j =>
    absent A x i j k (fun a _ => h a j) ξ

private theorem ordinaryDet {n : ℕ} (hn : 2 ≤ n) (ξ : Space n) :
    (Matrix.fromBlocks 0 (gradCol ξ) (divRow ξ) 0).det = 0 := by
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  apply mul_eq_zero_of_right
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have ex : ∃ i j : Fin n, σ (.inl i) = .inl j := by
    cases ha : σ (.inl a) with
    | inl j => exact ⟨a, j, ha⟩
    | inr u =>
      cases hb : σ (.inl b) with
      | inl j => exact ⟨b, j, hb⟩
      | inr v =>
        have he := σ.injective (ha.trans ((congrArg Sum.inr (Subsingleton.elim u v)).trans hb.symm))
        exact absurd (congrArg Fin.val (Sum.inl.inj he)) (by decide : (0 : ℕ) ≠ 1)
  obtain ⟨i,j,h⟩ := ex
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i))
  simp [h]

private theorem weightedDet {n : ℕ} (ξ : Space n) :
    (Matrix.fromBlocks 1 (gradCol ξ) (divRow ξ) 0).det = -↑(∑ i, (ξ i)^2) := by
  rw [Matrix.det_fromBlocks_one₁₁, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.zero_apply, zero_sub, Matrix.mul_apply,
    gradCol, divRow, Matrix.of_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [neg_mul, mul_neg, mul_mul_mul_comm, Complex.I_mul_I]
  ring

theorem comparison : Spec.comparison := by
  intro n hn
  haveI : NeZero n := ⟨by omega⟩
  have hp (ξ : Space n) : Spec.principal (Spec.laplace n) 0 (fun _ => 1) ξ =
      Matrix.fromBlocks 0 (gradCol ξ) (divRow ξ) 0 := by
    ext i j
    simp [Spec.principal, Spec.laplace]
  have hq (ξ : Space n) : Spec.principal (Spec.laplace n) weight weight ξ =
      Matrix.fromBlocks 1 (gradCol ξ) (divRow ξ) 0 := by
    ext i j
    cases i <;> cases j <;> norm_num [Spec.principal, Spec.laplace, weight]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, fun ξ => ⟨hp ξ, hq ξ, ?_, ?_⟩⟩
  · intro i j k h ξ
    change (0 : ℤ) + 1 < k at h
    simp [Spec.laplace, show k ≠ 0 by omega, show k ≠ 1 by omega]
  · intro he
    obtain ⟨ξ,hξ⟩ := exists_ne (0 : Space n)
    apply he.2 ξ hξ
    rw [hp, ordinaryDet hn]
  · intro i j k h ξ
    cases i <;> cases j <;> simp [weight] at h <;>
      simp [Spec.laplace, show k ≠ 0 by omega] <;> split <;> simp_all only [Matrix.fromBlocks_apply₁₁, Matrix.zero_apply] <;> omega
  · intro ξ hξ
    rw [hq, weightedDet]
    have ex : ∃ i, ξ i ≠ 0 := by
      by_contra! hall
      exact hξ (by ext i; exact hall i)
    obtain ⟨i, hi⟩ := ex
    have pos : 0 < ∑ j, (ξ j)^2 := Finset.sum_pos' (fun j _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩
    exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr pos.ne')
  · rw [hp, ordinaryDet hn]
  · rw [hq, weightedDet]
end FourVolumes.EQ01.DN
