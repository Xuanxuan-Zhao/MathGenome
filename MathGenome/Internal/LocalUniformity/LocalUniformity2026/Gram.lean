import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Gram
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.NumberTheory.MulChar.Duality

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeEstimates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeKernel
open Finset Set Filter MeasureTheory
open scoped BigOperators ContDiff Topology

namespace LocalUniformity.Gram

open GramSpec

private theorem mem_primes {x : ℝ} {p : ℕ} :
    p ∈ primesUpTo x ↔ p.Prime ∧ (p : ℝ) ≤ x := by
  simp only [primesUpTo, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_, hpX⟩, hp⟩
    exact ⟨hp, (Nat.le_floor_iff' hp.ne_zero).mp hpX⟩
  · rintro ⟨hp, hpX⟩
    exact ⟨⟨hp.pos, Nat.le_floor hpX⟩, hp⟩

private theorem twist_exp {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    twist p t = Complex.exp ((Real.log p : ℂ) * ((t : ℂ) * Complex.I)) := by
  rw [twist, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hp), Complex.natCast_log]

private theorem twist_add {p : ℕ} (hp : p ≠ 0) (s t : ℝ) :
    twist p (s + t) = twist p s * twist p t := by
  rw [twist_exp hp, twist_exp hp, twist_exp hp, ← Complex.exp_add]
  push_cast
  ring_nf

private theorem star_twist {p : ℕ} (hp : p ≠ 0) (t : ℝ) :
    star (twist p t) = twist p (-t) := by
  rw [twist_exp hp, twist_exp hp]
  change (starRingEnd ℂ) (Complex.exp _) = _
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_neg]
  ring_nf

private theorem sum_eq_kernel {q : ℕ} (Φ : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (hΦ : tsupport Φ ⊆ Ioo (1 / 2 : ℝ) 3) (χ : DirichletCharacter ℂ q) (w : ℝ) :
    (∑ p ∈ primesUpTo (3 * T), (Φ ((p : ℝ) / T) : ℂ) *
      (Real.log p : ℂ) * χ p * twist p w) =
      PrimeKernelSpec.primeSum (fun x => (Φ x : ℂ)) χ T w := by
  classical
  rw [PrimeKernelSpec.primeSum, tsum_eq_sum (s := primesUpTo (3 * T))]
  · apply Finset.sum_congr rfl
    intro p hp
    rw [ite_eq_left (mem_primes.mp hp).1]
    rfl
  · intro p hp
    by_cases hprime : p.Prime
    · rw [ite_eq_left hprime]
      have hz : Φ ((p : ℝ) / T) = 0 := by
        by_contra h
        have hh := hΦ (subset_tsupport Φ (show (p : ℝ) / T ∈ Function.support Φ from h))
        exact hp (mem_primes.mpr ⟨hprime, ((div_lt_iff₀ hT).mp hh.2).le⟩)
      simp [hz]
    · rw [ite_eq_right hprime]

private theorem gram_entry {q : ℕ} (Φ : ℝ → ℝ) (hΦ : Cutoff Φ) (T : ℝ) (hT : 0 < T)
    (χ ψ : DirichletCharacter ℂ q) (s t : ℝ) :
    (∑ p ∈ primesUpTo (3 * T), primeVector Φ T χ s p * star (primeVector Φ T ψ t p)) =
      PrimeKernelSpec.primeSum (fun x => (Φ x : ℂ)) (ψ * χ⁻¹) T (t - s) := by
  rw [← sum_eq_kernel Φ T hT hΦ.2.2.1]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' := (mem_primes.mp hp).1
  have hnon : 0 ≤ Φ ((p : ℝ) / T) * Real.log p :=
    mul_nonneg (hΦ.2.2.2.1 _) (Real.log_natCast_nonneg p)
  have hsqrt :
      (Real.sqrt (Φ ((p : ℝ) / T) * Real.log p) : ℂ) *
        (Real.sqrt (Φ ((p : ℝ) / T) * Real.log p) : ℂ) =
        (Φ ((p : ℝ) / T) : ℂ) * (Real.log p : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hnon
  simp only [primeVector, star_mul, star_twist hp'.ne_zero, neg_neg, inv_inv, MulChar.star_apply',
    MulChar.mul_apply]
  have hreal (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
  rw [hreal, show t - s = -s + t by ring, twist_add hp'.ne_zero]
  linear_combination hsqrt * (χ⁻¹ p * ψ p * twist p (-s) * twist p t)

/-- A symmetric bound on absolute Gram row sums gives a finite Bessel inequality. -/
private theorem finite_bessel {ι β : Type*} [Fintype ι] (P : Finset β) (w : ι → β → ℂ)
    (L : ℝ) (hL : 0 ≤ L)
    (hrow : ∀ i, (∑ j, ‖∑ p ∈ P, w i p * star (w j p)‖) ≤ L)
    (a : β → ℂ) :
    (∑ j, ‖∑ p ∈ P, a p * star (w j p)‖ ^ 2) ≤ L * ∑ p ∈ P, ‖a p‖ ^ 2 := by
  classical
  let K (i j : ι) : ℂ := ∑ p ∈ P, w i p * star (w j p)
  have hsym (i j) : ‖K j i‖ = ‖K i j‖ := by
    have h : K j i = star (K i j) := by
      simp only [K, star_sum, star_mul, star_star]
    rw [h, norm_star]
  have hcombine (d : ι → ℂ) :
      (∑ p ∈ P, ‖∑ i, d i * w i p‖ ^ 2) ≤ L * ∑ i, ‖d i‖ ^ 2 := by
    let b p : ℂ := ∑ i, d i * w i p
    have hexpand : (∑ p ∈ P, b p * star (b p)) =
        ∑ i, ∑ j, (d i * star (d j)) * K i j := by
      calc
        (∑ p ∈ P, b p * star (b p)) =
            ∑ p ∈ P, ∑ i, ∑ j, (d i * star (d j)) * (w i p * star (w j p)) := by
          apply Finset.sum_congr rfl
          intro p hp
          simp only [b, star_sum, Finset.sum_mul, Finset.mul_sum, star_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = _ := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_comm]
          simp only [K, Finset.mul_sum]
    have hswap : (∑ i, ∑ j, ‖d j‖ ^ 2 * ‖K i j‖) =
        ∑ i, ∑ j, ‖d i‖ ^ 2 * ‖K i j‖ := by
      rw [Finset.sum_comm]
      simp_rw [hsym]
    have hbound : (∑ i, ∑ j, ‖d i‖ ^ 2 * ‖K i j‖) ≤ L * ∑ i, ‖d i‖ ^ 2 := by
      simp_rw [← Finset.mul_sum]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        rw [mul_comm L]
        exact mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
    calc
      (∑ p ∈ P, ‖b p‖ ^ 2) = ‖∑ p ∈ P, b p * star (b p)‖ := by
        simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
      _ ≤ ∑ i, ∑ j, (‖d i‖ * ‖d j‖) * ‖K i j‖ := by
        rw [hexpand]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        simpa only [norm_mul, norm_star] using norm_sum_le Finset.univ
          (fun j => (d i * star (d j)) * K i j)
      _ ≤ ∑ i, ∑ j, (‖d i‖ ^ 2 * ‖K i j‖ + ‖d j‖ ^ 2 * ‖K i j‖) / 2 := by
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        have h := mul_nonneg (sq_nonneg (‖d i‖ - ‖d j‖)) (norm_nonneg (K i j))
        linarith only [h]
      _ = ∑ i, ∑ j, ‖d i‖ ^ 2 * ‖K i j‖ := by
        simp only [← Finset.sum_div, Finset.sum_add_distrib, hswap]
        ring
      _ ≤ _ := hbound
  let d j : ℂ := ∑ p ∈ P, a p * star (w j p)
  let b p : ℂ := ∑ j, d j * w j p
  let D : ℝ := ∑ j, ‖d j‖ ^ 2
  let A : ℝ := ∑ p ∈ P, ‖a p‖ ^ 2
  have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpair : (∑ j, d j * star (d j)) = ∑ p ∈ P, a p * star (b p) := by
    calc
      (∑ j, d j * star (d j)) =
          ∑ j, ∑ p ∈ P, (a p * star (w j p)) * star (d j) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [← Finset.sum_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [b, star_sum, Finset.mul_sum, star_mul]
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro j hj
        ring
  have hd : D ≤ ∑ p ∈ P, ‖a p‖ * ‖b p‖ := by
    calc
      D = ‖∑ j, d j * star (d j)‖ := by
        simp only [D, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hD]
      _ ≤ _ := by simpa only [hpair, norm_mul, norm_star] using
        norm_sum_le P (fun p => a p * star (b p))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P (fun p => ‖a p‖) (fun p => ‖b p‖)
  have hsq : D ^ 2 ≤ A * (L * D) :=
    (pow_le_pow_left₀ hD hd 2).trans (hcs.trans (mul_le_mul_of_nonneg_left (hcombine d) hA))
  change D ≤ L * A
  by_contra! h
  have hpos : 0 < D := (mul_nonneg hL hA).trans_lt h
  nlinarith [mul_lt_mul_of_pos_right h hpos]


private theorem separated_half_row {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |x i - x j|) :
    (∑ i ∈ s, 1 / (1 + x i) ^ 2) ≤ ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
  classical
  let f i := ⌊x i⌋₊
  have hinj : Set.InjOn f ↑s := by
    intro i hi j hj hij
    by_contra hne
    have h₁ := Nat.floor_le (hx i hi)
    have h₂ := Nat.floor_le (hx j hj)
    have h₃ := Nat.lt_floor_add_one (x i)
    have h₄ := Nat.lt_floor_add_one (x j)
    change ⌊x i⌋₊ = ⌊x j⌋₊ at hij
    rw [hij] at h₁ h₃
    have hh := (le_abs.mp (hsep i hi j hj hne))
    rcases hh with hh | hh <;> linarith
  have hs : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))
  calc
    _ ≤ ∑ i ∈ s, 1 / ((f i : ℝ) + 1) ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h := Nat.floor_le (hx i hi)
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by dsimp [f]; linarith) 2
    _ = ∑ n ∈ s.image f, 1 / ((n : ℝ) + 1) ^ 2 := (Finset.sum_image (f := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) hinj).symm
    _ ≤ _ := hs.sum_le_tsum _ (fun _ _ => by positivity)

private theorem separated_row {ι κ : Type*} [Fintype ι] (χ : ι → κ) (t : ι → ℝ)
    (hsep : ∀ i j, i ≠ j → χ i = χ j → 1 ≤ |t i - t j|) (i : ι) :
    letI := Classical.decEq κ
    (∑ j, if χ j = χ i then 1 / (1 + |t j - t i|) ^ 2 else 0) ≤
      2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
  classical
  let s : Finset ι := Finset.univ.filter (fun j => χ j = χ i)
  have hsame {j : ι} (hj : j ∈ s) : χ j = χ i := (Finset.mem_filter.mp hj).2
  rw [← Finset.sum_filter]
  change (∑ j ∈ s, 1 / (1 + |t j - t i|) ^ 2) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun j => t i ≤ t j)]
  rw [two_mul]
  apply add_le_add
  · calc
      _ = ∑ j ∈ s.filter (fun j => t i ≤ t j), 1 / (1 + (t j - t i)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2)]
      _ ≤ _ := by
        apply separated_half_row
        · exact fun j hj => sub_nonneg.mpr (Finset.mem_filter.mp hj).2
        · intro j hj l hl hne
          rw [show t j - t i - (t l - t i) = t j - t l by ring]
          exact hsep j l hne ((hsame (Finset.mem_filter.mp hj).1).trans
            (hsame (Finset.mem_filter.mp hl).1).symm)
  · calc
      _ = ∑ j ∈ s.filter (fun j => ¬ t i ≤ t j), 1 / (1 + (t i - t j)) ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2)))]
        ring_nf
      _ ≤ _ := by
        apply separated_half_row
        · exact fun j hj => sub_nonneg.mpr (le_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2))
        · intro j hj l hl hne
          rw [show t i - t j - (t i - t l) = t l - t j by ring]
          exact hsep l j hne.symm ((hsame (Finset.mem_filter.mp hl).1).trans
            (hsame (Finset.mem_filter.mp hj).1).symm)

private theorem kernelError_nonneg (Δ T : ℝ) (q : ℕ) [NeZero q] (V : ℝ)
    (hT : 2 ≤ T) (hV : 0 ≤ V) : 0 ≤ kernelError Δ T q V := by
  have hq : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hlog : 0 ≤ Real.log (2 * (q : ℝ) * (3 + 2 * V)) := by
    apply Real.log_nonneg
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) hV]
  unfold kernelError
  exact add_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _) hlog)
    (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))

theorem primeGram_conditional
    (hdecay : PrimeKernelSpec.poleDecayStatement)
    (hkernel : PrimeKernelSpec.smoothedEstimateStatement) :
    primeGramStatement := by
  classical
  intro Δ hΔ hwidth Φ hΦ
  let F (x : ℝ) : ℂ := Φ x
  have hsupport : tsupport F = tsupport Φ := by
    unfold tsupport
    congr 1
    ext x
    simp [Function.mem_support, F]
  have hSmooth : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hΦ.1
  have hCompact : HasCompactSupport F := by
    unfold HasCompactSupport
    rw [hsupport]
    exact hΦ.2.1
  have hSupp : tsupport F ⊆ Ioo (1 / 2 : ℝ) 3 := hsupport ▸ hΦ.2.2.1
  obtain ⟨M, hM, hmain⟩ := hdecay F hSmooth hCompact hSupp 2
  obtain ⟨E, hE, herr⟩ := hkernel Δ hΔ hwidth F hSmooth hCompact hSupp
  let R : ℝ := 2 * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2
  have hR : 0 ≤ R := mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity)
  let C := 1 + M * R + E
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro q inst T V J χ t a hT hV ht hs
  let err := kernelError Δ T q V
  have hnerr : 0 ≤ err := kernelError_nonneg Δ T q V hT hV
  apply finite_bessel _ (fun j => primeVector Φ T (χ j) (t j)) _
    (mul_nonneg hC.le (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hnerr)))
  intro i
  let weight (j : Fin J) := if χ j = χ i then 1 / (1 + |t j - t i|) ^ 2 else 0
  have hweight : (∑ j, weight j) ≤ R := separated_row χ t hs i
  have hj (j : Fin J) :
      ‖∑ p ∈ primesUpTo (3 * T),
        primeVector Φ T (χ i) (t i) p * star (primeVector Φ T (χ j) (t j) p)‖ ≤
        M * T * weight j + E * err := by
    let ψ := χ j * (χ i)⁻¹
    let u := t j - t i
    rw [gram_entry Φ hΦ T (by linarith)]
    change ‖PrimeKernelSpec.primeSum F ψ T u‖ ≤ _
    have hdist : |u| ≤ 2 * V := by
      calc
        |u| ≤ |t j| + |t i| := abs_sub _ _
        _ ≤ _ := by linarith [ht i, ht j]
    have hq : (0 : ℝ) < (q : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have habs : 0 < 2 * (q : ℝ) * (3 + |u|) :=
      mul_pos (by positivity) (by linarith [abs_nonneg u])
    have hlog : Real.log (2 * q * (3 + |u|)) ≤ Real.log (2 * q * (3 + 2 * V)) := by
      apply Real.log_le_log habs
      gcongr
    have herror : ‖PrimeKernelSpec.primeSum F ψ T u - PrimeKernelSpec.poleTerm F ψ T u‖
        ≤ E * err := (herr q ψ T u hT).trans (by
          unfold err kernelError
          gcongr)
    have hpole : ‖PrimeKernelSpec.poleTerm F ψ T u‖ ≤ M * T * weight j := by
      by_cases he : χ j = χ i
      · simpa [weight, he, div_eq_mul_inv, mul_assoc] using hmain q ψ T u hT
      · have he' : ψ ≠ 1 := by
          intro hk
          exact he (mul_inv_eq_one.mp hk)
        simp [weight, he, PrimeKernelSpec.poleTerm, he']
    have htri := norm_add_le (PrimeKernelSpec.poleTerm F ψ T u)
      (PrimeKernelSpec.primeSum F ψ T u - PrimeKernelSpec.poleTerm F ψ T u)
    rw [add_sub_cancel] at htri
    linarith only [htri, hpole, herror]
  calc
    _ ≤ ∑ j, (M * T * weight j + E * err) := Finset.sum_le_sum fun j _ => hj j
    _ = M * T * (∑ j, weight j) + (J : ℝ) * (E * err) := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ M * T * R + (J : ℝ) * (E * err) := by
      gcongr
    _ ≤ C * (T + (J : ℝ) * err) := by
      have hTR : 0 ≤ M * R * ((J : ℝ) * err) := by positivity
      have hET : 0 ≤ E * T := by positivity
      have hJE : 0 ≤ (J : ℝ) * err := by positivity
      dsimp [C]
      nlinarith only [hTR, hET, hJE, hT]


private theorem separated_cover {κ : Type*} [Fintype κ] (U : κ → Set ℝ) (L : ℝ)
    (hL : ∀ s : Finset (κ × ℝ), (∀ z ∈ s, z.2 ∈ U z.1) →
      (∀ z ∈ s, ∀ z' ∈ s, z ≠ z' → z.1 = z'.1 → 1 ≤ |z.2 - z'.2|) →
      (s.card : ℝ) ≤ L) :
    (∑' a, volume (U a)) ≤ ENNReal.ofReal (2 * L) := by
  classical
  let Good (s : Finset (κ × ℝ)) : Prop :=
    (∀ z ∈ s, z.2 ∈ U z.1) ∧
      (∀ z ∈ s, ∀ z' ∈ s, z ≠ z' → z.1 = z'.1 → 1 ≤ |z.2 - z'.2|)
  let P (n : ℕ) := ∃ s, Good s ∧ s.card = n
  have hempty : P 0 := ⟨∅, by simp [Good], rfl⟩
  obtain ⟨s, hs, hcard⟩ := Nat.findGreatest_spec (Nat.zero_le ⌊L⌋₊) hempty
  have hmax (s' : Finset (κ × ℝ)) (hs' : Good s') : s'.card ≤ s.card := by
    rw [hcard]
    exact Nat.le_findGreatest (Nat.le_floor (hL s' hs'.1 hs'.2)) ⟨s', hs', rfl⟩
  let I (z : κ × ℝ) := Ioo (z.2 - 1) (z.2 + 1)
  let fiber a := s.filter fun z => z.1 = a
  have hcover (a : κ) : U a ⊆ ⋃ z ∈ fiber a, I z := by
    intro t ht
    by_contra hnot
    have hfar (z : κ × ℝ) (hz : z ∈ s) (he : z.1 = a) : 1 ≤ |t - z.2| := by
      by_contra! hclose
      have hb := abs_lt.mp hclose
      apply hnot
      exact Set.mem_iUnion₂.mpr ⟨z, Finset.mem_filter.mpr ⟨hz, he⟩,
        ⟨by linarith [hb.1], by linarith [hb.2]⟩⟩
    have hfresh : (a, t) ∉ s := by
      intro he
      have h := hfar (a, t) he rfl
      norm_num at h
    have hadd : Good (insert (a, t) s) := by
      constructor
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact ht
        · exact hs.1 z hz
      · intro z hz z' hz' hne he
        rcases Finset.mem_insert.mp hz with rfl | hz <;>
          rcases Finset.mem_insert.mp hz' with rfl | hz'
        · exact (hne rfl).elim
        · exact hfar z' hz' he.symm
        · rw [abs_sub_comm]
          exact hfar z hz he
        · exact hs.2 z hz z' hz' hne he
    have h := hmax _ hadd
    rw [Finset.card_insert_of_notMem hfresh] at h
    omega
  have hlen (z : κ × ℝ) : volume (I z) = ENNReal.ofReal 2 := by
    change volume (Ioo (z.2 - 1) (z.2 + 1)) = _
    rw [Real.volume_Ioo]
    congr 1
    ring
  rw [tsum_fintype]
  calc
    _ ≤ ∑ a, ∑ z ∈ fiber a, volume (I z) := by
      apply Finset.sum_le_sum
      intro a _
      exact (measure_mono (hcover a)).trans (measure_biUnion_finset_le _ _)
    _ = ENNReal.ofReal (2 * (s.card : ℝ)) := by
      have hc : (∑ a, (fiber a).card) = s.card :=
        (Finset.card_eq_sum_card_fiberwise (f := Prod.fst)
          (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
      rw [mul_comm (2 : ℝ), ← nsmul_eq_mul, ENNReal.ofReal_nsmul]
      simp only [hlen, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, ← Nat.cast_sum, hc]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hL s hs.1 hs.2) (by norm_num))

private theorem band_bounds {T : ℝ} {l r : Bool} {p : ℕ}
    (hp : p ∈ primeBand T l r) : p.Prime ∧ T ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * T := by
  rw [primeBand, Finset.mem_filter] at hp
  have hprime := mem_primes.mp hp.1
  refine ⟨hprime.1, ?_, hprime.2⟩
  cases l
  · exact le_of_lt hp.2.1
  · exact hp.2.1

private theorem band_card_lower (hprimes : PrimeEstimatesSpec.dyadicPrimesStatement) :
    ∃ d T₀ : ℝ, 0 < d ∧ 2 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T →
      ∀ l r : Bool, d * (T / Real.log T) ≤ ((primeBand T l r).card : ℝ) := by
  classical
  obtain ⟨c, C, P₀, hc, _, hP₀, hcnt⟩ := hprimes
  let T₀ := max P₀ ((8 / c) ^ 2)
  refine ⟨c / 2, T₀, by positivity, hP₀.trans (le_max_left _ _), ?_⟩
  intro T hT l r
  have hT₂ : 2 ≤ T := hP₀.trans ((le_max_left _ _).trans hT)
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hTsqrt : 8 / c ≤ Real.sqrt T := by
    rw [Real.le_sqrt (by positivity) (by linarith)]
    exact (le_max_right _ _).trans hT
  have hlogupper : Real.log T ≤ 2 * Real.sqrt T := by
    simpa [Real.sqrt_eq_rpow, div_eq_mul_inv, mul_comm] using
      (Real.log_le_rpow_div (x := T) (ε := 1 / 2) (by linarith) (by norm_num))
  have hbig : 4 ≤ c * (T / Real.log T) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog]
    have hprod := (div_le_iff₀ hc).mp hTsqrt
    have hprod' := mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg T)
    nlinarith [Real.sq_sqrt (show 0 ≤ T by linarith)]
  let s := (primesUpTo (2 * T)).filter fun p : ℕ => T ≤ (p : ℝ)
  let B := primeBand T l r
  let L := s.filter fun p : ℕ => (p : ℝ) = T
  let R := s.filter fun p : ℕ => (p : ℝ) = 2 * T
  have hcover : s ⊆ B ∪ (L ∪ R) := by
    intro p hp
    have hp₁ := Finset.mem_filter.mp hp
    have hp₂ := mem_primes.mp hp₁.1
    rw [Finset.mem_union, Finset.mem_union]
    by_cases hleft : (p : ℝ) = T
    · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨hp, hleft⟩))
    by_cases hright : (p : ℝ) = 2 * T
    · exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨hp, hright⟩))
    left
    have hl := lt_of_le_of_ne hp₁.2 (Ne.symm hleft)
    have hr := lt_of_le_of_ne hp₂.2 hright
    change p ∈ primeBand T l r
    rw [primeBand, Finset.mem_filter]
    refine ⟨hp₁.1, ?_, ?_⟩
    · cases l
      · exact hl
      · exact hl.le
    · cases r
      · exact hr
      · exact hr.le
  have hone (x : ℝ) : (s.filter fun p : ℕ => (p : ℝ) = x).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp p' hp'
    exact_mod_cast (Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hp').2.symm
  have hsub : s.card ≤ B.card + 2 := by
    have h := Finset.card_le_card hcover
    have h₁ := Finset.card_union_le B (L ∪ R)
    have h₂ := Finset.card_union_le L R
    have h₃ : L.card ≤ 1 := hone T
    have h₄ : R.card ≤ 1 := hone (2 * T)
    omega
  have hsub' : (s.card : ℝ) ≤ (B.card : ℝ) + 2 := by exact_mod_cast hsub
  have hclosed : c * (T / Real.log T) ≤ (s.card : ℝ) :=
    (hcnt T ((le_max_left _ _).trans hT)).1
  change c / 2 * (T / Real.log T) ≤ (B.card : ℝ)
  linarith

private theorem band_coefficients (Φ : ℝ → ℝ) (hΦ : Cutoff Φ) (T : ℝ) (hT : 2 ≤ T)
    (l r : Bool) (c : ℕ → ℂ) (hc : ∀ p ∈ primeBand T l r, ‖c p‖ ≤ 1) :
    ∃ a : ℕ → ℂ, (∑ p ∈ primesUpTo (3 * T), ‖a p‖ ^ 2) ≤
        ((primeBand T l r).card : ℝ) / Real.log T ∧
      ∀ (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ),
        (∑ p ∈ primesUpTo (3 * T), a p * star (primeVector Φ T χ t p)) = bandSum T l r c χ t := by
  classical
  let B := primeBand T l r
  let P := primesUpTo (3 * T)
  let m (p : ℕ) := Real.sqrt (Φ ((p : ℝ) / T) * Real.log p)
  have hTp : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hsub : B ⊆ P := by
    intro p hp
    have h := band_bounds hp
    exact mem_primes.mpr ⟨h.1, by linarith [h.2.2]⟩
  have hweight (p : ℕ) (hp : p ∈ B) : Real.log T ≤ Φ ((p : ℝ) / T) * Real.log p := by
    have h := band_bounds hp
    have hφ := hΦ.2.2.2.2 ((p : ℝ) / T)
      ⟨(le_div_iff₀ hTp).mpr (by simpa using h.2.1), (div_le_iff₀ hTp).mpr h.2.2⟩
    have hlogp := Real.log_le_log hTp h.2.1
    exact hlogp.trans (le_mul_of_one_le_left (hlog.le.trans hlogp) hφ)
  have hm (p : ℕ) (hp : p ∈ B) : 0 < m p :=
    Real.sqrt_pos_of_pos (hlog.trans_le (hweight p hp))
  let a (p : ℕ) : ℂ := if p ∈ B then c p / (m p : ℂ) else 0
  refine ⟨a, ?_, ?_⟩
  · change (∑ p ∈ P, ‖a p‖ ^ 2) ≤ _
    rw [← Finset.sum_subset hsub (fun p _ hp => by simp [a, hp])]
    calc
      _ ≤ ∑ p ∈ B, 1 / Real.log T := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [a, ite_eq_left hp, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hm p hp).le, div_pow]
        rw [show m p ^ 2 = Φ ((p : ℝ) / T) * Real.log p from
          Real.sq_sqrt (hlog.le.trans (hweight p hp))]
        exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc p hp) 2)
          (hlog.le.trans (hweight p hp))).trans (by
            rw [one_pow]
            exact one_div_le_one_div_of_le hlog (hweight p hp))
      _ = _ := by simp [B, div_eq_mul_inv]
  · intro q χ t
    change (∑ p ∈ P, a p * star (primeVector Φ T χ t p)) = _
    rw [← Finset.sum_subset hsub (fun p _ hp => by simp [a, hp])]
    apply Finset.sum_congr rfl
    intro p hp
    have hne : (m p : ℂ) ≠ 0 := by exact_mod_cast (hm p hp).ne'
    have hreal : star (m p : ℂ) = (m p : ℂ) := Complex.conj_ofReal _
    simp only [a, ite_eq_left hp, primeVector, star_mul, star_star,
      star_twist (band_bounds hp).1.ne_zero, neg_neg]
    change c p / (m p : ℂ) * (twist p t * (χ p * star (m p : ℂ))) = _
    rw [hreal]
    field_simp


private theorem polynomial_error {Δ N T V B : ℝ} {q : ℕ} [NeZero q]
    (hN : 1 ≤ N) (hS : 1 ≤ Real.log N) (hT : 2 ≤ T) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (hq : (q : ℝ) ≤ N ^ B) (hVpow : V ≤ N ^ B) :
    kernelError Δ T q V ≤ (1 + Real.log 10 + 2 * B) * T * kappa Δ N T := by
  have hTp : 0 < T := by linarith
  have hNp : 0 < N := by linarith
  have hpow : 1 ≤ N ^ B := Real.one_le_rpow hN hB
  have hqpos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hinner : 3 + 2 * V ≤ 5 * N ^ B := by linarith
  have harg : 2 * (q : ℝ) * (3 + 2 * V) ≤ 10 * (N ^ B * N ^ B) := by
    calc
      _ ≤ 2 * N ^ B * (5 * N ^ B) := by gcongr
      _ = _ := by ring
  have hln : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
  have hlog : Real.log (2 * q * (3 + 2 * V)) ≤ (1 + Real.log 10 + 2 * B) * Real.log N := by
    calc
      _ ≤ Real.log (10 * (N ^ B * N ^ B)) :=
        Real.log_le_log (mul_pos (by positivity) (by linarith)) harg
      _ = Real.log 10 + 2 * B * Real.log N := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity)
          (by positivity), Real.log_rpow hNp]
        ring
      _ ≤ _ := by nlinarith [mul_nonneg hln (sub_nonneg.mpr hS)]
  rw [kernelError, kappa, show 1 - WidthSpec.rho0 Δ = 1 + (-WidthSpec.rho0 Δ) by ring,
    Real.rpow_add hTp, Real.rpow_one, Real.sqrt_eq_rpow,
    show (1 / 2 : ℝ) = 1 + (-(1 / 2 : ℝ)) by ring,
    Real.rpow_add hTp, Real.rpow_one]
  have h₁ := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ T * T ^ (-WidthSpec.rho0 Δ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right
    (show 1 ≤ 1 + Real.log 10 + 2 * B by linarith)
    (show 0 ≤ T * T ^ (-(1 / 2 : ℝ)) * Real.log (2 * T) ^ 2 by positivity)
  nlinarith only [h₁, h₂]

private theorem measure_of_small_error {Δ T V S A C d : ℝ} {q : ℕ} [NeZero q]
    (Φ : ℝ → ℝ) (hΦ : Cutoff Φ) (hT : 2 ≤ T) (hV : 0 ≤ V)
    (hS : 0 < S) (hC : 0 < C) (hd : 0 < d)
    (hgram : ∀ (J : ℕ) (χ : Fin J → DirichletCharacter ℂ q) (t : Fin J → ℝ)
      (a : ℕ → ℂ), (∀ j, |t j| ≤ V) →
      (∀ j k, j ≠ k → χ j = χ k → 1 ≤ |t j - t k|) →
      (∑ j, ‖∑ p ∈ primesUpTo (3 * T), a p * star (primeVector Φ T (χ j) (t j) p)‖ ^ 2)
        ≤ C * (T + (J : ℝ) * kernelError Δ T q V) *
          ∑ p ∈ primesUpTo (3 * T), ‖a p‖ ^ 2)
    (hsmall : C * kernelError Δ T q V * S ^ (2 * A) ≤ d / 2 * T)
    (l r : Bool) (c : ℕ → ℂ) (hc : ∀ p ∈ primeBand T l r, ‖c p‖ ≤ 1)
    (hband : d * (T / Real.log T) ≤ ((primeBand T l r).card : ℝ)) :
    (∑' χ : DirichletCharacter ℂ q, volume (largeValueSet T V S A l r c χ)) ≤
      ENNReal.ofReal ((4 * C / d) * S ^ (2 * A)) := by
  classical
  let : Fintype (DirichletCharacter ℂ q) := Fintype.ofFinite _
  let n : ℝ := (primeBand T l r).card
  let E := kernelError Δ T q V
  let P := S ^ (2 * A)
  have hP : 0 < P := Real.rpow_pos_of_pos hS _
  have hTpos : 0 < T := by linarith
  have hlt : 0 < Real.log T := Real.log_pos (by linarith)
  have hn : 0 < n := (mul_pos hd (div_pos hTpos hlt)).trans_le hband
  have hE : 0 ≤ E := kernelError_nonneg Δ T q V hT hV
  obtain ⟨a, ha, hadot⟩ := band_coefficients Φ hΦ T hT l r c hc
  have hnp : d * T ≤ n * Real.log T := by
    have hh : d * T / Real.log T ≤ n := by simpa only [mul_div_assoc] using hband
    exact (div_le_iff₀ hlt).mp hh
  have hinv : (S ^ (-A)) ^ 2 * P = 1 := by
    change (S ^ (-A)) ^ 2 * S ^ (2 * A) = 1
    rw [pow_two, ← Real.rpow_add hS, ← Real.rpow_add hS]
    rw [show -A + -A + 2 * A = 0 by ring, Real.rpow_zero]
  have hcover := separated_cover (largeValueSet (q := q) T V S A l r c)
    (2 * C / d * P) (by
      intro s hs hsep
      let J := s.card
      let z : Fin J → s := s.equivFin.symm
      let χ (j : Fin J) := (z j).val.1
      let t (j : Fin J) := (z j).val.2
      have hlarge (j : Fin J) := hs (z j).val (z j).property
      have hgram' := hgram J χ t a (fun j => (hlarge j).1) (by
        intro j k hjk hχ
        apply hsep (z j).val (z j).property (z k).val (z k).property _ hχ
        intro h
        exact hjk (s.equivFin.symm.injective (Subtype.ext h)))
      simp_rw [hadot q] at hgram'
      have hsum :
          (J : ℝ) * (n * S ^ (-A)) ^ 2 ≤ C * (T + (J : ℝ) * E) * (n / Real.log T) := by
        calc
          _ = ∑ j : Fin J, (n * S ^ (-A)) ^ 2 := by simp
          _ ≤ ∑ j, ‖bandSum T l r c (χ j) (t j)‖ ^ 2 := by
            exact Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (by positivity) (hlarge j).2 2
          _ ≤ _ := hgram'
          _ ≤ _ := mul_le_mul_of_nonneg_left ha (by positivity)
      have hscaled := mul_le_mul_of_nonneg_right hsum (show 0 ≤ P * Real.log T / n by positivity)
      have hcancel : (J : ℝ) * (n * Real.log T) ≤ C * (T + (J : ℝ) * E) * P := by
        have hl : (J : ℝ) * (n * S ^ (-A)) ^ 2 * (P * Real.log T / n) =
            (J : ℝ) * (n * Real.log T) := by
          calc
            _ = ((J : ℝ) * (n * Real.log T)) * ((S ^ (-A)) ^ 2 * P) := by
              field_simp [hn.ne']
            _ = _ := by rw [hinv, mul_one]
        rw [hl] at hscaled
        convert hscaled using 1
        field_simp [hn.ne', hlt.ne']
      have hJ : (J : ℝ) * (d * T) ≤ C * (T + (J : ℝ) * E) * P :=
        (mul_le_mul_of_nonneg_left hnp (Nat.cast_nonneg _)).trans hcancel
      have hsmall' := mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) J)
      have hlinear : (J : ℝ) * (d * T) ≤ C * T * P + (J : ℝ) * (d / 2 * T) := by
        linarith only [hJ, hsmall']
      change (J : ℝ) ≤ 2 * C / d * P
      rw [div_mul_eq_mul_div, le_div_iff₀ hd]
      by_contra! hcontra
      have hcontr := mul_lt_mul_of_pos_right hcontra hTpos
      linarith only [hcontr, hlinear])
  convert hcover using 2
  ring

theorem largeValueMeasure_conditional
    (hdecay : PrimeKernelSpec.poleDecayStatement)
    (hkernel : PrimeKernelSpec.smoothedEstimateStatement)
    (hprimes : PrimeEstimatesSpec.dyadicPrimesStatement) :
    largeValueMeasureStatement := by
  intro Δ hΔ hwidth Φ hΦ A₁ A B hA₁ hA hAA₁ hB
  obtain ⟨C, hC, hgram⟩ := primeGram_conditional hdecay hkernel Δ hΔ hwidth Φ hΦ
  obtain ⟨d, T₀, hd, hT₀, hband⟩ := band_card_lower hprimes
  refine ⟨4 * C / d, by positivity, ?_⟩
  intro T V q hparam hlimit
  let ρ := WidthSpec.rho0 Δ
  let K := 1 + Real.log 10 + 2 * B
  have hρ : 0 < ρ := lt_min (by linarith) (by norm_num)
  have hK : 0 < K := by
    have : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    dsimp [K]
    linarith
  have h₁ : ∀ᶠ N in atTop, 1 ≤ Real.log N := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have h₂ : ∀ᶠ N : ℝ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have h₃ := hlimit.eventually_lt_const (show (0 : ℝ) < T₀ ^ (-ρ) by positivity)
  have h₄ := hlimit.eventually_lt_const (show (0 : ℝ) < d / (2 * C * K) by positivity)
  filter_upwards [hparam, h₁, h₂, h₃, h₄] with N hNV hS hN hscale herror
  obtain ⟨hT, hV, hq, hqpow, hVpow⟩ := hNV
  let : NeZero (q N) := ⟨hq.ne'⟩
  have hTpos : 0 < T N := by linarith
  have hκ : 0 ≤ kappa Δ N (T N) := by
    have : 0 ≤ Real.log N := by linarith
    unfold kappa
    positivity
  have hbigpow : 1 ≤ Real.log N ^ (2 * A₁) := Real.one_le_rpow hS (by linarith)
  have hTlarge : T₀ ≤ T N := by
    by_contra! hTsmall
    have hmon := Real.rpow_le_rpow_of_nonpos hTpos hTsmall.le (neg_nonpos.mpr hρ.le)
    have hlow : (T N) ^ (-ρ) ≤ kappa Δ N (T N) := by
      have hp : 0 ≤ (T N) ^ (-ρ) := Real.rpow_nonneg hTpos.le _
      have hr : 0 ≤ (T N) ^ (-(1 / 2 : ℝ)) * Real.log (2 * T N) ^ 2 := by positivity
      unfold kappa
      nlinarith only [mul_nonneg (sub_nonneg.mpr hS) hp, hr]
    have hk := le_mul_of_one_le_right hκ hbigpow
    exact (not_lt_of_ge ((hmon.trans hlow).trans hk)) hscale
  have hh : kappa Δ N (T N) * Real.log N ^ (2 * A) ≤ d / (2 * C * K) :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hS (by linarith)) hκ).trans herror.le
  have hpol : kernelError Δ (T N) (q N) (V N) ≤ K * T N * kappa Δ N (T N) :=
    polynomial_error hN hS hT hV hB hqpow hVpow
  have hsm : C * kernelError Δ (T N) (q N) (V N) * Real.log N ^ (2 * A) ≤
      d / 2 * T N := by
    calc
      _ ≤ C * (K * T N * kappa Δ N (T N)) * Real.log N ^ (2 * A) := by
        gcongr
      _ = (C * K * T N) * (kappa Δ N (T N) * Real.log N ^ (2 * A)) := by ring
      _ ≤ (C * K * T N) * (d / (2 * C * K)) := by gcongr
      _ = _ := by
        field_simp [hC.ne', hK.ne']
  intro l r c hc
  exact measure_of_small_error Φ hΦ hT hV (by linarith) hC hd
    (fun J χ t a ht hs => hgram (q N) (T N) (V N) J χ t a hT hV ht hs)
    hsm l r c hc (hband (T N) hTlarge l r)

end LocalUniformity.Gram

theorem _root_.«LocalUniformity».«Gram».«largeValueMeasure» : _root_.«LocalUniformity».«GramSpec».«largeValueMeasureStatement» :=
  @_root_.«LocalUniformity».«Gram».«largeValueMeasure_conditional» (@_root_.«LocalUniformity».«PrimeKernel».«poleDecay») (@_root_.«LocalUniformity».«PrimeKernel».«smoothedEstimate») (@_root_.«LocalUniformity».«PrimeEstimates».«dyadicPrimes»)
theorem _root_.«LocalUniformity».«Gram».«primeGram» : _root_.«LocalUniformity».«GramSpec».«primeGramStatement» :=
  @_root_.«LocalUniformity».«Gram».«primeGram_conditional» (@_root_.«LocalUniformity».«PrimeKernel».«poleDecay») (@_root_.«LocalUniformity».«PrimeKernel».«smoothedEstimate»)
