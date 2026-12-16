import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Gauss
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApGauss
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Recip

namespace ShiftLimits.Classical.Gauss

open LocalUniformity.Eisenstein
open OrdinaryV89.ApGauss
open GaussSpec

noncomputable section

local instance : Algebra Integer ℂ := embedding.toRingHom.toAlgebra

attribute [local instance] Ideal.Quotient.field

open private primitive_cube from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZResidue

universe u

theorem gauss_sum_mem : GaussSumMembership.{u} := OrdinaryV89.ApGauss.gauss_sum_mem

theorem finite_integral : FiniteIntegralAlgebra := OrdinaryV89.ApGauss.finite_integral

theorem reduction : PrimeReduction := OrdinaryV89.ApGauss.reduction

private theorem norm_cast_ne_zero (P Q : NonzeroIdeal) (hP : P.val.IsPrime)
    (hQ : Q.val.IsPrime) (hchar : ringChar (Integer ⧸ P.val) ≠ ringChar (Integer ⧸ Q.val)) :
    (idealNorm P : Integer ⧸ Q.val) ≠ 0 := by
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Q.val.IsMaximal := (Residue.prime_residue Q hQ).1
  let : Finite (Integer ⧸ P.val) := (Residue.prime_residue P hP).2.1
  let : Fintype (Integer ⧸ P.val) := Fintype.ofFinite _
  obtain ⟨n, hp, hcard⟩ := FiniteField.card (Integer ⧸ P.val) (ringChar (Integer ⧸ P.val))
  have hnorm : idealNorm P = ringChar (Integer ⧸ P.val) ^ (n : ℕ) :=
    (Nat.card_eq_fintype_card (α := Integer ⧸ P.val)).trans hcard
  rw [hnorm, Nat.cast_pow]
  exact pow_ne_zero _ (CharP.cast_ne_zero_of_ne_of_prime (Integer ⧸ Q.val) hp hchar.symm)

private theorem primary_generator (P : NonzeroIdeal) (hP : P.val.IsPrime)
    (h3 : (3 : Integer) ∉ P.val) : IsPrimary (normalizedGenerator P) := by
  apply Eis.normalized_generator_primary
  by_contra hproper
  have he : P.val = P.val ⊔ principal 3 :=
    Ideal.IsMaximal.eq_of_le (Residue.prime_residue P hP).1 hproper le_sup_left
  have hle : principal 3 ≤ P.val ⊔ principal 3 := le_sup_right
  have hm : (3 : Integer) ∈ P.val ⊔ principal 3 :=
    hle (Ideal.mem_span_singleton_self 3)
  exact h3 (he.symm ▸ hm)

theorem cubic_reduction : CubicReductionStatement := by
  classical
  intro P Q hP hQ h3P h3Q hchar
  let : P.val.IsMaximal := (Residue.prime_residue P hP).1
  let : Q.val.IsMaximal := (Residue.prime_residue Q hQ).1
  let : Finite (Integer ⧸ P.val) := (Residue.prime_residue P hP).2.1
  let : Fintype (Integer ⧸ P.val) := Fintype.ofFinite _
  obtain ⟨χ, hχ, _⟩ := Symbols.residue_symbol_order 3 P (Or.inr (Or.inl rfl)) hP h3P
  obtain ⟨ψ, hψ, _⟩ := Symbols.residue_phase_primitive P hP
  let roots := Finset.univ.image (residuePhase P)
  have hrange : (roots : Set ℂ) = Set.range (residuePhase P) := by simp [roots]
  have hroots : ∀ z ∈ roots, ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
    intro z hz
    have hz' : z ∈ Set.range (residuePhase P) := hrange ▸ hz
    obtain ⟨x, rfl⟩ := hz'
    refine ⟨Fintype.card (Integer ⧸ P.val), Fintype.card_pos, ?_⟩
    rw [← hψ, ← ψ.map_nsmul_eq_pow, nsmul_eq_mul, FiniteField.cast_card_eq_zero,
      zero_mul, ψ.map_zero_eq_one]
  let A := gaussAlgebra roots
  have hτ : primeGaussSum P χ ∈ A := by
    unfold primeGaussSum
    rw [finsum_eq_sum_of_fintype]
    simp_rw [hχ, residueSymbol]
    exact gauss_sum_mem roots Finset.univ (residueRoot 3 P) (residuePhase P)
      (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
  let τ : A := ⟨_, hτ⟩
  have hcube : τ ^ 3 = algebraMap Integer A
      (-normalizedGenerator P * (idealNorm P : Integer)) := by
    apply Subtype.ext
    change primeGaussSum P χ ^ 3 = embedding _
    rw [Recip.prime_cubic_gauss_cube P hP h3P χ hχ, map_mul, map_neg, map_natCast]
  have hgenQ : principal (normalizedGenerator Q) = Q.val :=
    (Eis.normalized_generator_spec Q).1.1
  have hgenP : principal (normalizedGenerator P) = P.val :=
    (Eis.normalized_generator_spec P).1.1
  have hρ : Prime (normalizedGenerator Q) := by
    have hne : normalizedGenerator Q ≠ 0 := by
      intro he
      exact Q.property (hgenQ ▸ (Ideal.span_singleton_eq_bot.mpr he))
    apply (Ideal.span_singleton_prime hne).mp
    change (principal (normalizedGenerator Q)).IsPrime
    rwa [hgenQ]
  obtain ⟨_, _, _, M, hM, hover, hfinite, _, _, _⟩ :=
    reduction roots hroots (normalizedGenerator Q) hρ
  rw [hgenQ] at hover
  let : M.IsMaximal := hM
  let r := Ideal.Quotient.mk M
  let g := Ideal.Quotient.mk Q.val
  let f : (Integer ⧸ Q.val) →+* (A ⧸ M) :=
    Ideal.quotientMap M (algebraMap Integer A) (Ideal.map_le_iff_le_comap.mp hover)
  have hfinj : Function.Injective f := f.injective
  have hf : f.comp g = r.comp (algebraMap Integer A) := rfl
  have hf' (x : Integer) : f (g x) = r (algebraMap Integer A x) :=
    DFunLike.congr_fun hf x
  have hgen : g (normalizedGenerator P) ≠ 0 := by
    intro h
    have hle : P.val ≤ Q.val := by
      rw [← hgenP, principal]
      exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.Quotient.eq_zero_iff_mem.mp h))
    have he : P.val = Q.val := Ideal.IsMaximal.eq_of_le inferInstance hQ.ne_top hle
    exact hchar (by rw [he])
  have hnon : r τ ≠ 0 := by
    intro h
    have hg : g (-normalizedGenerator P * (idealNorm P : Integer)) ≠ 0 := by
      rw [map_mul, map_neg, map_natCast]
      exact mul_ne_zero (neg_ne_zero.mpr hgen) (norm_cast_ne_zero P Q hP hQ hchar)
    apply hg
    apply hfinj
    rw [hf', map_zero, ← hcube, map_pow, h, zero_pow (by decide)]
  have hrootsQ := Residue.cube_roots Q hQ h3Q
  have hb : Set.BijOn (r.comp (algebraMap Integer A))
      {z : Integer | z ^ 3 = 1} {z : A ⧸ M | z ^ 3 = 1} := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      change (r.comp (algebraMap Integer A)) x ^ 3 = 1
      rw [← map_pow, show x ^ 3 = 1 from hx, map_one]
    · intro x hx y hy hxy
      exact hrootsQ.injOn hx hy (hfinj ((hf' x).trans (hxy.trans (hf' y).symm)))
    · intro y hy
      let k := r.comp (algebraMap Integer A)
      have hk3 : k 3 ≠ 0 := by
        change r (algebraMap Integer A 3) ≠ 0
        rw [← hf' 3, ← f.map_zero]
        exact fun h => h3Q (Ideal.Quotient.eq_zero_iff_mem.mp (hfinj h))
      have hω := primitive_cube (R := A ⧸ M) k (by simpa only [map_ofNat] using hk3)
      obtain ⟨i, _, hi⟩ := hω.eq_pow_of_pow_eq_one (show y ^ 3 = 1 from hy)
      refine ⟨integralOmega ^ i, ?_, (map_pow k _ _).trans hi⟩
      change (integralOmega ^ i) ^ 3 = 1
      rw [pow_right_comm, show integralOmega ^ 3 = 1 by decide, one_pow]
  exact ⟨primary_generator P hP h3P, primary_generator Q hQ h3Q, χ, hχ, roots,
    hrange, hroots, τ, rfl, hcube, M, hM, hover, hfinite, f, hfinj, hf, hnon, hb⟩

theorem prime_above_two : PrimeAboveTwoStatement := by
  obtain ⟨_, D, hD, hmax, hnorm, _, _⟩ := Residue.inert 2 Nat.prime_two (by decide)
  have hD' : D.val = principal 2 := by simpa only [Nat.cast_ofNat] using hD
  let : D.val.IsMaximal := hmax
  have h2 : (2 : Integer) ∈ D.val := hD' ▸ Ideal.mem_span_singleton_self 2
  have hc : ringChar (Integer ⧸ D.val) = 2 :=
    CharP.ringChar_of_prime_eq_zero Nat.prime_two
      (by simpa only [map_ofNat, Nat.cast_ofNat] using Ideal.Quotient.eq_zero_iff_mem.mpr h2)
  have h3 : (3 : Integer) ∉ D.val := by
    intro h
    apply hmax.ne_top
    exact (Ideal.eq_top_iff_one _).mpr
      ((show (3 : Integer) - 2 = 1 by decide) ▸ D.val.sub_mem h h2)
  have hgen : normalizedGenerator D = -2 := by
    symm
    apply (Eis.normalized_generator_spec D).2
    refine ⟨?_, 0, -2, ?_, by simp⟩
    · rw [principal, Ideal.span_singleton_neg, ← principal, hD']
    · change (-2 : Integer) - 1 ∈ principal 3
      exact Ideal.mem_span_singleton.mpr ⟨-1, by ring⟩
  refine ⟨D, hD', hmax.isPrime, hgen, hnorm, hc, ?_⟩
  intro P hP h3P hchar
  exact ⟨cubic_reduction D P hmax.isPrime hP h3 h3P (hc.symm ▸ hchar.symm),
    cubic_reduction P D hP hmax.isPrime h3P h3 (hc.symm ▸ hchar)⟩

end

end ShiftLimits.Classical.Gauss
