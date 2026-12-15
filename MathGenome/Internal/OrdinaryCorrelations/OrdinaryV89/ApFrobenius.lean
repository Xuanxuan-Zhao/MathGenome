import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApFrobenius
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.Trace

open Polynomial
open scoped Polynomial BigOperators

namespace OrdinaryV89.ApFrobenius

open Specs.OrdinaryV89.ApFrobenius

universe u

theorem frobeniusPeriod : FrobeniusPeriod.{u} := by
  intro p _ L _ _ P α hP hα n
  have hdvd := hP.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n)
  rw [Nat.card_zmod, ← hP.dvd_iff_aeval_eq_zero (b := α) hα] at hdvd
  simpa only [map_sub, aeval_X_pow, aeval_X, sub_eq_zero] using hdvd.symm

theorem frobeniusFactorization : FrobeniusFactorization.{u} := by
  classical
  intro p hp L _ _ P α hmonic hP hα
  let Φ := FiniteField.frobeniusAlgHom (ZMod p) L
  have hpow (i : ℕ) (x : L) : (Φ ^ i) x = x ^ (p ^ i) := by
    simp only [Φ, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate,
      ZMod.card]
  have hperiod (i : ℕ) : (Φ ^ i) α = α ↔ P.natDegree ∣ i := by
    rw [hpow]
    exact frobeniusPeriod p P α hP hα i
  let conjugate : Fin P.natDegree → L := fun i => α ^ (p ^ i.val)
  change Function.Injective conjugate ∧ _ ∧ _
  have hordered (i j : Fin P.natDegree) (hle : i ≤ j)
      (heq : conjugate i = conjugate j) : i = j := by
    have hsum : i.val + (j.val - i.val) = j.val :=
      Nat.add_sub_of_le hle
    have hfixed : (Φ ^ (j.val - i.val)) α = α := by
      apply (Φ ^ i.val).injective
      change (Φ ^ i.val) ((Φ ^ (j.val - i.val)) α) = (Φ ^ i.val) α
      rw [← AlgHom.mul_apply, ← pow_add, hsum, hpow, hpow]
      exact heq.symm
    have hdvd := (hperiod _).1 hfixed
    have hzero : j.val - i.val = 0 :=
      Nat.eq_zero_of_dvd_of_lt hdvd ((Nat.sub_le _ _).trans_lt j.isLt)
    apply Fin.ext
    simpa only [hzero, add_zero] using hsum
  have hinj : Function.Injective conjugate := by
    intro i j heq
    rcases le_total i j with hle | hle
    · exact hordered i j hle heq
    · exact (hordered j i hle heq.symm).symm
  refine ⟨hinj, ?_, ?_⟩
  · change Set.range conjugate = Set.range (fun i : ℕ => α ^ (p ^ i))
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact ⟨i.val, rfl⟩
    · rintro _ ⟨i, rfl⟩
      let d := P.natDegree
      refine ⟨⟨i % d, Nat.mod_lt _ hP.natDegree_pos⟩, ?_⟩
      change α ^ (p ^ (i % d)) = α ^ (p ^ i)
      have hmultiple : (Φ ^ (d * (i / d))) α = α :=
        (hperiod _).2 (dvd_mul_right _ _)
      rw [← hpow, ← hpow]
      calc
        (Φ ^ (i % d)) α = (Φ ^ (i % d + d * (i / d))) α := by
          rw [pow_add, AlgHom.mul_apply, hmultiple]
        _ = (Φ ^ i) α := by rw [Nat.mod_add_div]
  · change P.map (algebraMap (ZMod p) L) = ∏ i, (X - C (conjugate i))
    apply eq_of_monic_of_dvd_of_natDegree_le
      (monic_prod_X_sub_C conjugate Finset.univ) (hmonic.map _)
    · apply Fintype.prod_dvd_of_coprime (pairwise_coprime_X_sub_C hinj)
      intro i
      apply dvd_iff_isRoot.mpr
      change (P.map (algebraMap (ZMod p) L)).eval (conjugate i) = 0
      rw [eval_map_algebraMap]
      change aeval (α ^ (p ^ i.val)) P = 0
      rw [← hpow, aeval_algHom_apply, hα, map_zero]
    · simp

theorem finiteFieldNorm : FiniteFieldNorm := by
  intro p n _ hn x
  have hprod := FiniteField.algebraMap_norm_eq_prod_pow (ZMod p) (GaloisField p n) x
  rw [GaloisField.finrank p hn, Nat.card_zmod] at hprod
  have hpow := FiniteField.algebraMap_norm_eq_pow (K := ZMod p) (x := x)
  rw [GaloisField.card p n hn, Nat.card_zmod] at hpow
  exact ⟨hprod, hprod.symm.trans hpow⟩

end OrdinaryV89.ApFrobenius
