import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCF
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace JointGeometry.GEO13

open Polynomial Module IntermediateField
open Specs.JointGeometry.GEO13_RCF (imaginaryPolynomial)

noncomputable section

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

private theorem adjoinI_coordinates (z : AdjoinI R) :
    ∃ u v : R, z = algebraMap R (AdjoinI R) u + algebraMap R (AdjoinI R) v * i R := by
  have hm : (imaginaryPolynomial R).Monic := by
    exact monic_X_pow_add_C (1 : R) (by decide : (2 : ℕ) ≠ 0)
  let B := AdjoinRoot.powerBasis' hm
  have hd : B.dim = 2 := by
    change (imaginaryPolynomial R).natDegree = 2
    simp [imaginaryPolynomial]
  let b : Basis (Fin 2) R (AdjoinI R) := B.basis.reindex (finCongr hd)
  have hb (j : Fin 2) : b j = i R ^ j.val := by
    simp [b, B, i]
  use b.repr z 0, b.repr z 1
  simpa [Fin.sum_univ_two, hb, Algebra.smul_def] using (b.sum_repr z).symm

private theorem isSquare_adjoinI (hsq : ∀ x : R, 0 < x → IsSquare x) (z : AdjoinI R) :
    IsSquare z := by
  have sqrt (x : R) (hx : 0 ≤ x) : ∃ r : R, 0 ≤ r ∧ r ^ 2 = x := by
    rcases hx.eq_or_lt with h | h
    · exact ⟨0, le_rfl, by simp [← h]⟩
    · obtain ⟨r, hr⟩ := hsq x h
      exact ⟨|r|, abs_nonneg _, by rw [sq_abs, sq, ← hr]⟩
  obtain ⟨u, v, rfl⟩ := adjoinI_coordinates R z
  let f := algebraMap R (AdjoinI R)
  change IsSquare (f u + f v * i R)
  by_cases hv : v = 0
  · subst v
    simp only [map_zero, zero_mul, add_zero]
    rcases le_total 0 u with hu | hu
    · obtain ⟨s, _, hs⟩ := sqrt u hu
      exact ⟨f s, by rw [← sq, ← map_pow, hs]⟩
    · obtain ⟨s, _, hs⟩ := sqrt (-u) (neg_nonneg.mpr hu)
      refine ⟨f s * i R, ?_⟩
      rw [← sq, mul_pow, i_sq, ← map_pow, hs, map_neg]
      ring
  · obtain ⟨r, hr, hrs⟩ := sqrt (u ^ 2 + v ^ 2) (by positivity)
    have hru : |u| < r := by
      by_contra! h
      have hle := mul_self_le_mul_self hr h
      rw [← sq, ← sq, sq_abs, hrs] at hle
      exact (not_le_of_gt (lt_add_of_pos_right _ (sq_pos_of_ne_zero hv))) hle
    have hsarg : 0 < (r + u) / 2 := by
      have := (abs_lt.mp hru).1
      exact div_pos (by linarith) (by norm_num)
    obtain ⟨s, hs, hss⟩ := sqrt _ hsarg.le
    have hs0 : s ≠ 0 := by
      intro h
      exact hsarg.ne' (by simpa [h] using hss.symm)
    let t := v / (2 * s)
    have hst : 2 * s * t = v := by
      dsimp [t]
      field_simp
    have htt : t ^ 2 = (r - u) / 2 := by
      apply (mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (by norm_num) hs0)) :
        (2 * s) ^ 2 * t ^ 2 = (2 * s) ^ 2 * ((r - u) / 2) → _)
      calc
        _ = v ^ 2 := by rw [← mul_pow, hst]
        _ = _ := by
          have h : (2 * s) ^ 2 = 2 * (r + u) := by
            calc
              _ = 4 * s ^ 2 := by ring
              _ = _ := by rw [hss]; ring
          rw [h]
          linear_combination -hrs
    have hreal : s ^ 2 - t ^ 2 = u := by rw [hss, htt]; ring
    have hre := congrArg f hreal
    have him := congrArg f hst
    simp only [map_sub, map_mul, map_pow, map_ofNat] at hre him
    refine ⟨f s + f t * i R, ?_⟩
    rw [← sq]
    linear_combination -hre - i R * him - (f t)^2 * i_sq R

private theorem no_quadratic_extension (K L : Type*) [Field K] [Field L] [Algebra K L]
    [CharZero K] (hSq : ∀ x : K, IsSquare x) (h : finrank K L = 2) : False := by
  let : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by rw [h]; decide)
  have hn : ¬ Function.Surjective (algebraMap K L) := by
    intro hs
    have := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(algebraMap K L).injective, hs⟩
    omega
  change ¬ (∀ z, ∃ x, algebraMap K L x = z) at hn
  push Not at hn
  obtain ⟨z, hz⟩ := hn
  let p := minpoly K z
  have hint : IsIntegral K z := IsIntegral.of_finite K z
  have hp : p.natDegree = 2 := by
    have hle : p.natDegree ≤ 2 := h ▸ minpoly.natDegree_le z
    have hpos : 0 < p.natDegree := minpoly.natDegree_pos hint
    suffices p.natDegree ≠ 1 by omega
    intro h₁
    have hbot : K⟮z⟯ = ⊥ :=
      IntermediateField.finrank_eq_one_iff.mp ((adjoin.finrank hint).trans h₁)
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp (hbot ▸ mem_adjoin_simple_self K z)
    exact hz x hx
  have hmon : p.Monic := minpoly.monic hint
  have hlead : p.coeff 2 = 1 := hp ▸ hmon.coeff_natDegree
  obtain ⟨s, hs⟩ := hSq (discrim 1 (p.coeff 1) (p.coeff 0))
  obtain ⟨a, ha⟩ := exists_quadratic_eq_zero (one_ne_zero : (1 : K) ≠ 0) ⟨s, hs⟩
  have haroot : p.IsRoot a := by
    change p.eval a = 0
    rw [eval_eq_sum_range' (n := 3) (by omega)]
    simpa [Finset.sum_range_succ, hlead, sq, add_comm, add_left_comm] using ha
  have := natDegree_eq_of_degree_eq_some (degree_eq_one_of_irreducible_of_root
    (minpoly.irreducible hint) haroot)
  exact (by decide : (2 : ℕ) ≠ 1) (hp.symm.trans this)

private theorem fixedField_finrank (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (H : Subgroup Gal(L/K)) :
    finrank K (fixedField H) = H.index := by
  have h := finrank_mul_finrank K (fixedField H) L
  rw [finrank_fixedField_eq_card, ← IsGalois.card_aut_eq_finrank K L] at h
  have hi := H.card_mul_index
  have hpos : 0 < Nat.card H := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_right hpos (h.trans (by rw [← hi, mul_comm]))

private theorem finrank_eq_one_of_odd (K L : Type*) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L]
    (hOdd : ∀ p : K[X], Odd p.natDegree → ∃ x, p.IsRoot x)
    (h : Odd (finrank K L)) : finrank K L = 1 := by
  apply Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
  refine ⟨(algebraMap K L).injective, fun z ↦ ?_⟩
  have hz : IsIntegral K z := IsIntegral.of_finite K z
  have he := finrank_mul_finrank K K⟮z⟯ L
  rw [adjoin.finrank hz] at he
  rw [← he, Nat.odd_mul] at h
  obtain ⟨x, hx⟩ := hOdd _ h.1
  have hn := natDegree_eq_of_degree_eq_some
    (degree_eq_one_of_irreducible_of_root (minpoly.irreducible hz) hx)
  have hb := IntermediateField.finrank_eq_one_iff.mp ((adjoin.finrank hz).trans hn)
  exact IntermediateField.mem_bot.mp (hb ▸ mem_adjoin_simple_self K z)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem finrank_eq_one_of_galois (K L : Type*) [Field K] [Field L] [Algebra K L]
    [Algebra R K] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional R L] [IsGalois R L] [CharZero K]
    (hOdd : ∀ p : R[X], Odd p.natDegree → ∃ x, p.IsRoot x)
    (hSq : ∀ x : K, IsSquare x) : finrank K L = 1 := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P : Sylow 2 Gal(L/R) := Classical.arbitrary _
  have ho : Odd (finrank R (fixedField (P : Subgroup Gal(L/R)))) := by
    rw [fixedField_finrank]
    exact Nat.not_even_iff_odd.mp (fun h ↦ P.not_dvd_index (even_iff_two_dvd.mp h))
  have hP : (P : Subgroup Gal(L/R)) = ⊤ := by
    apply Subgroup.index_eq_one.mp
    rw [← fixedField_finrank]
    exact finrank_eq_one_of_odd R _ hOdd ho
  have hG : IsPGroup 2 Gal(L/R) := by
    have hh := P.isPGroup'
    rw [hP] at hh
    exact hh.of_equiv Subgroup.topEquiv
  let : FiniteDimensional K L := FiniteDimensional.right R K L
  let : IsGalois K L := IsGalois.tower_top_of_isGalois R K L
  have hGal : IsPGroup 2 Gal(L/K) :=
    hG.of_injective (AlgEquiv.restrictScalarsHom R : Gal(L/K) →* Gal(L/R))
      (AlgEquiv.restrictScalarsHom_injective R)
  by_contra hne
  have hd : 2 ∣ Nat.card Gal(L/K) := by
    rcases hGal.card_eq_or_dvd with hc | hc
    · exact (hne ((IsGalois.card_aut_eq_finrank K L).symm.trans hc)).elim
    · exact hc
  let : Group.IsNilpotent Gal(L/K) := hGal.isNilpotent
  obtain ⟨H, hH, _⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card hd
  exact no_quadratic_extension K (fixedField H) hSq ((fixedField_finrank K L H).trans hH)

/-- The forward implication of GEO13-C01-02 over an arbitrary ordered field. -/
theorem algClosedAdjoinI
    (hSq : ∀ x : R, 0 < x → IsSquare x)
    (hOdd : ∀ p : R[X], Odd p.natDegree → ∃ x, p.IsRoot x) :
    IsAlgClosed (AdjoinI R) := by
  let K := AdjoinI R
  let : FiniteDimensional R K :=
    (monic_X_pow_add_C (1 : R) (by decide : (2 : ℕ) ≠ 0)).finite_adjoinRoot
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap R K).injective
  change IsAlgClosed K
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  let S := p.SplittingField
  let : FiniteDimensional R S := FiniteDimensional.trans R K S
  let A := AlgebraicClosure S
  let L := IntermediateField.normalClosure R S A
  let : Algebra K L := ((algebraMap S L).comp (algebraMap K S)).toAlgebra
  let : IsScalarTower K S L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R K L := IsScalarTower.to₁₂₄ R K S L
  have hfin : finrank K L = 1 :=
    finrank_eq_one_of_galois R K L hOdd (isSquare_adjoinI R hSq)
  obtain ⟨z, hz⟩ := (SplittingField.splits p).exists_eval_eq_zero
    (by rw [degree_map]; exact degree_ne_of_natDegree_ne hp.natDegree_pos.ne')
  let z' : L := algebraMap S L z
  obtain ⟨x, hx⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hfin).2 z'
  refine ⟨x, (algebraMap K L).injective ?_⟩
  have hroot : aeval z p = 0 := by
    simpa [aeval_def, eval_map] using hz
  have hroot' : aeval z' p = 0 := by
    simpa [z', aeval_algHom_apply] using congrArg (IsScalarTower.toAlgHom K S L) hroot
  rw [map_zero, ← aeval_algebraMap_apply_eq_algebraMap_eval, hx]
  exact hroot'

/-- The forward implication in terms of Mathlib's real closed field class. -/
theorem algClosedAdjoinIOfRealClosed [IsRealClosed R] : IsAlgClosed (AdjoinI R) :=
  algClosedAdjoinI R (fun _ hx ↦ IsRealClosed.nonneg_iff_isSquare.mp hx.le)
    (fun _ h ↦ IsRealClosed.exists_isRoot_of_odd_natDegree h)

end

end JointGeometry.GEO13
