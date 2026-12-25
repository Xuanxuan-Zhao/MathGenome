import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_07
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_07_Cofactors
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_07_Rank
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.Subresultant

open Polynomial
open scoped Classical

universe u v

private theorem exists_scalar_mul_of_dvd_of_natDegree_le {K : Type v} [Field K]
    {p q : K[X]} (hq : q ≠ 0) (hpq : p ∣ q) (hdeg : q.natDegree ≤ p.natDegree) :
    ∃ c : Kˣ, q = C (c : K) * p := by
  obtain ⟨r, hr⟩ := hpq
  have hp : p ≠ 0 := by
    rintro rfl
    exact hq (hr.trans (zero_mul _))
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hq (hr.trans (mul_zero _))
  rw [hr, natDegree_mul hp hr0] at hdeg
  obtain ⟨a, ha⟩ := natDegree_eq_zero.mp (show r.natDegree = 0 by omega)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hr0 (ha.symm.trans C_0)
  refine ⟨Units.mk0 a ha0, ?_⟩
  rw [hr, ← ha, mul_comm]
  rfl

private theorem normalize_eq_of_scalar_mul {K : Type v} [Field K] [DecidableEq K]
    {p q : K[X]} {c : Kˣ} (hq : q = C (c : K) * p) : normalize q = normalize p := by
  apply normalize_eq_normalize_iff_associated.mpr
  apply Associated.symm
  refine ⟨Units.map (C : K →+* K[X]).toMonoidHom c, ?_⟩
  rw [hq, mul_comm]
  rfl

open private coeff_subresultantPolynomial_low from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_07_Cofactors in
theorem gcdDetection : SubresultantSpec.gcdDetection.{u, v} := by
  intro R K _ _ _ _ _ f g hf hg hm hn
  dsimp only
  let φ := algebraMap R K
  let h := normalize (EuclideanDomain.gcd (f.map φ) (g.map φ))
  let d := h.natDegree
  change (∃ hd : d < g.natDegree, _) ∨ (d = g.natDegree ∧ _)
  have hφ := IsFractionRing.injective R K
  have hmap := Polynomial.map_injective φ hφ
  have hgK : g.map φ ≠ 0 := fun hz => hg (hmap (hz.trans (Polynomial.map_zero φ).symm))
  have hhg : h ∣ g.map φ := by
    dsimp [h]
    rw [normalize_dvd_iff]
    exact EuclideanDomain.gcd_dvd_right _ _
  have hdle := natDegree_le_of_dvd hhg hgK
  rw [natDegree_map_eq_of_injective hφ] at hdle
  by_cases hd : d < g.natDegree
  · left
    let D := subresultantPolynomial f g hm hd
    have hD : D ≠ 0 := by
      intro hz
      apply minorDet_gcdDegree_ne_zero (K := K) f g hf hg hm (d := d) rfl hd
      rw [← coeff_subresultantPolynomial_low f g hm hd, show subresultantPolynomial f g hm hd = 0 from hz,
        coeff_zero]
    have hDK : D.map φ ≠ 0 := fun hz => hD (hmap (hz.trans (Polynomial.map_zero φ).symm))
    have hdeg : (D.map φ).natDegree ≤ h.natDegree :=
      natDegree_map_le.trans (natDegree_le_iff_degree_le.mpr (degree_subresultantPolynomial_le f g hm hd))
    obtain ⟨c, hc⟩ := exists_scalar_mul_of_dvd_of_natDegree_le hDK
      (gcd_dvd_subresultantPolynomial K f g rfl rfl hm hd) hdeg
    refine ⟨hd, fun j hj => subresultantPolynomial_eq_zero_of_lt_gcd_degree
      K f g rfl rfl hm (hj.trans hd) hj, hD, ⟨c, hc⟩, ?_⟩
    exact (normalize_eq_of_scalar_mul hc).trans (normalize_idem _)
  · right
    have heq : d = g.natDegree := le_antisymm hdle (Nat.le_of_not_gt hd)
    have hdeg : (g.map φ).natDegree ≤ h.natDegree := by
      rw [natDegree_map_eq_of_injective hφ, ← heq]
    obtain ⟨c, hc⟩ := exists_scalar_mul_of_dvd_of_natDegree_le hgK hhg hdeg
    refine ⟨heq, fun j hj => subresultantPolynomial_eq_zero_of_lt_gcd_degree
      K f g rfl rfl hm hj (show j < d by simpa only [heq] using hj), ?_⟩
    exact ((normalize_eq_of_scalar_mul hc).trans (normalize_idem _)).symm

theorem gcdConstantRight : SubresultantSpec.gcdConstantRight.{u, v} := by
  intro R K _ _ _ _ _ f g hg hdeg
  let φ := algebraMap R K
  let h := EuclideanDomain.gcd (f.map φ) (g.map φ)
  have hφ := IsFractionRing.injective R K
  have hgK : g.map φ ≠ 0 := by
    intro hz
    exact hg ((Polynomial.map_injective φ hφ) (hz.trans (Polynomial.map_zero φ).symm))
  have hh : h ∣ g.map φ := EuclideanDomain.gcd_dvd_right _ _
  have hh0 : h ≠ 0 := by
    rintro hz
    exact hgK (zero_dvd_iff.mp (hz ▸ hh))
  have hd := natDegree_le_of_dvd hh hgK
  rw [natDegree_map_eq_of_injective hφ, hdeg] at hd
  exact (monic_normalize hh0).natDegree_eq_zero.mp
    (by rw [natDegree_normalize]; exact Nat.eq_zero_of_le_zero hd)

section CodedDeterminant

open Specs.GEO02.Arithmetic
open SubresultantSpec (ScalarCode determinantCode minorCode)

open private zeroCode oneCode sumCodes signCode from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_07
open private add_value mul_value neg_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
open private minorMatrix_apply coeff_subresultantPolynomial_low from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_07_Cofactors

variable {R : Type u} [CommRing R] (E : EffectiveRing R)

private theorem value_zeroCode : E.toScalarCoding.value (zeroCode E).val = 0 := by
  simp [zeroCode, ScalarCoding.value, E.zero_correct]

private theorem value_oneCode : E.toScalarCoding.value (oneCode E).val = 1 := by
  simp [oneCode, ScalarCoding.value, E.one_correct]

private theorem value_sumCodes (k : ℕ) (entries : Fin k → ScalarCode E) :
    E.toScalarCoding.value (sumCodes E k entries).val =
      ∑ i, E.toScalarCoding.value (entries i).val := by
  induction k with
  | zero => simp [sumCodes, value_zeroCode]
  | succ k ih => rw [sumCodes, add_value, ih, Fin.sum_univ_succ]

private theorem value_signCode (k : ℕ) :
    E.toScalarCoding.value (signCode E k).val = (-1) ^ k := by
  induction k with
  | zero => simp [signCode, value_oneCode]
  | succ k ih => simp [signCode, neg_value, ih, pow_succ]

private theorem value_determinantCode (k : ℕ) (A : Matrix (Fin k) (Fin k) (ScalarCode E)) :
    E.toScalarCoding.value (determinantCode E k A).val =
      (A.map fun c => E.toScalarCoding.value c.val).det := by
  induction k with
  | zero => rw [determinantCode, value_oneCode, Matrix.det_fin_zero]
  | succ k ih =>
    rw [determinantCode, value_sumCodes, Matrix.det_succ_row_zero]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_value, mul_value, value_signCode, ih]
    rfl

theorem effectiveCoefficient : SubresultantSpec.effectiveCoefficient.{u} := by
  intro R _ E f g F G hF hG m n j hm hj i
  rw [coeff_subresultantPolynomial_low f g hm hj i]
  unfold minorCode
  rw [value_determinantCode]
  change Matrix.det _ = Matrix.det (minorMatrix f g hm hj i)
  congr 1
  ext r c
  rw [Matrix.map_apply, Matrix.of_apply, minorMatrix_apply]
  have hcol : (if c.val + 1 < rowCount m n j then
      columnCount m n j - 1 - c.val else i.val) = (minorColumn hm hj i c).rev.val := by
    split
    · symm
      apply minorColumn_high_degree
      assumption
    · symm
      apply minorColumn_last_degree
      assumption
  rw [hcol]
  induction r using Fin.addCases <;>
    simp only [Fin.addCases_left, Fin.addCases_right, SubresultantSpec.rowPolynomial,
      coeff_X_pow_mul', apply_ite, hF, hG, value_zeroCode] <;> split_ifs <;> rfl

open SubresultantSpec (firstPrincipalIndex gcdFractionCodes)
open private isZero_iff univariate_coefficient from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01

private theorem coeff_normalize_map {K : Type v} [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] {p : R[X]} (hp : p ≠ 0) (k : ℕ) :
    (normalize (p.map (algebraMap R K))).coeff k =
      algebraMap R K (p.coeff k) / algebraMap R K p.leadingCoeff := by
  let φ := algebraMap R K
  have hφ := IsFractionRing.injective R K
  have hpK : p.map φ ≠ 0 := by
    intro hz
    exact hp ((Polynomial.map_injective φ hφ) (hz.trans (Polynomial.map_zero φ).symm))
  rw [normalize_apply, coe_normUnit_of_ne_zero hpK, coeff_mul_C, coeff_map,
    leadingCoeff_map_of_injective hφ, div_eq_mul_inv]

theorem effectiveGcd : SubresultantSpec.effectiveGcd.{u, v} := by
  intro R K _ _ _ _ _ E f g hf hg hm F G hF hG
  dsimp only
  let φ := algebraMap R K
  let h := normalize (EuclideanDomain.gcd (f.map φ) (g.map φ))
  let d := h.natDegree
  let m := f.natDegree
  let n := g.natDegree
  let test (j : ℕ) := !isZero E (minorCode E F G m n j (Fin.last j))
  have htest (j : ℕ) (hj : j < n) :
      (!test j) = true ↔ (subresultantPolynomial f g hm hj).coeff j = 0 := by
    simp only [test, Bool.not_not, isZero_iff]
    rw [effectiveCoefficient E f g F G hF hG hm hj (Fin.last j)]
    rfl
  have calculate (p : R[X]) (hp : p ≠ 0) (hpn : normalize (p.map φ) = h)
      (P : ℕ → ScalarCode E) (c : ScalarCode E)
      (hP : ∀ k, E.toScalarCoding.value (P k).val = p.coeff k)
      (hc : E.toScalarCoding.value c.val = p.leadingCoeff) :
      E.toScalarCoding.value c.val ≠ 0 ∧
        ∀ k, φ (E.toScalarCoding.value (P k).val) / φ (E.toScalarCoding.value c.val) =
          h.coeff k := by
    refine ⟨hc ▸ leadingCoeff_ne_zero.mpr hp, fun k => ?_⟩
    rw [hP, hc, ← hpn, coeff_normalize_map hp]
  by_cases hn : 0 < n
  · rcases gcdDetection (K := K) f g hf hg hm hn with
      ⟨hd, hlow, hD, _, hnorm⟩ | ⟨heq, hall, hnorm⟩
    · let D := subresultantPolynomial f g hm hd
      have htop : D.coeff d ≠ 0 := by
        rw [← show (Fin.last d).val = d from rfl,
          coeff_subresultantPolynomial_low f g hm hd]
        exact minorDet_gcdDegree_ne_zero (K := K) f g hf hg hm rfl hd
      have hscan : firstPrincipalIndex E F G m n = some d := by
        apply List.find?_range_eq_some.mpr
        refine ⟨?_, List.mem_range.mpr hd, fun j hj => ?_⟩
        · change test d = true
          cases ht : test d
          · exact False.elim (htop ((htest d hd).mp (by simp [ht])))
          · rfl
        · exact (htest j (hj.trans hd)).mpr (show (SubresultantSpec.subresultantPolynomial f g hm (hj.trans hd)).coeff j = 0 by
          rw [hlow j hj, coeff_zero])
      have hdeg : D.natDegree ≤ d :=
        natDegree_le_iff_degree_le.mpr (degree_subresultantPolynomial_le f g hm hd)
      have hdeg_eq : D.natDegree = d := le_antisymm hdeg (le_natDegree_of_ne_zero htop)
      change firstPrincipalIndex E F G m n = (if d < n then some d else none) ∧ _
      rw [ite_eq_left hd]
      refine ⟨hscan, ?_⟩
      unfold gcdFractionCodes
      rw [hscan]
      refine calculate D hD hnorm _ _ (fun k => ?_) ?_
      · change E.toScalarCoding.value
          (if hk : k < d + 1 then minorCode E F G m n d ⟨k, hk⟩ else zeroCode E).val =
            D.coeff k
        by_cases hk : k < d + 1
        · rw [dite_eq_left hk]
          exact effectiveCoefficient E f g F G hF hG hm hd ⟨k, hk⟩
        · have hk' : D.natDegree < k := by omega
          rw [dite_eq_right hk, value_zeroCode, coeff_eq_zero_of_natDegree_lt hk']
      · rw [effectiveCoefficient E f g F G hF hG hm hd (Fin.last d),
          leadingCoeff, hdeg_eq]
        rfl
    · have hscan : firstPrincipalIndex E F G m n = none := by
        apply List.find?_range_eq_none.mpr
        intro j hj
        exact (htest j hj).mpr (show (SubresultantSpec.subresultantPolynomial f g hm hj).coeff j = 0 by
          rw [hall j hj, coeff_zero])
      change firstPrincipalIndex E F G m n = (if d < n then some d else none) ∧ _
      change d = n at heq
      rw [ite_eq_right (by omega : ¬ d < n)]
      refine ⟨hscan, ?_⟩
      unfold gcdFractionCodes
      rw [hscan]
      exact calculate g hg hnorm.symm G (G n) hG (hG n)
  · have hn0 : n = 0 := by omega
    have hh : h = 1 := gcdConstantRight (K := K) f g hg hn0
    have hnorm : normalize (g.map φ) = h := by
      have hgK : g.map φ ≠ 0 := by
        intro hz
        exact hg ((Polynomial.map_injective φ (IsFractionRing.injective R K))
          (hz.trans (Polynomial.map_zero φ).symm))
      rw [hh]
      apply (monic_normalize hgK).natDegree_eq_zero.mp
      rwa [natDegree_normalize, natDegree_map_eq_of_injective (IsFractionRing.injective R K)]
    have hscan : firstPrincipalIndex E F G m n = none := by
      rw [hn0]
      rfl
    change firstPrincipalIndex E F G m n = (if d < n then some d else none) ∧ _
    rw [ite_eq_right (by omega : ¬ d < n)]
    refine ⟨hscan, ?_⟩
    unfold gcdFractionCodes
    rw [hscan]
    exact calculate g hg hnorm G (G n) hG (hG n)

private def sparseCoefficient (order : StorageOrder 1) (s : SparseStorage 1)
    (hs : s.Valid E.toScalarCoding order) (k : ℕ) : ScalarCode E :=
  ⟨coefficient E (fun _ => k) s,
    (GEO02.Arithmetic.coefficientExact E order s (fun _ => k) hs).1⟩

/-- The same evaluator applied to finite sparse storage. -/
def sparseGcdFractionCodes (order : StorageOrder 1) (s t : SparseStorage 1)
    (hs : s.Valid E.toScalarCoding order) (ht : t.Valid E.toScalarCoding order) :
    (ℕ → ScalarCode E) × ScalarCode E :=
  gcdFractionCodes E (sparseCoefficient E order s hs) (sparseCoefficient E order t ht)
    (Specs.GEO02.Arithmetic.natDegree s) (Specs.GEO02.Arithmetic.natDegree t)

theorem sparseGcdFractionCodes_exact {K : Type v} [IsDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] (order : StorageOrder 1) (s t : SparseStorage 1)
    (hs : s.Valid E.toScalarCoding order) (ht : t.Valid E.toScalarCoding order)
    (hf : s.denoteUnivariate E.toScalarCoding ≠ 0)
    (hg : t.denoteUnivariate E.toScalarCoding ≠ 0)
    (hm : Specs.GEO02.Arithmetic.natDegree t ≤ Specs.GEO02.Arithmetic.natDegree s) :
    let φ := algebraMap R K
    let h := normalize (EuclideanDomain.gcd ((s.denoteUnivariate E.toScalarCoding).map φ)
      ((t.denoteUnivariate E.toScalarCoding).map φ))
    let out := sparseGcdFractionCodes E order s t hs ht
    E.toScalarCoding.value out.2.val ≠ 0 ∧
      ∀ k, φ (E.toScalarCoding.value (out.1 k).val) /
        φ (E.toScalarCoding.value out.2.val) = h.coeff k := by
  have hds := (GEO02.Arithmetic.univariateDegreeExact E order s hs).1
  have hdt := (GEO02.Arithmetic.univariateDegreeExact E order t ht).1
  have hm' := hds ▸ hdt ▸ hm
  have h := (effectiveGcd (K := K) E _ _ hf hg hm'
    (sparseCoefficient E order s hs) (sparseCoefficient E order t ht)
    (univariate_coefficient E order s hs) (univariate_coefficient E order t ht)).2
  simpa only [sparseGcdFractionCodes, hds, hdt] using h

end CodedDeterminant

end JointGeometry.Subresultant
