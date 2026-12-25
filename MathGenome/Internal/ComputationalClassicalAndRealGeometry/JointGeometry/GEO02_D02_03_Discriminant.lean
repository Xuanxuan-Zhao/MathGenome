import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_03_Discriminant
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Polynomial.FieldDivision

namespace JointGeometry.GEO02_D02_03_Discriminant

open Polynomial
open scoped TensorProduct nonZeroDivisors

theorem powerBasis : Specs.powerBasis := by
  intro F hF
  exact ⟨(AdjoinRoot.powerBasis' hF).basis, (AdjoinRoot.powerBasis' hF).basis_eq_pow⟩

theorem coordinateDomain : Specs.coordinateDomain := by
  intro F hF
  exact AdjoinRoot.isDomain_of_prime hF.prime

private theorem monic_discr_eq {R : Type*} [CommRing R] {F : R[X]} (hF : F.Monic)
    (hd : 0 < F.natDegree) :
    F.discr = (-1) ^ (F.natDegree * (F.natDegree - 1) / 2) *
      F.resultant F.derivative F.natDegree (F.natDegree - 1) := by
  have hs : ((-1 : R) ^ (F.natDegree * (F.natDegree - 1) / 2)) *
      (-1) ^ (F.natDegree * (F.natDegree - 1) / 2) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [resultant_deriv (natDegree_pos_iff_degree_pos.mp hd), hF.leadingCoeff,
    mul_one, ← mul_assoc, hs, one_mul]

theorem discriminantFormula : Specs.discriminantFormula := by
  intro F hF hd
  exact monic_discr_eq hF hd

private theorem discr_ne_zero (F : Specs.PlanePolynomial) (hF : F.Monic)
    (hirr : Irreducible F) (hd : 0 < F.natDegree) : F.discr ≠ 0 := by
  let K := FractionRing ℚ[X]
  let φ : ℚ[X] →+* K := algebraMap _ _
  have hφ : Function.Injective φ := IsFractionRing.injective _ _
  have hi : Irreducible (F.map φ) :=
    (hF.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hirr
  have hr : (F.map φ).resultant (F.map φ).derivative ≠ 0 := by
    intro hz
    exact (resultant_eq_zero_iff.mp hz).2 ((separable_def _).mp hi.separable)
  rw [monic_discr_eq hF hd]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) fun hz ↦ hr ?_
  change (F.map φ).resultant (F.map φ).derivative (F.map φ).natDegree
    (F.map φ).derivative.natDegree = 0
  rw [natDegree_derivative, natDegree_map_eq_of_injective hφ,
    derivative_map, resultant_map_map, hz, map_zero]

theorem discriminantNonzero : Specs.discriminantNonzero := by
  intro F hF hirr hd
  have hdeg := natDegree_pos_iff_degree_pos.mp hd
  exact fun hz ↦ discr_ne_zero F hF hirr hd
    (AdjoinRoot.of.injective_of_degree_ne_zero hdeg.ne' (hz.trans (map_zero _).symm))

private theorem standardEtale_away_discr {R : Type*} [CommRing R] (F : R[X])
    (hF : F.Monic) (hd : 0 < F.natDegree) :
    Algebra.IsStandardEtale R (Localization.Away (algebraMap R (AdjoinRoot F) F.discr)) := by
  obtain ⟨p, q, _, _, hpq⟩ := exists_mul_add_mul_eq_C_resultant F F.derivative
    le_rfl (natDegree_derivative_le F) (Or.inl hd.ne')
  let c : R := (-1) ^ (F.natDegree * (F.natDegree - 1) / 2)
  let P : StandardEtalePair R :=
    ⟨F, hF, C F.discr, C c * q, C c * p, 1, by
      rw [pow_one, monic_discr_eq hF hd, map_mul, ← hpq, mul_add]
      change F.derivative * (C c * q) + F * (C c * p) =
        C c * (F * p) + C c * (F.derivative * q)
      ac_rfl⟩
  exact Algebra.IsStandardEtale.of_equiv P.equivAwayAdjoinRoot

private theorem base_dvd_of_integral {R A : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] {z : A}
    (hz : z ≠ 0) (hi : IsIntegral R z) : ∃ r : R, r ≠ 0 ∧ z ∣ algebraMap R A r := by
  refine ⟨(minpoly R z).coeff 0, ?_, ?_⟩
  · intro hc
    obtain ⟨q, hq⟩ := X_dvd_iff.mpr hc
    have hqu : IsUnit q :=
      ((minpoly.irreducible hi).isUnit_or_isUnit hq).resolve_left not_isUnit_X
    have he := congrArg (aeval z) hq
    rw [minpoly.aeval, map_mul, aeval_X] at he
    exact hz ((mul_eq_zero.mp he.symm).resolve_right (hqu.map (aeval z)).ne_zero)
  ·
    have he : ((minpoly R z).map (algebraMap R A)).IsRoot z := by
      simp [Polynomial.IsRoot, eval_map, ← aeval_def, minpoly.aeval]
    simpa using he.dvd_coeff_zero

private theorem fractionRing_tensor_away {R A : Type*} [CommRing R] [IsDomain R]
    [CommRing A] [IsDomain A] [Algebra R A] [FaithfulSMul R A]
    [Algebra.IsIntegral R A] {d : A} (hd : d ≠ 0) :
    IsFractionRing (Localization.Away d)
      (Localization.Away d ⊗[R] FractionRing R) := by
  let S := Localization.Away d
  let T := S ⊗[R] FractionRing R
  let M := Algebra.algebraMapSubmonoid S R⁰
  have hpow : Submonoid.powers d ≤ A⁰ := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (pow_ne_zero n hd)
  have hinj : Function.Injective (algebraMap A S) := IsLocalization.injective S hpow
  have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors S hpow
  have : IsLocalization M T := IsLocalization.tensor (FractionRing R) R⁰
  have hRS : Function.Injective (algebraMap R S) := by
    rw [IsScalarTower.algebraMap_eq R A S]
    exact hinj.comp (FaithfulSMul.algebraMap_injective R A)
  apply IsLocalization.isLocalization_of_is_exists_mul_mem (S := T) M S⁰
  · rintro _ ⟨r, hr, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun e ↦ (mem_nonZeroDivisors_iff_ne_zero.mp hr)
        (hRS (e.trans (map_zero _).symm)))
  · intro z
    obtain ⟨⟨y, s⟩, hy⟩ := IsLocalization.surj (Submonoid.powers d) z.1
    have hy0 : y ≠ 0 := by
      intro hy0
      have he : z.1 * algebraMap A S s = 0 := by simpa [hy0] using hy
      exact (mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp z.2)
        (IsLocalization.map_units S s).ne_zero) he
    obtain ⟨r, hr, b, hb⟩ := base_dvd_of_integral (R := R) hy0 (Algebra.IsIntegral.isIntegral y)
    refine ⟨algebraMap A S b * algebraMap A S s, r, mem_nonZeroDivisors_iff_ne_zero.mpr hr, ?_⟩
    change algebraMap R S r = (algebraMap A S b * algebraMap A S s) * z.1
    rw [IsScalarTower.algebraMap_apply R A S, hb, map_mul, mul_assoc,
      mul_comm (algebraMap A S s), hy, mul_comm]

private theorem integrallyClosed_of_standardEtale {R S : Type*}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing S] [Algebra R S]
    [Algebra.IsStandardEtale R S] [IsFractionRing S (S ⊗[R] FractionRing R)] :
    IsIntegrallyClosed S := by
  apply (isIntegrallyClosed_iff (S ⊗[R] FractionRing R)).mpr
  intro z hz
  have hm := mem_adjoin_map_integralClosure_of_isStandardEtale z hz
  rw [IsIntegrallyClosed.integralClosure_eq_bot R (FractionRing R), Algebra.map_bot] at hm
  have hle : Algebra.adjoin S (↑(⊥ : Subalgebra R (S ⊗[R] FractionRing R)) :
      Set (S ⊗[R] FractionRing R)) ≤ ⊥ := by
    apply Algebra.adjoin_le
    intro x hx
    obtain ⟨r, rfl⟩ := Algebra.mem_bot.mp hx
    exact Algebra.mem_bot.mpr ⟨algebraMap R S r, (IsScalarTower.algebraMap_apply R S _ r).symm⟩
  exact Algebra.mem_bot.mp (hle hm)

theorem normalAwayDiscriminant : Specs.normalAwayDiscriminant := by
  intro F hF hirr hd
  let : IsDomain (AdjoinRoot F) := coordinateDomain F hirr
  have : FaithfulSMul ℚ[X] (AdjoinRoot F) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (AdjoinRoot.of.injective_of_degree_ne_zero (natDegree_pos_iff_degree_pos.mp hd).ne')
  have : Module.Finite ℚ[X] (AdjoinRoot F) := hF.finite_adjoinRoot
  have : Algebra.IsStandardEtale ℚ[X] (Localization.Away (Specs.discriminantImage F)) :=
    standardEtale_away_discr F hF hd
  have := fractionRing_tensor_away (R := ℚ[X]) (discriminantNonzero F hF hirr hd)
  exact integrallyClosed_of_standardEtale (R := ℚ[X])

open Specs in
private theorem denote_flatMap {α : Type*} (l : List α) (f : α → CoefficientCode) :
    denoteCoefficient (l.flatMap f) = (l.map fun a ↦ denoteCoefficient (f a)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, denoteCoefficient,
      List.map_append, List.sum_append] at ih ⊢
    rw [ih]

open Specs in
private theorem denote_mulCode (p q : CoefficientCode) :
    denoteCoefficient (mulCode p q) = denoteCoefficient p * denoteCoefficient q := by
  rw [mulCode, denote_flatMap]
  have h (a : ℕ × ℚ) :
      denoteCoefficient (q.map fun b ↦ (a.1 + b.1, a.2 * b.2)) =
        monomial a.1 a.2 * denoteCoefficient q := by
    simp only [denoteCoefficient, List.map_map]
    change (q.map fun b ↦ monomial (a.1 + b.1) (a.2 * b.2)).sum = _
    simp_rw [← monomial_mul_monomial]
    exact List.sum_map_mul_left _ _ _
  simp_rw [h]
  exact List.sum_map_mul_right _ _ _

open Specs in
private theorem denote_signCode (n : ℕ) :
    denoteCoefficient (signCode n) = (-1 : ℚ[X]) ^ n := by
  simp [denoteCoefficient, signCode, monomial_zero_left]

open Specs in
private theorem denote_detCode (n : ℕ) (a : Fin n → Fin n → CoefficientCode) :
    denoteCoefficient (detCode n a) = Matrix.det (Matrix.of fun i j ↦ denoteCoefficient (a i j)) := by
  induction n with
  | zero => simp [detCode, denoteCoefficient, monomial_zero_left, Matrix.det_fin_zero]
  | succ n ih =>
    rw [detCode, denote_flatMap, ← List.ofFn_eq_map, List.sum_ofFn, Matrix.det_succ_column_zero]
    simp only [denote_mulCode, denote_signCode, ih, Matrix.submatrix, Matrix.of_apply]

open Specs in
private theorem denote_coefficientCode (F : PlanePolynomial) {d : ℕ}
    (f : Fin (d + 1) → CoefficientCode) (hd : F.natDegree = d)
    (hf : ∀ i, denoteCoefficient (f i) = F.coeff i) (k : ℕ) :
    denoteCoefficient (coefficientCode f k) = F.coeff k := by
  unfold coefficientCode
  split
  · exact hf ⟨k, ‹_›⟩
  · simp [denoteCoefficient, coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < k)]

open Specs in
private theorem denote_sylvesterCode (F : PlanePolynomial) {d : ℕ}
    (f : Fin (d + 1) → CoefficientCode) (hd : F.natDegree = d)
    (hf : ∀ i, denoteCoefficient (f i) = F.coeff i) :
    (fun i j ↦ denoteCoefficient (sylvesterCode d f i j) :
      Matrix (Fin (d + (d - 1))) (Fin (d + (d - 1))) ℚ[X]) =
      F.sylvester F.derivative d (d - 1) := by
  apply Matrix.ext
  intro i j
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvesterCode, sylvester, Matrix.of_apply, Fin.addCases_left, Set.mem_Icc]
    split
    · rw [denote_mulCode, denote_coefficientCode F f hd hf, coeff_derivative]
      simp [denoteCoefficient, monomial_zero_left, mul_comm]
    · rfl
  | right j =>
    simp only [sylvesterCode, sylvester, Matrix.of_apply, Fin.addCases_right, Set.mem_Icc]
    split
    · exact denote_coefficientCode F f hd hf _
    · rfl

/-- An executable discriminant on the finite rational coefficient lists. -/
def computeDiscriminant : Specs.computeDiscriminantType := Specs.computeDiscriminantValue

theorem discriminantComputation : Specs.discriminantComputation := by
  intro F d f hF hd hp hf
  rw [Specs.computeDiscriminantValue, denote_mulCode, denote_signCode, denote_detCode,
    denote_sylvesterCode F f hd hf, discriminantFormula F hF (hd.symm ▸ hp), hd]
  rfl

end JointGeometry.GEO02_D02_03_Discriminant
