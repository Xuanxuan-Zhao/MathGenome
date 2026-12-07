import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveDehomogenization
import Mathlib.RingTheory.Ideal.Quotient.Defs

namespace SchemeFoundations.ProjectiveDehomogenization

noncomputable section

universe u

open MvPolynomial
open LaurentPolynomial (T)

attribute [local instance] MvPolynomial.gradedAlgebra

open Specs.SchemeFoundations.ProjectiveDehomogenization (coordinate polynomialToLaurent ratio)

export Specs.SchemeFoundations.ProjectiveDehomogenization
  (PolynomialRing Coordinates Localized DegreeZero fraction)

abbrev dehomogenize := @Specs.SchemeFoundations.ProjectiveDehomogenization.dehomogenize
abbrev dehomogenizedIdeal :=
  @Specs.SchemeFoundations.ProjectiveDehomogenization.dehomogenizedIdeal
abbrev toLaurent := @Specs.SchemeFoundations.ProjectiveDehomogenization.toLaurent
abbrev ratios := @Specs.SchemeFoundations.ProjectiveDehomogenization.ratios

variable (A : Type u) [CommRing A] {n : ℕ} (i : Fin (n + 1))

local notation "P" => PolynomialRing A n
local notation "Q" => Coordinates A i
local notation "L" => Localized A i
local notation "LC" => LaurentPolynomial.C

@[simp] theorem toLaurent_algebraMap (H : P) :
    toLaurent A i (algebraMap P L H) = polynomialToLaurent A i H := by
  simp [Specs.SchemeFoundations.ProjectiveDehomogenization.toLaurent,
    IsLocalization.Away.liftAlgHom_apply]

@[simp] theorem dehomogenize_X (j : Fin (n + 1)) :
    dehomogenize A i (X j) = coordinate A i j :=
  aeval_X _ _

@[simp] theorem toLaurentVariable :
    toLaurent A i (algebraMap P L (X i)) = T 1 := by
  simp [polynomialToLaurent, coordinate]

private theorem polynomialToLaurent_homogeneous (H : P) (d : ℕ) (hH : H.IsHomogeneous d) :
    polynomialToLaurent A i H = LC (dehomogenize A i H) * T d := by
  classical
  have hmon (s : Fin (n + 1) →₀ ℕ) (hs : s ∈ H.support) :
      polynomialToLaurent A i (monomial s (H.coeff s)) =
        LC (dehomogenize A i (monomial s (H.coeff s))) * T d := by
    have hd := hH.degree_eq_sum_deg_support hs
    change aeval (fun j ↦ LC (coordinate A i j) * T 1)
      (monomial s (H.coeff s)) = LC (aeval (coordinate A i)
        (monomial s (H.coeff s))) * T d
    simp only [aeval_monomial, LaurentPolynomial.algebraMap_apply, Finsupp.prod, map_mul,
      map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
    rw [Finset.prod_pow_eq_pow_sum, ← hd, LaurentPolynomial.T_pow, mul_one, mul_assoc]
  conv_lhs => rw [H.as_sum]
  rw [map_sum, Finset.sum_congr rfl hmon, ← Finset.sum_mul, ← map_sum, ← map_sum, ← H.as_sum]

theorem toLaurentHomogeneous (H : P) (d : ℕ) (hH : H.IsHomogeneous d) :
    toLaurent A i (algebraMap P L H) = LC (dehomogenize A i H) * T d := by
  rw [toLaurent_algebraMap, polynomialToLaurent_homogeneous A i H d hH]

private theorem fraction_spec (H : P) (m : ℕ) :
    fraction A i H m * algebraMap P L (X i ^ m) = algebraMap P L H :=
  IsLocalization.mk'_spec _ _ _

theorem toLaurent_fraction (H : P) (m : ℕ) :
    toLaurent A i (fraction A i H m) = polynomialToLaurent A i H * T (-(m : ℤ)) := by
  have h := congrArg (toLaurent A i) (fraction_spec A i H m)
  simp only [map_mul] at h
  rw [map_pow, map_pow, toLaurentVariable, toLaurent_algebraMap,
    LaurentPolynomial.T_pow, mul_one] at h
  calc
    toLaurent A i (fraction A i H m) =
        toLaurent A i (fraction A i H m) * T (m : ℤ) * T (-(m : ℤ)) := by
      rw [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one]
    _ = _ := by rw [h]

theorem toLaurentHomogeneousFraction (H : P) (d m : ℕ) (hH : H.IsHomogeneous d) :
    toLaurent A i (fraction A i H m) =
      LC (dehomogenize A i H) * T ((d : ℤ) - m) := by
  rw [toLaurent_fraction, polynomialToLaurent_homogeneous A i H d hH,
    LaurentPolynomial.mul_T_assoc, sub_eq_add_neg]

theorem ratioValue (j : {j : Fin (n + 1) // j ≠ i}) :
    (ratios A i (X j)).val = fraction A i (X j.1) 1 := by
  change (aeval (ratio A i) (X j)).val = _
  rw [aeval_X]
  change Localization.mk (X j.1) _ = _
  rw [Localization.mk_eq_mk']
  rfl

private def ratiosToLocalized : Q →+* L :=
  (algebraMap (DegreeZero A i) L).comp (ratios A i).toRingHom

private theorem ratiosToLocalized_C (a : A) :
    ratiosToLocalized A i (C a) = algebraMap P L (C a) := by
  change (aeval (ratio A i) (C a)).val = _
  rw [aeval_C]
  change Localization.mk (C a : P) 1 = _
  rw [Localization.mk_eq_mk', IsLocalization.mk'_one]

private theorem ratiosToLocalized_X (j : {j : Fin (n + 1) // j ≠ i}) :
    ratiosToLocalized A i (X j) = fraction A i (X j.1) 1 :=
  ratioValue A i j

private theorem toLaurent_comp_ratios :
    (toLaurent A i).toRingHom.comp (ratiosToLocalized A i) =
      (LC : Q →+* LaurentPolynomial Q) := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp [ratiosToLocalized_C, polynomialToLaurent,
      LaurentPolynomial.algebraMap_apply]
  · intro j
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, ratiosToLocalized_X]
    simpa [coordinate, j.2] using
      toLaurentHomogeneousFraction A i (X j.1) 1 1 (isHomogeneous_X A j.1)

theorem toLaurentRatios (q : Q) : toLaurent A i (ratios A i q).val = LC q :=
  DFunLike.congr_fun (toLaurent_comp_ratios A i) q

private theorem laurentC_injective {B : Type*} [CommRing B] :
    Function.Injective (LC : B →+* LaurentPolynomial B) := by
  intro a b h
  simpa using congrArg (fun p : LaurentPolynomial B ↦ p.coeff 0) h

private theorem degreeZero_value (v : DegreeZero A i) :
    ∃ (H : P) (m : ℕ), H.IsHomogeneous m ∧ v.val = fraction A i H m := by
  obtain ⟨m, H, hH, rfl⟩ := HomogeneousLocalization.Away.mk_surjective _
    (show (X i : P) ∈ homogeneousSubmodule (Fin (n + 1)) A 1 from isHomogeneous_X A i) v
  refine ⟨H, m, ?_, ?_⟩
  · have hm : m • (1 : ℕ) = m := by simp
    rw [hm] at hH
    exact hH
  · rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
    rfl

private def invertedVariable : Lˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := L) (X i : P)).unit

private def fromLaurent : LaurentPolynomial Q →+* L :=
  LaurentPolynomial.eval₂ (ratiosToLocalized A i) (invertedVariable A i)

private theorem fromLaurent_leftInverse : Function.LeftInverse (fromLaurent A i) (toLaurent A i) := by
  have h : (fromLaurent A i).comp (toLaurent A i).toRingHom = RingHom.id L := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X i : P))
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [fromLaurent, polynomialToLaurent, LaurentPolynomial.algebraMap_apply,
        ratiosToLocalized_C]
    · intro j
      have hT : fromLaurent A i (T 1) = algebraMap P L (X i) := by
        simp [fromLaurent, invertedVariable]
      change fromLaurent A i (toLaurent A i (algebraMap P L (X j))) =
        algebraMap P L (X j)
      rw [toLaurent_algebraMap, polynomialToLaurent, aeval_X, map_mul, hT]
      by_cases hj : j = i
      · simp [hj, coordinate]
      · rw [coordinate, dite_eq_right hj]
        rw [show fromLaurent A i (LC (X ⟨j, hj⟩)) = fraction A i (X j) 1 by
          exact (LaurentPolynomial.eval₂_C ..).trans (ratiosToLocalized_X A i ⟨j, hj⟩)]
        simpa only [pow_one] using fraction_spec A i (X j) 1
  exact DFunLike.congr_fun h

/-- Every Laurent monomial comes from a homogeneous fraction of the corresponding degree. -/
private theorem exists_homogeneous_fraction (q : Q) (z : ℤ) :
    ∃ (H : P) (d m : ℕ), H.IsHomogeneous d ∧ (d : ℤ) - m = z ∧
      toLaurent A i (fraction A i H m) = LC q * T z := by
  obtain ⟨H, m, hH, hval⟩ := degreeZero_value A i (ratios A i q)
  have hq : dehomogenize A i H = q := by
    apply laurentC_injective
    have h := toLaurentRatios A i q
    rw [hval, toLaurentHomogeneousFraction A i H m m hH, sub_self,
      LaurentPolynomial.T_zero, mul_one] at h
    exact h
  let a := z.toNat
  let b := (-z).toNat
  have hz : ((m + a : ℕ) : ℤ) - (m + b : ℕ) = z := by
    dsimp [a, b]
    omega
  have hHa : (H * X i ^ a).IsHomogeneous (m + a) :=
    hH.mul (isHomogeneous_X_pow i a)
  refine ⟨H * X i ^ a, m + a, m + b, hHa, hz, ?_⟩
  rw [toLaurentHomogeneousFraction A i _ _ _ hHa, hz, map_mul, map_pow, hq]
  simp [coordinate]

theorem toLaurentBijective : Function.Bijective (toLaurent A i) := by
  refine ⟨(fromLaurent_leftInverse A i).injective, ?_⟩
  intro p
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨y, rfl⟩ := hq
    exact ⟨x + y, map_add _ _ _⟩
  | C_mul_T z q =>
    obtain ⟨H, _, m, _, _, h⟩ := exists_homogeneous_fraction A i q z
    exact ⟨fraction A i H m, h⟩

/-- The algebra equivalence to Laurent polynomials, sending the chosen variable to T. -/
def laurentEquiv : L ≃ₐ[A] LaurentPolynomial Q :=
  AlgEquiv.ofBijective (toLaurent A i) (toLaurentBijective A i)

theorem gradedIdentification (x : L) (z : ℤ) :
    (∃ (H : P) (d m : ℕ), H.IsHomogeneous d ∧ (d : ℤ) - m = z ∧
      x = fraction A i H m) ↔
    ∃ q : Q, toLaurent A i x = LC q * T z := by
  constructor
  · rintro ⟨H, d, m, hH, rfl, rfl⟩
    exact ⟨dehomogenize A i H, toLaurentHomogeneousFraction A i H d m hH⟩
  · rintro ⟨q, hq⟩
    obtain ⟨H, d, m, hH, hz, h⟩ := exists_homogeneous_fraction A i q z
    exact ⟨H, d, m, hH, hz, (toLaurentBijective A i).injective (hq.trans h.symm)⟩

theorem ratiosBijective : Function.Bijective (ratios A i) := by
  refine ⟨?_, ?_⟩
  · intro p q h
    apply laurentC_injective
    rw [← toLaurentRatios A i p, ← toLaurentRatios A i q, h]
  · intro v
    obtain ⟨H, m, hH, hval⟩ := degreeZero_value A i v
    refine ⟨dehomogenize A i H, HomogeneousLocalization.val_injective _ ?_⟩
    apply (toLaurentBijective A i).injective
    rw [toLaurentRatios, hval, toLaurentHomogeneousFraction A i H m m hH, sub_self,
      LaurentPolynomial.T_zero, mul_one]

/-- The coordinate polynomial algebra identifies with the actual Proj chart ring. -/
def chartEquiv : Q ≃ₐ[A] DegreeZero A i :=
  AlgEquiv.ofBijective (ratios A i) (ratiosBijective A i)

private theorem dehomogenize_mem_dehomogenizedIdeal (J : Ideal P) {H : P} (hH : H ∈ J)
    {d : ℕ} (hd : H.IsHomogeneous d) :
    dehomogenize A i H ∈ dehomogenizedIdeal A i J :=
  Ideal.subset_span ⟨H, ⟨hH, d, hd⟩, rfl⟩

theorem localizedIdeal (J : Ideal P) (hJ : J.IsHomogeneous (homogeneousSubmodule _ A)) :
    (J.map (algebraMap P L)).map (toLaurent A i).toRingHom =
      (dehomogenizedIdeal A i J).map LC := by
  rw [Ideal.map_map]
  let f := (toLaurent A i).toRingHom.comp (algebraMap P L)
  let K := dehomogenizedIdeal A i J
  change J.map f = K.map LC
  refine le_antisymm ?_ ?_
  · obtain ⟨V, hV⟩ := (Ideal.IsHomogeneous.iff_exists _ _).mp hJ
    rw [hV, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨H, ⟨v, hv, rfl⟩, rfl⟩
    obtain ⟨d, hd⟩ := v.property
    have hvJ : (v : P) ∈ J := hV ▸ Ideal.subset_span ⟨v, hv, rfl⟩
    change toLaurent A i (algebraMap P L v) ∈ K.map LC
    rw [toLaurentHomogeneous A i v d hd]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem LC
      (dehomogenize_mem_dehomogenizedIdeal A i J hvJ hd))
  · rw [Ideal.map_le_iff_le_comap]
    change Ideal.span _ ≤ _
    rw [Ideal.span_le]
    rintro _ ⟨H, ⟨hH, d, hd⟩, rfl⟩
    change LC (dehomogenize A i H) ∈ J.map f
    have h := Ideal.mem_map_of_mem f hH
    change toLaurent A i (algebraMap P L H) ∈ J.map f at h
    rw [toLaurentHomogeneous A i H d hd] at h
    have hm := Ideal.mul_mem_right (T (-(d : ℤ))) (J.map f) h
    rwa [LaurentPolynomial.mul_T_assoc, add_neg_cancel, LaurentPolynomial.T_zero, mul_one] at hm

/-- Extension of a coefficient ideal consists of the Laurent polynomials
whose coefficients lie in the ideal. -/
theorem mem_laurentIdeal_iff {B : Type*} [CommRing B] (I : Ideal B)
    (p : LaurentPolynomial B) :
    p ∈ I.map LC ↔ ∀ z, p.coeff z ∈ I := by
  constructor
  · let f := AddMonoidAlgebra.mapRingHom ℤ (Ideal.Quotient.mk I)
    have hf : I.map LC ≤ RingHom.ker f := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      change f (LC a) = 0
      rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.mapRingHom_single,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha, AddMonoidAlgebra.single_zero]
    intro hp z
    have h := RingHom.mem_ker.mp (hf hp)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [f] using congrArg (fun g : LaurentPolynomial (B ⧸ I) ↦ g.coeff z) h
  · intro hp
    rw [← AddMonoidAlgebra.sum_coeff_single p]
    simp only [Finsupp.sum, LaurentPolynomial.single_eq_C_mul_T]
    exact Ideal.sum_mem _ fun z _ ↦ Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem LC (hp z))

theorem localizedIdealContraction (J : Ideal P)
    (hJ : J.IsHomogeneous (homogeneousSubmodule _ A)) :
    ((J.map (algebraMap P L)).map (toLaurent A i).toRingHom).comap LC =
      dehomogenizedIdeal A i J := by
  rw [localizedIdeal A i J hJ]
  apply le_antisymm
  · intro q hq
    have h := (mem_laurentIdeal_iff _ _).mp (Ideal.mem_comap.mp hq) 0
    simpa using h
  · exact Ideal.le_comap_map

/-- The ideal on the actual degree-zero chart, in the ratio coordinates. -/
theorem localizedIdealChart (J : Ideal P)
    (hJ : J.IsHomogeneous (homogeneousSubmodule _ A)) :
    (J.map (algebraMap P L)).comap (algebraMap (DegreeZero A i) L) =
      (dehomogenizedIdeal A i J).map (ratios A i).toRingHom := by
  let I := J.map (algebraMap P L)
  let f := (toLaurent A i).toRingHom
  let g := (ratios A i).toRingHom
  let K := dehomogenizedIdeal A i J
  have hf : (I.map f).comap f = I :=
    Ideal.comap_map_of_bijective f (toLaurentBijective A i)
  have hg : (K.map g).comap g = K :=
    Ideal.comap_map_of_bijective g (ratiosBijective A i)
  ext v
  obtain ⟨q, rfl⟩ := (ratiosBijective A i).surjective v
  change (ratios A i q).val ∈ I ↔ q ∈ (K.map g).comap g
  rw [hg, ← hf]
  change toLaurent A i (ratios A i q).val ∈ I.map f ↔ q ∈ K
  rw [toLaurentRatios]
  change q ∈ (I.map f).comap LC ↔ q ∈ K
  rw [localizedIdealContraction A i J hJ]

end

end SchemeFoundations.ProjectiveDehomogenization
