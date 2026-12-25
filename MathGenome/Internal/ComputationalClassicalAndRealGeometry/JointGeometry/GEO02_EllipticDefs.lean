import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_EllipticDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_PlaneCurve
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.UniqueFactorization

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace JointGeometry.ShortWeierstrass

abbrev weierstrass : Specs.JointGeometry.ShortWeierstrass.weierstrassType.{u} := @Specs.JointGeometry.ShortWeierstrass.weierstrass.{u}
abbrev Data : Specs.JointGeometry.ShortWeierstrass.DataType.{u} := @Specs.JointGeometry.ShortWeierstrass.Data.{u}
abbrev polynomial : Specs.JointGeometry.ShortWeierstrass.polynomialType.{u} := @Specs.JointGeometry.ShortWeierstrass.polynomial.{u}
abbrev planeCurve : Specs.JointGeometry.ShortWeierstrass.planeCurveType.{u} := @Specs.JointGeometry.ShortWeierstrass.planeCurve.{u}
abbrev scheme : Specs.JointGeometry.ShortWeierstrass.schemeType.{u} := @Specs.JointGeometry.ShortWeierstrass.scheme.{u}
abbrev structureMap : Specs.JointGeometry.ShortWeierstrass.structureMapType.{u} := @Specs.JointGeometry.ShortWeierstrass.structureMap.{u}
abbrev Point : Specs.JointGeometry.ShortWeierstrass.PointType.{u} := @Specs.JointGeometry.ShortWeierstrass.Point.{u}
abbrev coordinates : Specs.JointGeometry.ShortWeierstrass.coordinatesType.{u} := @Specs.JointGeometry.ShortWeierstrass.coordinates.{u}
abbrev specPoint : Specs.JointGeometry.ShortWeierstrass.specPointType.{u} := @Specs.JointGeometry.ShortWeierstrass.specPoint.{u}
abbrev origin : Specs.JointGeometry.ShortWeierstrass.originType.{u} := @Specs.JointGeometry.ShortWeierstrass.origin.{u}
abbrev Endomorphism : Specs.JointGeometry.ShortWeierstrass.EndomorphismType.{u} := @Specs.JointGeometry.ShortWeierstrass.Endomorphism.{u}
abbrev zeroMorphism : Specs.JointGeometry.ShortWeierstrass.zeroMorphismType.{u} := @Specs.JointGeometry.ShortWeierstrass.zeroMorphism.{u}
abbrev pullbackFunctionField : Specs.JointGeometry.ShortWeierstrass.pullbackFunctionFieldType.{u} := @Specs.JointGeometry.ShortWeierstrass.pullbackFunctionField.{u}
abbrev degree : Specs.JointGeometry.ShortWeierstrass.degreeType.{u} := @Specs.JointGeometry.ShortWeierstrass.degree.{u}
abbrev torsion : Specs.JointGeometry.ShortWeierstrass.torsionType.{u} := @Specs.JointGeometry.ShortWeierstrass.torsion.{u}
abbrev frobenius : Specs.JointGeometry.ShortWeierstrass.frobeniusType.{u} := @Specs.JointGeometry.ShortWeierstrass.frobenius.{u}

open Specs.SchemeFoundations.RelativeProjectiveSpace (grading affineProj)
open Specs.SchemeFoundations.ProjHomogeneousQuotients
  (quotientPiece quotientHom quotientMapValue irrelevant_le_map)
open Specs.SchemeFoundations.ProjAffineBaseChange (scalarToZero)
open HomogeneousLocalization
open private curveIdeal coordinateRing variableClass evalPoint evalPoint_variable from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_EllipticDefs

attribute [local instance] Classical.decEq MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k]

theorem specPoint_over_base : Specs.JointGeometry.ShortWeierstrass.SpecPointOverBase.{u} := by
  intro k _ E L _ _ P
  unfold Specs.JointGeometry.ShortWeierstrass.specPoint
  change
    (Spec.map _ ≫ Proj.awayι _ _ _ _) ≫
      (quotientMapValue (curveIdeal E) ≫
        Proj.toSpecZero (grading k 2) ≫ Spec.map (CommRingCat.ofHom (scalarToZero _))) = _
  simp only [Category.assoc, quotientMapValue]
  let i := Specs.JointGeometry.ShortWeierstrass.chartIndex P
  have hXi : X i ∈ grading k 2 1 := isHomogeneous_X k i
  have hi := Proj.awayι_comp_map_assoc (quotientHom (curveIdeal E))
    (irrelevant_le_map (curveIdeal E)) (by decide : 0 < 1) (X i)
    hXi (Proj.toSpecZero (grading k 2) ≫
      Spec.map (CommRingCat.ofHom (scalarToZero (grading k 2))))
  change Proj.awayι (quotientPiece (curveIdeal E)) (variableClass E i) _ _ ≫ _ = _ at hi
  rw [hi]
  erw [Proj.awayι_toSpecZero_assoc (grading k 2) (X i) hXi (by decide : 0 < 1)]
  simp only [← Spec.map_comp]
  erw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  have hu : IsUnit (evalPoint P (variableClass E i)) := by
    rw [evalPoint_variable, Specs.JointGeometry.ShortWeierstrass.coordinates_chartIndex]
    exact isUnit_one
  change
    IsLocalization.Away.lift (S := Localization.Away (variableClass E i))
      (g := evalPoint P) (variableClass E i) hu ((Away.map (quotientHom (curveIdeal E)) (X i)
        (fromZeroRingHom _ _ (scalarToZero _ a))).val) = algebraMap k L a
  change IsLocalization.Away.lift (S := Localization.Away (variableClass E i))
    (g := evalPoint P) (variableClass E i) hu
    ((Away.map (quotientHom (curveIdeal E)) (X i)
      (HomogeneousLocalization.mk ⟨0, scalarToZero (grading k 2) a, 1, one_mem _⟩)).val) = algebraMap k L a
  rw [Away.map, HomogeneousLocalization.map_mk, val_mk]
  change IsLocalization.Away.lift (S := Localization.Away (variableClass E i))
    (g := evalPoint P) (variableClass E i) hu (Localization.mk
      (Ideal.Quotient.mk (curveIdeal E).toIdeal (C a)) (1 : Submonoid.powers (variableClass E i))) =
    algebraMap k L a
  rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift_eq]
  exact MvPolynomial.eval₂Hom_C _ _ _

private theorem cubic_irreducible (A B : k) :
    Irreducible (polynomial A B) := by
  let e := MvPolynomial.finSuccEquiv k 2
  let R := MvPolynomial (Fin 2) k
  let c : R →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C (fun i => if i = 0 then Polynomial.X else 1)
  let p : Polynomial R := -(e (polynomial A B))
  have he0 : e (X 0) = Polynomial.X := finSuccEquiv_X_zero
  have he1 : e (X 1) = Polynomial.C (X 0) :=
    finSuccEquiv_X_succ (j := (0 : Fin 2))
  have he2 : e (X 2) = Polynomial.C (X 1) :=
    finSuccEquiv_X_succ (j := (1 : Fin 2))
  have heC (a : k) : e (C a) = Polynomial.C (C a) := by
    exact e.commutes a
  have hp : p = Polynomial.X ^ 3 +
      Polynomial.C (C A * X 1 ^ 2) * Polynomial.X +
      Polynomial.C (C B * X 1 ^ 3 - X 0 ^ 2 * X 1) := by
    change -(e (X 1 ^ 2 * X 2 - (X 0 ^ 3 + C A * X 0 * X 2 ^ 2 + C B * X 2 ^ 3))) = _
    simp only [map_sub, map_add, map_mul, map_pow, he0, he1, he2, heC]
    ring
  have hm : p.Monic := by
    rw [hp, add_assoc]
    apply Polynomial.monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      rw [Polynomial.degree_X]
      exact lt_of_le_of_lt (add_le_add_left Polynomial.degree_C_le 1) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have haff := (weierstrass A B).toAffine.irreducible_polynomial
  let sw : Polynomial (Polynomial k) ≃ₐ[k] Polynomial (Polynomial k) :=
    Polynomial.Bivariate.swap
  have hs (a : k) : sw (Polynomial.C (Polynomial.C a)) = Polynomial.C (Polynomial.C a) :=
    Polynomial.Bivariate.swap_C_C a
  have hsX : sw (Polynomial.C (Polynomial.X : Polynomial k)) = Polynomial.X :=
    Polynomial.Bivariate.swap_X
  have hsY : sw (Polynomial.X : Polynomial (Polynomial k)) = Polynomial.C Polynomial.X :=
    Polynomial.Bivariate.swap_Y
  have hq : p.map c = -(sw (weierstrass A B).toAffine.polynomial) := by
    rw [hp]
    have hc0 : c (X 0) = Polynomial.X := by
      dsimp only [c]
      rw [MvPolynomial.eval₂Hom_X', ite_eq_left rfl]
    have hc1 : c (X 1) = 1 := by
      dsimp only [c]
      rw [MvPolynomial.eval₂Hom_X', ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    have hcC (a : k) : c (C a) = Polynomial.C a := MvPolynomial.eval₂Hom_C _ _ _
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_sub, map_mul, map_pow, hc0, hc1, hcC,
      Polynomial.C_1, one_pow, mul_one]
    have hpoly : (weierstrass A B).toAffine.polynomial =
        Polynomial.X ^ 2 -
          ((Polynomial.C (Polynomial.X : Polynomial k)) ^ 3 +
            Polynomial.C (Polynomial.C A) * Polynomial.C Polynomial.X +
            Polynomial.C (Polynomial.C B)) := by
      simp [Specs.JointGeometry.ShortWeierstrass.weierstrass, WeierstrassCurve.Affine.polynomial,
        WeierstrassCurve.toAffine]
    rw [hpoly]
    simp only [map_sub, map_add, map_mul, map_pow, hsX, hsY, hs]
    ring
  have negAssoc {S : Type u} [Ring S] (x : S) : Associated (-x) x :=
    ⟨-1, by simp⟩
  have hmap : Irreducible (p.map c) := by
    rw [hq]
    exact (negAssoc (sw _)).irreducible_iff.mpr (haff.map sw.toMulEquiv)
  have hi : Irreducible p := Polynomial.Monic.irreducible_of_irreducible_map c p hm hmap
  exact (MulEquiv.irreducible_iff e.toMulEquiv).mp
    ((negAssoc (e (polynomial A B))).irreducible_iff.mp hi)

theorem scheme_integral : Specs.JointGeometry.ShortWeierstrass.SchemeIntegral.{u} := by
  intro k _ E
  let R := coordinateRing E
  let g := quotientPiece (curveIdeal E)
  change IsIntegral (Proj g)
  have hp : (curveIdeal E).toIdeal.IsPrime := by
    change (Ideal.span {polynomial E.A E.B}).IsPrime
    exact Ideal.span_singleton_prime (Specs.JointGeometry.ShortWeierstrass.polynomial_nonzero _ _)
      |>.2 (cubic_irreducible _ _).prime
  let : IsDomain R := Ideal.Quotient.isDomain _
  let P : ProjectiveSpectrum g :=
    ⟨⊥, Ideal.isPrime_bot, by
      intro h
      have hm : variableClass E 1 ∈ HomogeneousIdeal.irrelevant g :=
        HomogeneousIdeal.mem_irrelevant_of_mem g (by decide : 0 < 1)
          ⟨X 1, isHomogeneous_X k 1, rfl⟩
      have hz : variableClass E 1 = 0 := Ideal.mem_bot.mp (h hm)
      have hc := evalPoint_variable (0 : Point E k) 1
      rw [hz, map_zero] at hc
      exact zero_ne_one hc⟩
  have hP : IsGenericPoint (P : Proj g) Set.univ := by
    change closure ({P} : Set (ProjectiveSpectrum g)) = Set.univ
    rw [← ProjectiveSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      ProjectiveSpectrum.vanishingIdeal_singleton]
    exact ProjectiveSpectrum.zeroLocus_bot g
  apply (isIntegral_iff_irreducibleSpace_and_isReduced (Proj g)).mpr
  refine ⟨(irreducibleSpace_def _).mpr hP.isIrreducible, ?_⟩
  let cover := Proj.affineOpenCover g
  have h (i : cover.I₀) : _root_.IsReduced (Away g (i.2 : R)) :=
    isReduced_of_injective (algebraMap _ (Localization.Away (i.2 : R))) (val_injective _)
  let (i : cover.openCover.I₀) : IsReduced (cover.openCover.X i) :=
    (affine_isReduced_iff _).mpr (h i)
  exact IsReduced.of_openCover _ cover.openCover


instance (E : Data k) : IsIntegral (scheme E) := scheme_integral E

instance (E : Data k) : (weierstrass E.A E.B).IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr E.nonsingular⟩

@[simp] theorem origin_over_base (E : Data k) :
    origin E ≫ structureMap E = 𝟙 _ := by
  change specPoint (0 : Point E k) ≫ structureMap E = 𝟙 _
  simpa using specPoint_over_base (0 : Point E k)

private theorem specPoint_zero {E : Data k} (L : Type u) [Field L] [Algebra k L] :
    specPoint (0 : Point E L) = Spec.algebraMap k L ≫ origin E := by
  let z := variableClass E 1
  let g := quotientPiece (curveIdeal E)
  let φ := algebraMap k L
  have eval_compat : evalPoint (0 : Point E L) = φ.comp (evalPoint (0 : Point E k)) := by
    apply Ideal.Quotient.ringHom_ext
    apply MvPolynomial.ringHom_ext
    · intro a
      change eval₂Hom (algebraMap k L) _ (C a) =
        φ (eval₂Hom (algebraMap k k) _ (C a))
      simp only [eval₂Hom_C, Algebra.algebraMap_self, RingHom.id_apply, φ]
    · intro j
      change evalPoint (0 : Point E L) (variableClass E j) =
        φ (evalPoint (0 : Point E k) (variableClass E j))
      rw [evalPoint_variable, evalPoint_variable]
      fin_cases j <;> simp [Specs.JointGeometry.ShortWeierstrass.coordinates]
  let ev (F : Type u) [Field F] [Algebra k F] : Localization.Away z →+* F :=
    IsLocalization.Away.lift (g := evalPoint (0 : Point E F)) z (by
      rw [evalPoint_variable]
      exact isUnit_one)
  have loc_compat : ev L = φ.comp (ev k) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers z)
    apply RingHom.ext
    intro (a : coordinateRing E)
    change ev L (algebraMap (coordinateRing E) _ a) =
      φ (ev k (algebraMap (coordinateRing E) _ a))
    dsimp only [ev]
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    exact DFunLike.congr_fun eval_compat a
  let incl : Spec (.of (Away g z)) ⟶ scheme E :=
    Proj.awayι g z ⟨X 1, isHomogeneous_X k 1, rfl⟩ (by decide)
  change Spec.map (CommRingCat.ofHom ((ev L).comp (algebraMap _ _))) ≫ incl =
    Spec.algebraMap k L ≫ Spec.map (CommRingCat.ofHom ((ev k).comp (algebraMap _ _))) ≫ incl
  rw [loc_compat, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- The constant morphism to the group identity, with its action on field-valued points. -/
def zeroEndomorphism (E : Data k) : Endomorphism E where
  hom := zeroMorphism E
  over_base := by
    change (structureMap E ≫ origin E) ≫ structureMap E = structureMap E
    simp
  mapPoint _ := 0
  realizes := by
    intro L _ _ P
    change specPoint P ≫ (structureMap E ≫ origin E) = specPoint (0 : Point E L)
    rw [← Category.assoc, specPoint_over_base, specPoint_zero]

@[simp] theorem degree_zeroEndomorphism (E : Data k) : degree (zeroEndomorphism E) = 0 := by
  change Specs.JointGeometry.ShortWeierstrass.degree (zeroEndomorphism E) = 0
  have h : (zeroEndomorphism E).hom = zeroMorphism E := rfl
  rw [Specs.JointGeometry.ShortWeierstrass.degree, ite_eq_left h]

@[simp] theorem Endomorphism.fixes_origin {E : Data k} (f : Endomorphism E) :
    origin E ≫ f.hom = origin E := by
  have h := f.realizes k (0 : Point E k)
  rw [map_zero] at h
  exact h

@[simp] theorem mem_torsion {E : Data k} {ℓ : ℕ} {P : Point E (AlgebraicClosure k)} :
    P ∈ torsion E ℓ ↔ ℓ • P = 0 := Iff.rfl

@[simp] theorem frobenius_coordinates [Fintype k] {E : Data k}
    {L : Type u} [Field L] [Algebra k L] (P : Point E L) (i : Fin 3) :
    coordinates (frobenius E L P) i = coordinates P i ^ Fintype.card k := by
  change Specs.JointGeometry.ShortWeierstrass.coordinates (frobenius E L P) i =
    Specs.JointGeometry.ShortWeierstrass.coordinates P i ^ Fintype.card k
  cases P <;> fin_cases i <;>
    simp [frobenius, Specs.JointGeometry.ShortWeierstrass.frobenius,
      WeierstrassCurve.Affine.Point.map, Specs.JointGeometry.ShortWeierstrass.coordinates,
      Fintype.card_ne_zero]

end JointGeometry.ShortWeierstrass
