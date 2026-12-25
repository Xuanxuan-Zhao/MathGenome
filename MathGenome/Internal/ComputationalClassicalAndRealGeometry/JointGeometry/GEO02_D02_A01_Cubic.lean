import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A01_Cubic
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_EllipticDefs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveClosedImage

noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open scoped AlgebraicGeometry WeierstrassCurve.Affine

universe u

namespace JointGeometry.ShortWeierstrass.Cubic

open Specs.JointGeometry.ShortWeierstrass.Cubic
open Specs.SchemeFoundations.ProjectiveDehomogenization (coordinate dehomogenize)
open Specs.JointGeometry.PlaneCurveCharts (ChartRing Indices equation)

attribute [local instance] Classical.decEq MvPolynomial.gradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

variable {k : Type u} [Field k]

private lemma affine_a₁ (E : Data k) (L : Type u) [Field L] [Algebra k L] :
    (AffineOver E L).a₁ = 0 := map_zero _
private lemma affine_a₂ (E : Data k) (L : Type u) [Field L] [Algebra k L] :
    (AffineOver E L).a₂ = 0 := map_zero _
private lemma affine_a₄ (E : Data k) (L : Type u) [Field L] [Algebra k L] :
    (AffineOver E L).a₄ = algebraMap k L E.A := rfl
private lemma negY_short (E : Data k) (L : Type u) [Field L] [Algebra k L] (x y : L) :
    (AffineOver E L).negY x y = -y := by
  simp [WeierstrassCurve.Affine.negY, Specs.JointGeometry.ShortWeierstrass.weierstrass, WeierstrassCurve.toAffine]

private lemma addX_short (E : Data k) (L : Type u) [Field L] [Algebra k L] (x₁ x₂ s : L) :
    (AffineOver E L).addX x₁ x₂ s = s ^ 2 - x₁ - x₂ := by
  simp [WeierstrassCurve.Affine.addX, Specs.JointGeometry.ShortWeierstrass.weierstrass, WeierstrassCurve.toAffine]

private lemma addY_short (E : Data k) (L : Type u) [Field L] [Algebra k L] (x₁ x₂ y₁ s : L) :
    (AffineOver E L).addY x₁ x₂ y₁ s = s * (x₁ - (s ^ 2 - x₁ - x₂)) - y₁ := by
  rw [WeierstrassCurve.Affine.addY, negY_short, WeierstrassCurve.Affine.negAddY, addX_short]
  ring

theorem chordTangent : ChordTangent.{u} := by
  intro k _ E L _ _
  refine ⟨fun P => ⟨zero_add P, add_zero P⟩, rfl, ?_, ?_⟩
  · intro x y h
    change ![x, (AffineOver E L).negY x y, 1] = _
    rw [negY_short]
  intro x₁ y₁ x₂ y₂ h₁ h₂
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hx hy
    apply WeierstrassCurve.Affine.Point.add_of_Y_eq hx
    rwa [negY_short]
  · intro hx
    rw [WeierstrassCurve.Affine.Point.add_of_X_ne hx]
    simp only [Specs.JointGeometry.ShortWeierstrass.coordinates, addX_short, addY_short,
      WeierstrassCurve.Affine.slope_of_X_ne hx]
    rw [← neg_sub y₂ y₁, ← neg_sub x₂ x₁, neg_div_neg_eq]
  · rintro rfl hy
    have hn : y₁ ≠ (AffineOver E L).negY x₁ y₂ := by rwa [negY_short]
    obtain he | he := (AffineOver E L).Y_eq_of_X_eq h₁.1 h₂.1 rfl
    · subst y₂
      have hy' : 2 * y₁ ≠ 0 := by
        intro hz
        apply hy
        linear_combination hz
      refine ⟨rfl, hy', ?_⟩
      rw [WeierstrassCurve.Affine.Point.add_of_Y_ne hn]
      simp only [Specs.JointGeometry.ShortWeierstrass.coordinates, addX_short, addY_short,
        WeierstrassCurve.Affine.slope_of_Y_ne rfl hn, affine_a₁, affine_a₂, affine_a₄,
        negY_short, mul_zero, zero_mul, add_zero, sub_zero, sub_neg_eq_add, two_mul]
    · exact (hn he).elim

private lemma equation_short (E : Data k) (L : Type u) [Field L] [Algebra k L] (x y : L) :
    (AffineOver E L).Equation x y ↔ y ^ 2 = x ^ 3 + algebraMap k L E.A * x + algebraMap k L E.B := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp [Specs.JointGeometry.ShortWeierstrass.weierstrass, WeierstrassCurve.toAffine]

private lemma affine_nonsingular (E : Data k) (L : Type u) [Field L] [Algebra k L]
    (x y : L) (h : y ^ 2 = x ^ 3 + algebraMap k L E.A * x + algebraMap k L E.B) :
    (AffineOver E L).Nonsingular x y := by
  apply (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp
    ((equation_short E L x y).mpr h)
  change ((weierstrass E.A E.B).toAffine.map (algebraMap k L)).Δ ≠ 0
  rw [WeierstrassCurve.map_Δ]
  exact (map_ne_zero_iff _ (algebraMap k L).injective).mpr E.nonsingular

private lemma homogeneous_jacobian (E : Data k) {L : Type u} [Field L] [Algebra k L]
    (x y z : L) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (h : y ^ 2 * z - (x ^ 3 + algebraMap k L E.A * x * z ^ 2 +
      algebraMap k L E.B * z ^ 3) = 0)
    (hx : -(3 * x ^ 2 + algebraMap k L E.A * z ^ 2) = 0)
    (hy : 2 * y * z = 0)
    (hz : y ^ 2 - (2 * algebraMap k L E.A * x * z + 3 * algebraMap k L E.B * z ^ 2) = 0) :
    False := by
  by_cases hzero : z = 0
  · subst z
    simp only [ zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
      mul_zero, add_zero, zero_sub, neg_eq_zero, pow_eq_zero_iff (by decide : 3 ≠ 0)] at h
    simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero,
      pow_eq_zero_iff (by decide : 2 ≠ 0)] at hz
    simp [h, hz] at hn
  · have he : (y / z) ^ 2 = (x / z) ^ 3 +
        algebraMap k L E.A * (x / z) + algebraMap k L E.B := by
      field_simp
      linear_combination h
    have hh := (WeierstrassCurve.Affine.nonsingular_iff' _ _).mp
      (affine_nonsingular E L (x / z) (y / z) he)
    have hxx : 3 * (x / z) ^ 2 + algebraMap k L E.A = 0 := by
      field_simp
      linear_combination -hx
    have hyy : 2 * (y / z) = 0 := by
      rcases mul_eq_zero.mp hy with h' | h'
      · rw [← mul_div_assoc, h', zero_div]
      · exact (hzero h').elim
    simpa [Specs.JointGeometry.ShortWeierstrass.weierstrass, WeierstrassCurve.toAffine, hxx, hyy] using hh.2

private lemma short_equation_chart (E : Data k) (i : Fin 3) :
    equation (planeCurve E) i =
      coordinate k i 1 ^ 2 * coordinate k i 2 -
        (coordinate k i 0 ^ 3 + C E.A * coordinate k i 0 * coordinate k i 2 ^ 2 +
          C E.B * coordinate k i 2 ^ 3) := by
  change dehomogenize k i (polynomial E.A E.B) = _
  simp [Specs.JointGeometry.ShortWeierstrass.polynomial, dehomogenize]

private lemma pderiv_coordinate (i : Fin 3) (j : Indices i) (l : Fin 3) :
    pderiv j (coordinate k i l) = if j.val = l then 1 else 0 := by
  by_cases h : l = i
  · subst l
    simp [coordinate, j.property]
  · rw [coordinate, dite_eq_right h, pderiv_X, Pi.single_apply]
    by_cases hh : j.val = l
    · simp [show j = ⟨l, h⟩ from Subtype.ext hh]
    · simp [hh, show (⟨l, h⟩ : Indices i) ≠ j from fun e => hh (congrArg Subtype.val e.symm)]

private lemma chart_derivatives (E : Data k) (i : Fin 3) (j : Indices i) :
    pderiv j (equation (planeCurve E) i) =
      if j.val = 0 then -(3 * coordinate k i 0 ^ 2 + C E.A * coordinate k i 2 ^ 2)
      else if j.val = 1 then 2 * coordinate k i 1 * coordinate k i 2
      else coordinate k i 1 ^ 2 -
        (2 * C E.A * coordinate k i 0 * coordinate k i 2 + 3 * C E.B * coordinate k i 2 ^ 2) := by
  rw [short_equation_chart]
  simp only [map_sub, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    pderiv_C, pderiv_coordinate, smul_eq_mul]
  have hcase : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by
    obtain ⟨j, hj⟩ := j
    change j = 0 ∨ j = 1 ∨ j = 2
    fin_cases j <;> decide
  rcases hcase with h | h | h <;> simp [h] <;> ring

set_option maxHeartbeats 450000 in
theorem smooth : Smooth.{u} := by
  intro k _ E
  apply (JointGeometry.PlaneCurveCharts.chartSmooth (planeCurve E)).mpr
  intro i q
  by_contra! hn
  let L := q.asIdeal.ResidueField
  let ev : _ →ₐ[k] L := (IsScalarTower.toAlgHom k (ChartRing (planeCurve E) i) L).comp
    (Ideal.Quotient.mkₐ k (Ideal.span {equation (planeCurve E) i}))
  let a (j : Fin 3) := ev (coordinate k i j)
  have ha : a i = 1 := by simp [a, coordinate]
  have hne : a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 2 ≠ 0 := by
    fin_cases i <;> simp_all
  have h : a 1 ^ 2 * a 2 -
      (a 0 ^ 3 + algebraMap k L E.A * a 0 * a 2 ^ 2 +
        algebraMap k L E.B * a 2 ^ 3) = 0 := by
    have he : ev (equation (planeCurve E) i) = 0 := by
      change algebraMap (ChartRing (planeCurve E) i) L (Ideal.Quotient.mk _ _) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)), map_zero]
    have he' := (congrArg ev (short_equation_chart E i)).symm.trans he
    simpa only [map_sub, map_add, map_mul, map_pow, MvPolynomial.C_eq_algebraMap,
      AlgHom.commutes] using he'
  have hd (j : Indices i) : ev (pderiv j (equation (planeCurve E) i)) = 0 := by
    change algebraMap (ChartRing (planeCurve E) i) L (Ideal.Quotient.mk _ _) = 0
    exact (Ideal.algebraMap_residueField_eq_zero (I := q.asIdeal)).mpr (hn j)
  let d : Fin 3 → L := ![
    -(3 * a 0 ^ 2 + algebraMap k L E.A * a 2 ^ 2),
    2 * a 1 * a 2,
    a 1 ^ 2 - (2 * algebraMap k L E.A * a 0 * a 2 + 3 * algebraMap k L E.B * a 2 ^ 2)]
  have hd' (j : Fin 3) (hj : j ≠ i) : d j = 0 := by
    have hh := hd ⟨j, hj⟩
    rw [chart_derivatives] at hh
    fin_cases j
    · change -(3 * a 0 ^ 2 + algebraMap k L E.A * a 2 ^ 2) = 0
      change ev (if (0 : Fin 3) = 0 then _ else _) = 0 at hh
      simpa only [ite_true, map_neg, ite_eq_left rfl, map_add, map_mul, map_pow, map_ofNat,
        MvPolynomial.C_eq_algebraMap, AlgHom.commutes] using hh
    · change 2 * a 1 * a 2 = 0
      change ev (if (1 : Fin 3) = 0 then _ else if (1 : Fin 3) = 1 then _ else _) = 0 at hh
      simpa only [ite_eq_right (by decide : (1 : Fin 3) ≠ 0), ite_true, ite_eq_left rfl, map_mul, map_ofNat] using hh
    · change a 1 ^ 2 - (2 * algebraMap k L E.A * a 0 * a 2 + 3 * algebraMap k L E.B * a 2 ^ 2) = 0
      change ev (if (2 : Fin 3) = 0 then _ else if (2 : Fin 3) = 1 then _ else _) = 0 at hh
      simpa only [ite_eq_right (by decide : (2 : Fin 3) ≠ 0), ite_eq_right (by decide : (2 : Fin 3) ≠ 1),
        map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.C_eq_algebraMap,
        AlgHom.commutes] using hh
  have heuler : a 0 * d 0 + a 1 * d 1 + a 2 * d 2 = 0 := by
    dsimp [d]
    linear_combination 3 * h
  have hdi : d i = 0 := by
    fin_cases i
    · change a 0 = 1 at ha
      rw [hd' 1 (by decide), hd' 2 (by decide)] at heuler
      simpa [ha] using heuler
    · change a 1 = 1 at ha
      rw [hd' 0 (by decide), hd' 2 (by decide)] at heuler
      simpa [ha] using heuler
    · change a 2 = 1 at ha
      rw [hd' 0 (by decide), hd' 1 (by decide)] at heuler
      simpa [ha] using heuler
  have hall (j : Fin 3) : d j = 0 := by
    by_cases hj : j = i
    · rwa [hj]
    · exact hd' j hj
  exact homogeneous_jacobian E _ _ _ hne h (hall 0) (hall 1) (hall 2)

section BaseChange

open CategoryTheory.Limits
open Specs.SchemeFoundations.ProjAffineBaseChange (scalarToZero ringBaseMap)
open Specs.SchemeFoundations.ProjHomogeneousQuotients
  (quotientPiece quotientHom quotientMapValue irrelevant_le_map)
open Specs.SchemeFoundations.RelativeProjectiveSpace (grading)
open private curveIdeal from MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_EllipticDefs
open private extendedIdeal quotientTensor quotientTensor_mem quotientTensor_degree_surjective
  gradedProjIso quotientPiece_mem_iff irrelevant_le_map_of_surjective_on_degrees from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveClosedImage
open private map_toSpecZero mapZero projMap_congr from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjAffineBaseChange

private def scalarExtension (E : Data k) (L : Type u) [Field L] [Algebra k L] : Data L :=
  ⟨algebraMap k L E.A, algebraMap k L E.B, by
    have h : weierstrass (algebraMap k L E.A) (algebraMap k L E.B) =
        (weierstrass E.A E.B).map (algebraMap k L) := by
      simp [Specs.JointGeometry.ShortWeierstrass.weierstrass, WeierstrassCurve.map]
    change (weierstrass (algebraMap k L E.A) (algebraMap k L E.B)).Δ ≠ 0
    rw [h, WeierstrassCurve.map_Δ]
    exact (map_ne_zero_iff _ (algebraMap k L).injective).mpr E.nonsingular⟩

set_option backward.isDefEq.respectTransparency true in
private lemma scalarExtension_ideal (E : Data k) (L : Type u) [Field L] [Algebra k L] :
    extendedIdeal (K := L) (curveIdeal E) = curveIdeal (scalarExtension E L) := by
  apply HomogeneousIdeal.toIdeal_injective
  change (Ideal.span {polynomial E.A E.B}).map (MvPolynomial.map (algebraMap k L)) = _
  rw [Ideal.map_span, Set.image_singleton]
  change Ideal.span {MvPolynomial.map (algebraMap k L) (polynomial E.A E.B)} =
    Ideal.span {polynomial (algebraMap k L E.A) (algebraMap k L E.B)}
  simp [Specs.JointGeometry.ShortWeierstrass.polynomial]

open Specs.SchemeFoundations.EmptyProjectiveSpectrum (quotientGrade)

local instance quotientGrade_ring (E : Data k) : GradedRing (quotientGrade (curveIdeal E)) :=
  (SchemeFoundations.EmptyProjectiveSpectrum.quotientGraded (curveIdeal E)).some

private def quotientGradeIso (E : Data k) :
    scheme E ≅ Proj (quotientGrade (curveIdeal E)) :=
  gradedProjIso (RingEquiv.refl _) fun d x => (quotientPiece_mem_iff (curveIdeal E) d x).symm

private lemma structureMap_proj (E : Data k) :
    structureMap E = (quotientGradeIso E).hom ≫
      Specs.SchemeFoundations.ProjAffineBaseChange.structureMap
        (quotientGrade (curveIdeal E)) := by
  let I := curveIdeal E
  let g : quotientGrade I →+*ᵍ quotientPiece I :=
    ⟨RingHom.id _, fun hx => hx⟩
  let hg := irrelevant_le_map_of_surjective_on_degrees g (fun _ x => ⟨⟨x, x.2⟩, rfl⟩)
  have hg' : (quotientGradeIso E).hom = Proj.map g hg := by
    apply projMap_congr
    ext x
    rfl
  change Proj.map (quotientHom I) (irrelevant_le_map I) ≫
      (Proj.toSpecZero (grading k 2) ≫ Spec.map (CommRingCat.ofHom (scalarToZero _))) = _
  rw [hg']
  unfold Specs.SchemeFoundations.ProjAffineBaseChange.structureMap
  rw [← Category.assoc, ← Category.assoc, map_toSpecZero, map_toSpecZero,
    Category.assoc, Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
  rfl

set_option maxHeartbeats 650000 in
theorem geometricallyIntegral : GeometricallyIntegral.{u} := by
  intro k _ E
  change AlgebraicGeometry.GeometricallyIntegral (structureMap E)
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing]
  intro L _ _ Y fst snd h
  rw [structureMap_proj] at h
  let I := curveIdeal E
  let G := quotientGrade I
  let T := Specs.SchemeFoundations.ProjAffineBaseChange.grading L G
  obtain ⟨_, hT⟩ := SchemeFoundations.ProjAffineBaseChange.isPullback (S := L) G
  have hY : IsPullback (fst ≫ (quotientGradeIso E).hom) snd
      (Specs.SchemeFoundations.ProjAffineBaseChange.structureMap G)
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) := by
    exact h.of_iso' (Iso.refl _) (quotientGradeIso E).symm (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simp only [Iso.refl_hom, Iso.symm_hom, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]; rfl) (by simp)
  let J := extendedIdeal (K := L) I
  let e := quotientTensor (K := L) I
  have he (d : ℕ) (x : MvPolynomial (Fin 3) L ⧸ J.toIdeal) :
      e x ∈ T d ↔ x ∈ quotientPiece J d := by
    refine ⟨fun hx => ?_, fun hx => quotientTensor_mem I hx⟩
    obtain ⟨y, hy, hyx⟩ := quotientTensor_degree_surjective I hx
    rwa [← e.injective hyx]
  let iso : Proj T ≅ Proj (quotientPiece J) := gradedProjIso e he
  have hJ : J = curveIdeal (scalarExtension E L) := scalarExtension_ideal E L
  have hInt : IsIntegral (Proj (quotientPiece J)) := by
    rw [hJ]
    exact scheme_integral (scalarExtension E L)
  letI := hInt
  letI := IsIntegral.of_isIso iso.inv
  exact IsIntegral.of_isIso (hT.isoPullback ≪≫ hY.isoPullback.symm).hom

end BaseChange

section FieldPoints

open Opposite TopologicalSpace HomogeneousLocalization
open Specs.JointGeometry.PlaneCurve (standardOpen inclusion)
open Specs.JointGeometry.PlaneCurveCharts (chartPolynomials)
open Specs.SchemeFoundations.RelativeProjectiveSpace (grading)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (fixedChart)
open Specs.SchemeFoundations.ProjectiveDehomogenization (ratios ratio)
open Specs.SchemeFoundations.ProjHomogeneousQuotients (quotientPiece quotientHom irrelevant_le_map)
open private curveIdeal coordinateRing variableClass evalPoint evalPoint_variable from
  MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_EllipticDefs
open private polynomialKernel polynomialSurjective polynomial_coordinate
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts
open private pullback_eq_germ fromSpec_pullback fromSpec_factor
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D02_04_Charts
open private affineRatioSection affineRatio_restrict from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RelativeProjectiveSpace
open private basicOpen_ratio from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteTwistPresentations

private abbrev chart (E : Data k) (i : Fin 3) := standardOpen (planeCurve E) i

private lemma ratio_basicOpen (E : Data k) (i j : Fin 3) :
    (scheme E).basicOpen (chartRatio E i j) = chart E i ⊓ chart E j := by
  change (scheme E).basicOpen (chartPolynomials (planeCurve E) i (coordinate k i j)) = _
  rw [polynomial_coordinate]
  rw [← Scheme.preimage_basicOpen]
  have hB : (Proj (grading k 2)).basicOpen (affineRatioSection k i j) =
      fixedChart k i ⊓ fixedChart k j :=
    basicOpen_ratio _ (isHomogeneous_X k i) (isHomogeneous_X k j)
  rw [hB, Scheme.Hom.preimage_inf]
  rfl

private lemma ratio_self (E : Data k) (i : Fin 3) : chartRatio E i i = 1 := by
  change chartPolynomials (planeCurve E) i (coordinate k i i) = _
  simp [coordinate]

private lemma ratio_relation (E : Data k) (i j l : Fin 3) (z : scheme E)
    (hi : z ∈ chart E i) (hj : z ∈ chart E j) :
    (scheme E).presheaf.germ _ z hj (chartRatio E j l) *
      (scheme E).presheaf.germ _ z hi (chartRatio E i j) =
      (scheme E).presheaf.germ _ z hi (chartRatio E i l) := by
  let f := inclusion (planeCurve E)
  let Y := Proj (grading k 2)
  let y := f z
  have hiy : y ∈ fixedChart k i := hi
  have hjy : y ∈ fixedChart k j := hj
  have hy : y ∈ Proj.basicOpen (grading k 2) (X i * X j) := by
    rw [Proj.basicOpen_mul]
    exact ⟨hiy, hjy⟩
  have hr := congrArg (fun s => Y.presheaf.germ _ y hy s) (affineRatio_restrict k i j l)
  simp only [map_mul] at hr
  have hres {V : Y.Opens} (leV : Proj.basicOpen (grading k 2) (X i * X j) ≤ V)
      (s : Γ(Y, V)) :
      Y.presheaf.germ _ y hy (Y.presheaf.map (homOfLE leV).op s) =
        Y.presheaf.germ V y (leV hy) s :=
    ConcreteCategory.congr_hom (Y.presheaf.germ_res (homOfLE leV) y hy) s
  rw [hres, hres, hres] at hr
  have hg (a b : Fin 3) (ha : z ∈ chart E a) :
      (scheme E).presheaf.germ _ z ha (chartRatio E a b) =
        f.stalkMap z (Y.presheaf.germ _ y ha (affineRatioSection k a b)) := by
    change (scheme E).presheaf.germ _ z ha
      (chartPolynomials (planeCurve E) a (coordinate k a b)) = _
    rw [polynomial_coordinate]
    exact ConcreteCategory.congr_hom (Scheme.Hom.germ_stalkMap f (fixedChart k a) z ha).symm
      (affineRatioSection k a b)
  rw [hg j l hj, hg i j hi, hg i l hi, ← map_mul]
  exact congrArg (f.stalkMap z) hr

variable {E : Data k} {L : Type u} [Field L] [Algebra k L]

private abbrev imagePoint (g : Spec (.of L) ⟶ scheme E) := g (IsLocalRing.closedPoint L)

private def chartPull (g : Spec (.of L) ⟶ scheme E) {i : Fin 3} (h : imagePoint g ∈ chart E i) :
    Γ(scheme E, chart E i) ⟶ CommRingCat.of L :=
  g.appLE _ ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem g h).ge ≫
    (Scheme.ΓSpecIso (.of L)).hom

private lemma chartPull_congr {g₁ g₂ : Spec (.of L) ⟶ scheme E} (e : g₁ = g₂)
    {i : Fin 3} (h₁ : imagePoint g₁ ∈ chart E i) (h₂ : imagePoint g₂ ∈ chart E i) :
    chartPull g₁ h₁ = chartPull g₂ h₂ := by
  subst g₂
  rfl

private lemma chartPull_eq (g : Spec (.of L) ⟶ scheme E) {i : Fin 3}
    (h : imagePoint g ∈ chart E i) :
    chartPull g h = (scheme E).presheaf.germ _ _ h ≫ Scheme.stalkClosedPointTo g :=
  pullback_eq_germ g h

private lemma chartPull_mem (g : Spec (.of L) ⟶ scheme E) {i : Fin 3}
    (hi : imagePoint g ∈ chart E i) (j : Fin 3) :
    imagePoint g ∈ chart E j ↔ chartPull g hi (chartRatio E i j) ≠ 0 := by
  rw [chartPull_eq, ← isUnit_iff_ne_zero, ConcreteCategory.comp_apply]
  rw [isUnit_map_iff]
  have hb := (scheme E).mem_basicOpen (f := chartRatio E i j) (x := imagePoint g) hi
  rw [ratio_basicOpen E i j] at hb
  exact ⟨fun h => hb.mp ⟨hi, h⟩, fun h => (hb.mpr h).2⟩

private lemma chart_constants (E : Data k) (i : Fin 3) (t : k) :
    chartPolynomials (planeCurve E) i (C t) =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ (structureMap E).appLE ⊤ (chart E i) (by simp)) t := by
  obtain ⟨e, he, hs⟩ := JointGeometry.PlaneCurveCharts.chartPresentation (planeCurve E) i
  have hh := DFunLike.congr_fun he (C t)
  exact hh.symm.trans (hs t)

private lemma chartPull_constant (g : Spec (.of L) ⟶ scheme E)
    (hg : g ≫ structureMap E = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    {i : Fin 3} (h : imagePoint g ∈ chart E i) (t : k) :
    chartPull g h (chartPolynomials (planeCurve E) i (C t)) = algebraMap k L t := by
  rw [chart_constants]
  change ((Scheme.ΓSpecIso (.of k)).inv ≫
    (structureMap E).appLE ⊤ (chart E i) (by simp) ≫
    g.appLE (chart E i) ⊤ (Scheme.preimage_eq_top_of_closedPoint_mem g h).ge ≫
    (Scheme.ΓSpecIso (.of L)).hom) t = _
  rw [Scheme.Hom.appLE_comp_appLE_assoc, hg]
  change ((Scheme.ΓSpecIso (.of k)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap k L))).appTop ≫ (Scheme.ΓSpecIso (.of L)).hom) t = _
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency true in
private lemma chart_equation_map (E : Data k) (i : Fin 3) {R : Type u} [CommRing R]
    (f : SchemeFoundations.ProjectiveDehomogenization.Coordinates k i →+* R)
    (hf : f (equation (planeCurve E) i) = 0) :
    f (coordinate k i 1) ^ 2 * f (coordinate k i 2) -
      (f (coordinate k i 0) ^ 3 + f (C E.A) * f (coordinate k i 0) * f (coordinate k i 2) ^ 2 +
        f (C E.B) * f (coordinate k i 2) ^ 3) = 0 := by
  have he := (congrArg f (short_equation_chart E i)).symm.trans hf
  simpa only [map_sub, map_mul, map_add, map_pow] using he

private lemma chart_equation_vanishes (E : Data k) (i : Fin 3) :
    chartPolynomials (planeCurve E) i (equation (planeCurve E) i) = 0 := by
  apply RingHom.mem_ker.mp
  rw [polynomialKernel]
  exact Ideal.subset_span (Set.mem_singleton _)

private lemma chartPull_equation (g : Spec (.of L) ⟶ scheme E)
    (hg : g ≫ structureMap E = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    {i : Fin 3} (h : imagePoint g ∈ chart E i) :
    let a (j : Fin 3) := chartPull g h (chartRatio E i j)
    a 1 ^ 2 * a 2 - (a 0 ^ 3 + algebraMap k L E.A * a 0 * a 2 ^ 2 +
      algebraMap k L E.B * a 2 ^ 3) = 0 := by
  let f := (chartPull g h).hom.comp (chartPolynomials (planeCurve E) i)
  have hf : f (equation (planeCurve E) i) = 0 := by
    change chartPull g h (chartPolynomials (planeCurve E) i (equation (planeCurve E) i)) = 0
    rw [chart_equation_vanishes, map_zero]
  have he := chart_equation_map E i f hf
  change _ - (_ + chartPull g h (chartPolynomials (planeCurve E) i (C E.A)) * _ * _ +
      chartPull g h (chartPolynomials (planeCurve E) i (C E.B)) * _) = 0 at he
  rw [chartPull_constant g hg h, chartPull_constant g hg h] at he
  exact he

private lemma chartPoint_eq {g₁ g₂ : Spec (.of L) ⟶ scheme E}
    (hg₁ : g₁ ≫ structureMap E = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    (hg₂ : g₂ ≫ structureMap E = Spec.map (CommRingCat.ofHom (algebraMap k L)))
    {i : Fin 3} (h₁ : imagePoint g₁ ∈ chart E i) (h₂ : imagePoint g₂ ∈ chart E i)
    (hr : ∀ j : Fin 3, chartPull g₁ h₁ (chartRatio E i j) =
      chartPull g₂ h₂ (chartRatio E i j)) : g₁ = g₂ := by
  let a := (JointGeometry.PlaneCurveCharts.chartCover (planeCurve E)).1 i
  suffices e : chartPull g₁ h₁ = chartPull g₂ h₂ by
    rw [← fromSpec_factor a g₁ h₁, ← fromSpec_factor a g₂ h₂]
    exact congrArg (fun φ => Spec.map φ ≫ a.fromSpec) e
  apply CommRingCat.hom_ext
  have hp : (chartPull g₁ h₁).hom.comp (chartPolynomials (planeCurve E) i) =
      (chartPull g₂ h₂).hom.comp (chartPolynomials (planeCurve E) i) := by
    apply MvPolynomial.ringHom_ext
    · intro t
      exact (chartPull_constant g₁ hg₁ h₁ t).trans (chartPull_constant g₂ hg₂ h₂ t).symm
    · intro j
      obtain ⟨j, hj⟩ := j
      change chartPull g₁ h₁ (chartPolynomials (planeCurve E) i (X ⟨j, hj⟩)) =
        chartPull g₂ h₂ (chartPolynomials (planeCurve E) i (X ⟨j, hj⟩))
      simpa only [chartRatio, coordinate, dite_eq_right hj] using hr j
  ext s
  obtain ⟨p, rfl⟩ := polynomialSurjective (planeCurve E) i s
  exact DFunLike.congr_fun hp p

private abbrev pointChart (P : Point E L) := Specs.JointGeometry.ShortWeierstrass.chartIndex P

private lemma specPoint_chart (P : Point E L) :
    imagePoint (specPoint P) ∈ chart E (pointChart P) := by
  unfold imagePoint specPoint Specs.JointGeometry.ShortWeierstrass.specPoint
  change _ ∈ Proj.basicOpen (quotientPiece (curveIdeal E)) (variableClass E (pointChart P))
  rw [← Proj.opensRange_awayι _ _ (show variableClass E (pointChart P) ∈
    quotientPiece (curveIdeal E) 1 from ⟨X (pointChart P), isHomogeneous_X k _, rfl⟩) one_pos]
  exact ⟨_, rfl⟩

set_option maxHeartbeats 450000 in
private lemma specPoint_ratio (P : Point E L) (j : Fin 3) :
    chartPull (specPoint P) (specPoint_chart P) (chartRatio E (pointChart P) j) =
      coordinates P j := by
  let i := pointChart P
  by_cases hj : j = i
  · subst j
    rw [ratio_self, map_one]
    exact (Specs.JointGeometry.ShortWeierstrass.coordinates_chartIndex P).symm
  let I := curveIdeal E
  let G := quotientPiece I
  let z := variableClass E i
  let hz : z ∈ G 1 := ⟨X i, isHomogeneous_X k _, rfl⟩
  let φ : Away G z →+* L :=
    (IsLocalization.Away.lift (g := evalPoint P) z
      (by rw [evalPoint_variable, Specs.JointGeometry.ShortWeierstrass.coordinates_chartIndex]
          exact isUnit_one)).comp (algebraMap _ (Localization.Away z))
  let s := Proj.awayToSection G z
  let a := Proj.isAffineOpen_basicOpen G z hz one_pos
  have hfrom : Spec.map s ≫ Proj.awayι G z hz one_pos = a.fromSpec := by
    rw [Proj.awayι, ← Category.assoc]
    apply congrArg (fun t => t ≫ (Proj.basicOpen G z).ι)
    rw [Iso.comp_inv_eq, Proj.basicOpenIsoSpec_hom, Proj.basicOpenToSpec,
      a.isoSpec_inv_toSpecΓ_assoc]
  have hg : specPoint P = Spec.map ((Proj.basicOpenIsoAway G z hz one_pos).inv ≫
      CommRingCat.ofHom φ) ≫ a.fromSpec := by
    rw [hfrom.symm, ← Category.assoc, ← Spec.map_comp]
    change specPoint P = Spec.map (s ≫ (Proj.basicOpenIsoAway G z hz one_pos).inv ≫
      CommRingCat.ofHom φ) ≫ _
    rw [show s = (Proj.basicOpenIsoAway G z hz one_pos).hom from rfl, Iso.hom_inv_id_assoc]
    rfl
  have hφ : chartPull (specPoint P) (specPoint_chart P) =
      (Proj.basicOpenIsoAway G z hz one_pos).inv ≫ CommRingCat.ofHom φ := by
    unfold chartPull
    generalize_proofs hm
    revert hm
    rw [hg]
    intro hm
    exact fromSpec_pullback a _ (by
      change _ ∈ chart E i
      exact hm (show IsLocalRing.closedPoint L ∈ (⊤ : (Spec (.of L)).Opens) from trivial))
  rw [hφ]
  have hratio : chartRatio E i j =
      s (Away.map (quotientHom I) (X i) (ratio k i ⟨j, hj⟩)) := by
    change chartPolynomials (planeCurve E) i (coordinate k i j) = _
    rw [coordinate, dite_eq_right hj]
    change ((inclusion (planeCurve E)).app _) (Proj.awayToSection _ _ ((ratios k i) (X ⟨j, hj⟩))) = _
    rw [ratios, aeval_X]
    exact ConcreteCategory.congr_hom (Proj.awayToSection_comp_appLE (quotientHom I)
      (irrelevant_le_map I) (isHomogeneous_X k i)) (ratio k i ⟨j, hj⟩)
  change (_ ≫ CommRingCat.ofHom φ) (chartRatio E i j) = _
  rw [hratio]
  change ((Proj.basicOpenIsoAway G z hz one_pos).hom ≫
    (Proj.basicOpenIsoAway G z hz one_pos).inv ≫ CommRingCat.ofHom φ) _ = _
  rw [Iso.hom_inv_id_assoc]
  change φ (Away.map (quotientHom I) (X i) (ratio k i ⟨j, hj⟩)) = _
  dsimp only [φ, RingHom.comp_apply, ratio]
  rw [Away.mk, HomogeneousLocalization.Away.map, HomogeneousLocalization.map_mk,
    HomogeneousLocalization.algebraMap_apply, HomogeneousLocalization.val_mk]
  rw [Localization.mk_eq_mk']
  apply (IsLocalization.lift_mk'_spec _ _ _ _).mpr
  change evalPoint P (variableClass E j) =
    evalPoint P (variableClass E i ^ 1) * coordinates P j
  rw [map_pow, evalPoint_variable, evalPoint_variable,
    Specs.JointGeometry.ShortWeierstrass.coordinates_chartIndex, one_pow, one_mul]

theorem fieldPoints : FieldPoints.{u} := by
  intro k _ E L _ _
  have ho (P : Point E L) := specPoint_over_base P
  have hm (P : Point E L) (j : Fin 3) :
      imagePoint (specPoint P) ∈ chart E j ↔ coordinates P j ≠ 0 := by
    rw [chartPull_mem (specPoint P) (specPoint_chart P) j, specPoint_ratio]
  refine ⟨?_, fun g => ⟨?_, ?_⟩⟩
  · intro P Q h
    cases P with
    | zero =>
      cases Q with
      | zero => rfl
      | some x y hQ =>
        have hz := specPoint_chart (E := E) (L := L) (.some x y hQ)
        change imagePoint (specPoint (.some x y hQ : Point E L)) ∈ chart E 2 at hz
        change specPoint (0 : Point E L) = specPoint (.some x y hQ) at h
        rw [← h] at hz
        exact ((hm (0 : Point E L) 2).mp hz rfl).elim
    | some x y hP =>
      cases Q with
      | zero =>
        have hz := specPoint_chart (E := E) (L := L) (.some x y hP)
        change imagePoint (specPoint (.some x y hP : Point E L)) ∈ chart E 2 at hz
        change specPoint (.some x y hP : Point E L) = specPoint (0 : Point E L) at h
        rw [h] at hz
        exact ((hm (0 : Point E L) 2).mp hz rfl).elim
      | some x' y' hQ =>
        let P : Point E L := .some x y hP
        let Q : Point E L := .some x' y' hQ
        have he (j : Fin 3) : coordinates P j = coordinates Q j := by
          change specPoint P = specPoint Q at h
          have h₁ : imagePoint (specPoint P) ∈ chart E 2 := specPoint_chart P
          have h₂ : imagePoint (specPoint Q) ∈ chart E 2 := specPoint_chart Q
          exact (specPoint_ratio P j).symm.trans
            ((ConcreteCategory.congr_hom (chartPull_congr h h₁ h₂) (chartRatio E 2 j)).trans
              (specPoint_ratio Q j))
        have hx : x = x' := he 0
        have hy : y = y' := he 1
        subst x'
        subst y'
        rfl
  · intro hg
    by_cases hz : imagePoint g ∈ chart E 2
    · let x := chartPull g hz (chartRatio E 2 0)
      let y := chartPull g hz (chartRatio E 2 1)
      have he : y ^ 2 = x ^ 3 + algebraMap k L E.A * x + algebraMap k L E.B := by
        simpa [x, y, ratio_self, sub_eq_zero] using chartPull_equation g hg hz
      let P : Point E L := .some x y (affine_nonsingular E L x y he)
      refine ⟨P, chartPoint_eq (ho P) hg (specPoint_chart P) hz ?_⟩
      intro j
      rw [specPoint_ratio]
      change coordinates P j = chartPull g hz (chartRatio E 2 j)
      fin_cases j
      · rfl
      · rfl
      · change (1 : L) = chartPull g hz (chartRatio E 2 2)
        rw [ratio_self, map_one]
    · have hx : imagePoint g ∉ chart E 0 := by
        intro hx
        have hz' : chartPull g hx (chartRatio E 0 2) = 0 :=
          not_ne_iff.mp (mt (chartPull_mem g hx 2).mpr hz)
        simpa [hz', ratio_self] using chartPull_equation g hg hx
      have hy : imagePoint g ∈ chart E 1 := by
        have hcover := (JointGeometry.PlaneCurveCharts.chartCover (planeCurve E)).2
        have : imagePoint g ∈ ⨆ i : Fin 3, chart E i := by rw [hcover]; trivial
        obtain ⟨i, hi⟩ := Opens.mem_iSup.mp this
        fin_cases i
        · exact (hx hi).elim
        · exact hi
        · exact (hz hi).elim
      let P : Point E L := 0
      refine ⟨P, chartPoint_eq (ho P) hg (specPoint_chart P) hy ?_⟩
      intro j
      rw [specPoint_ratio]
      fin_cases j
      · exact (not_ne_iff.mp (mt (chartPull_mem g hy 0).mpr hx)).symm
      · change (1 : L) = chartPull g hy (chartRatio E 1 1)
        rw [ratio_self, map_one]
      · exact (not_ne_iff.mp (mt (chartPull_mem g hy 2).mpr hz)).symm
  · rintro ⟨P, rfl⟩
    exact ho P


section Infinity

private lemma origin_on_chart (E : Data k) : originValue E ∈ chart E 1 :=
  specPoint_chart (0 : Point E k)

private lemma origin_closed (E : Data k) : IsClosed ({originValue E} : Set (scheme E)) := by
  have := JointGeometry.PlaneCurveCharts.proper (planeCurve E)
  letI : IsSeparated (structureMap E) := inferInstance
  letI : IsClosedImmersion (origin E ≫ structureMap E) := by
    rw [origin_over_base]
    infer_instance
  letI : IsClosedImmersion (origin E) := IsClosedImmersion.of_comp (origin E) (structureMap E)
  have h := (origin E).isClosedEmbedding.isClosedMap _
    (IsLocalRing.isClosed_singleton_closedPoint k)
  change IsClosed ({origin E (IsLocalRing.closedPoint k)} : Set (scheme E))
  simpa only [Set.image_singleton] using h

private lemma origin_chart_values (E : Data k) (j : Fin 3) :
    chartPull (origin E) (origin_on_chart E) (chartRatio E 1 j) = (![0, 1, 0] : Fin 3 → k) j :=
  specPoint_ratio (0 : Point E k) j

private lemma origin_chart_kernel (E : Data k) :
    RingHom.ker (chartPull (origin E) (origin_on_chart E)).hom =
      Ideal.span {chartRatio E 1 0, chartRatio E 1 2} := by
  let U := chart E 1
  let R := Γ(scheme E, U)
  let J : Ideal R := Ideal.span {chartRatio E 1 0, chartRatio E 1 2}
  let π := Ideal.Quotient.mk J
  let p := (chartPull (origin E) (origin_on_chart E)).hom
  let f := chartPolynomials (planeCurve E) 1
  let c : k →+* R := f.comp (C : k →+* _)
  have hJ : J ≤ RingHom.ker p := by
    apply Ideal.span_le.mpr
    intro s hs
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl
    · exact RingHom.mem_ker.mpr (origin_chart_values E 0)
    · exact RingHom.mem_ker.mpr (origin_chart_values E 2)
  apply le_antisymm _ hJ
  have hp : π.comp f = ((π.comp c).comp p).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro t
      change π (f (C t)) = π (c (p (f (C t))))
      rw [show p (f (C t)) = t from chartPull_constant (origin E)
        (specPoint_over_base (0 : Point E k)) (origin_on_chart E) t]
      rfl
    · rintro ⟨j, hj⟩
      have hh : chartRatio E 1 j = f (X ⟨j, hj⟩) := by
        change f (coordinate k 1 j) = _
        rw [coordinate, dite_eq_right hj]
      change π (f (X ⟨j, hj⟩)) = π (c (p (f (X ⟨j, hj⟩))))
      rw [← hh]
      fin_cases j
      · change π (chartRatio E 1 0) = π (c (p (chartRatio E 1 0)))
        rw [show p (chartRatio E 1 0) = 0 from origin_chart_values E 0, map_zero, map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      · exact (hj rfl).elim
      · change π (chartRatio E 1 2) = π (c (p (chartRatio E 1 2)))
        rw [show p (chartRatio E 1 2) = 0 from origin_chart_values E 2, map_zero, map_zero]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  intro s hs
  obtain ⟨F, rfl⟩ := polynomialSurjective (planeCurve E) 1 s
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have he := DFunLike.congr_fun hp F
  change π (f F) = π (c (p (f F))) at he
  rw [he, RingHom.mem_ker.mp hs, map_zero, map_zero]

private lemma parameter_section_ne_zero (E : Data k) : chartRatio E 1 0 ≠ 0 := by
  intro h
  let T := TrivSqZeroExt k k
  let b : T := TrivSqZeroExt.inr 1
  let p := aeval (R := k) (fun j : Indices 1 => if j.val = 0 then b else 0)
  have hp : p (equation (planeCurve E) 1) = 0 := by
    rw [short_equation_chart]
    have hb : b ^ 3 = 0 := by
      rw [pow_succ, pow_two, TrivSqZeroExt.inr_mul_inr, zero_mul]
    simp [p, coordinate, hb]
  have hker : Ideal.span {equation (planeCurve E) 1} ≤ RingHom.ker p.toRingHom := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact RingHom.mem_ker.mpr hp
  have hc : coordinate k (1 : Fin 3) 0 ∈ RingHom.ker (chartPolynomials (planeCurve E) 1) :=
    RingHom.mem_ker.mpr h
  rw [polynomialKernel] at hc
  have hz := RingHom.mem_ker.mp (hker hc)
  have hb : b ≠ 0 := by
    intro hb
    exact one_ne_zero (congrArg TrivSqZeroExt.snd hb : (1 : k) = 0)
  apply hb
  simpa [p, coordinate] using hz

private lemma origin_germ_equation (E : Data k) :
    let R := (scheme E).presheaf.stalk (originValue E)
    let g := (scheme E).presheaf.germ _ _ (origin_on_chart E)
    let u : R := g (chartRatio E 1 0)
    let v : R := g (chartRatio E 1 2)
    let a : R := g (chartPolynomials (planeCurve E) 1 (C E.A))
    let b : R := g (chartPolynomials (planeCurve E) 1 (C E.B))
    v * (1 - a * u * v - b * v ^ 2) = u ^ 3 := by
  let g := (scheme E).presheaf.germ _ _ (origin_on_chart E)
  let f := g.hom.comp (chartPolynomials (planeCurve E) 1)
  have hf : f (equation (planeCurve E) 1) = 0 := by
    change g (chartPolynomials (planeCurve E) 1 (equation (planeCurve E) 1)) = 0
    rw [chart_equation_vanishes, map_zero]
  have he := chart_equation_map E 1 f hf
  have h1 : f (coordinate k 1 1) = 1 := by
    change g (chartRatio E 1 1) = 1
    rw [ratio_self, map_one]
  rw [h1, one_pow, one_mul] at he
  change g (chartRatio E 1 2) - (g (chartRatio E 1 0) ^ 3 +
    g (chartPolynomials (planeCurve E) 1 (C E.A)) * g (chartRatio E 1 0) * g (chartRatio E 1 2) ^ 2 +
    g (chartPolynomials (planeCurve E) 1 (C E.B)) * g (chartRatio E 1 2) ^ 3) = 0 at he
  dsimp only
  linear_combination he

theorem originParameter : OriginParameter.{u} := by
  intro k _ E
  refine ⟨origin_closed E, ?_, origin_on_chart E, ?_⟩
  · exact JointGeometry.PlaneCurveCharts.closedPointDVR (planeCurve E)
      (smooth E) (geometricallyIntegral E) ⟨originValue E, origin_closed E⟩
  dsimp only
  let O := originValue E
  let h := origin_on_chart E
  let g := (scheme E).presheaf.germ _ _ h
  let R := (scheme E).presheaf.stalk O
  let u : R := g (chartRatio E 1 0)
  let v : R := g (chartRatio E 1 2)
  let a : R := g (chartPolynomials (planeCurve E) 1 (C E.A))
  let b : R := g (chartPolynomials (planeCurve E) 1 (C E.B))
  let p : R ⟶ CommRingCat.of k := Scheme.stalkClosedPointTo (origin E)
  letI : IsLocalHom p.hom := Scheme.isLocalHom_stalkClosedPointTo' (origin E)
  have hv : p v = 0 := by
    have hv' := origin_chart_values E 2
    rw [chartPull_eq] at hv'
    exact hv'
  have hunit : IsUnit (1 - a * u * v - b * v ^ 2) := by
    apply isUnit_of_map_unit p.hom
    simp [hv]
  let c := hunit.unit
  have hc : v = u ^ 3 * (↑c⁻¹ : R) := by
    calc
      v = (v * (c : R)) * ↑c⁻¹ := by simp [mul_assoc]
      _ = u ^ 3 * ↑c⁻¹ := by rw [hunit.unit_spec, origin_germ_equation E]
  refine ⟨fun hu => parameter_section_ne_zero E
    (germ_injective_of_isIntegral (scheme E) O h (by
      change g (chartRatio E 1 0) = g 0
      rw [map_zero]
      exact hu)), ?_, ⟨c⁻¹, hc⟩⟩
  let aU := (JointGeometry.PlaneCurveCharts.chartCover (planeCurve E)).1 1
  let q := aU.primeIdealOf ⟨O, h⟩
  letI := (scheme E).presheaf.algebra_section_stalk ⟨O, h⟩
  letI := aU.isLocalization_stalk ⟨O, h⟩
  have hker : RingHom.ker p.hom = IsLocalRing.maximalIdeal R := by
    ext t
    change p t = 0 ↔ t ∈ IsLocalRing.maximalIdeal R
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← isUnit_map_iff p.hom,
      isUnit_iff_ne_zero, not_ne_iff]
  have hq : q.asIdeal = RingHom.ker (chartPull (origin E) h).hom := by
    rw [chartPull_eq, CommRingCat.hom_comp]
    change q.asIdeal = (RingHom.ker p.hom).comap g.hom
    rw [hker]
    exact (IsLocalization.AtPrime.under_maximalIdeal R q.asIdeal).symm
  change IsLocalRing.maximalIdeal R = Ideal.span {u}
  have hm : q.asIdeal.map (algebraMap Γ(scheme E, chart E 1) R) =
      IsLocalRing.maximalIdeal R := by
    rw [← IsLocalization.AtPrime.under_maximalIdeal R q.asIdeal]
    exact IsLocalization.map_under q.asIdeal.primeCompl R (IsLocalRing.maximalIdeal R)
  rw [← hm, hq, origin_chart_kernel, Ideal.map_span]
  change Ideal.span (g '' {chartRatio E 1 0, chartRatio E 1 2}) = Ideal.span {u}
  rw [Set.image_insert_eq, Set.image_singleton]
  change Ideal.span {u, v} = Ideal.span {u}
  apply le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (by simp))
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · exact Ideal.subset_span (Set.mem_singleton _)
  · change v ∈ Ideal.span {u}
    rw [Ideal.mem_span_singleton, hc]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _


private lemma origin_base_extension (E : Data k) (L : Type u) [Field L] [Algebra k L] :
    specPoint (0 : Point E L) = Spec.map (CommRingCat.ofHom (algebraMap k L)) ≫ origin E := by
  let η := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let g := η ≫ origin E
  have hg : g ≫ structureMap E = η := by
    simp [g, Category.assoc]
  have hpt : imagePoint g = originValue E := by
    change origin E (η (IsLocalRing.closedPoint L)) = _
    congr 1
    exact Subsingleton.elim _ _
  have hg1 : imagePoint g ∈ chart E 1 := hpt ▸ origin_on_chart E
  apply chartPoint_eq (specPoint_over_base (0 : Point E L)) hg
    (specPoint_chart (0 : Point E L)) hg1
  intro j
  rw [specPoint_ratio]
  have he : chartPull g hg1 = chartPull (origin E) (origin_on_chart E) ≫
      CommRingCat.ofHom (algebraMap k L) := by
    unfold chartPull
    dsimp only [g]
    rw [Scheme.Hom.comp_appLE]
    have hη : ⊤ ≤ η ⁻¹ᵁ (origin E ⁻¹ᵁ chart E 1) := by
      rw [Scheme.preimage_eq_top_of_closedPoint_mem (origin E) (origin_on_chart E)]
      simp
    have hh : (origin E).app (chart E 1) ≫
        η.appLE (origin E ⁻¹ᵁ chart E 1) ⊤ hη =
        (origin E).appLE (chart E 1) ⊤
          (Scheme.preimage_eq_top_of_closedPoint_mem (origin E) (origin_on_chart E)).ge ≫
          η.appTop := by
      rw [← Scheme.Hom.comp_appLE]
      change _ = (origin E).appLE _ _ _ ≫ η.appLE ⊤ ⊤ (by simp)
      rw [Scheme.Hom.appLE_comp_appLE]
    rw [hh, Category.assoc, Category.assoc, Scheme.ΓSpecIso_naturality]
  rw [he, ConcreteCategory.comp_apply]
  change coordinates (0 : Point E L) j =
    algebraMap k L (chartPull (origin E) (origin_on_chart E) (chartRatio E 1 j))
  rw [origin_chart_values]
  change (![0, 1, 0] : Fin 3 → L) j = _
  fin_cases j <;> simp

private lemma chartZ_of_ne_origin (E : Data k) (z : scheme E) (hz : z ≠ originValue E) :
    z ∈ chart E 2 := by
  let g := (scheme E).fromSpecResidueField z
  have hpt : imagePoint g = z := Scheme.fromSpecResidueField_apply _ _
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (g ≫ structureMap E)
  letI : Algebra k ((scheme E).residueField z) := φ.hom.toAlgebra
  have hg : g ≫ structureMap E =
      Spec.map (CommRingCat.ofHom (algebraMap k ((scheme E).residueField z))) := hφ.symm
  obtain ⟨P, hP⟩ := ((fieldPoints E ((scheme E).residueField z)).2 g).mp hg
  cases P with
  | zero =>
    exfalso
    apply hz
    rw [← hpt, ← hP]
    change imagePoint (specPoint (0 : Point E ((scheme E).residueField z))) = originValue E
    rw [origin_base_extension]
    change origin E (_ : Spec (.of k)) = origin E (IsLocalRing.closedPoint k)
    congr 1
    exact Subsingleton.elim _ _
  | some x y h =>
    rw [← hpt, ← hP]
    exact specPoint_chart (.some x y h)

theorem xPole : XPole.{u} := by
  intro k _ E _
  obtain ⟨_, _, h, hu, hgen, w, hv⟩ := originParameter E
  let O := originValue E
  let R := (scheme E).presheaf.stalk O
  let F := (scheme E).functionField
  let u : R := (scheme E).presheaf.germ _ _ h (chartRatio E 1 0)
  let v : R := (scheme E).presheaf.germ _ _ h (chartRatio E 1 2)
  have hv' : v = u ^ 3 * ↑w := hv
  have hvne : v ≠ 0 := hv' ▸ mul_ne_zero (pow_ne_zero 3 (show u ≠ 0 from hu)) w.ne_zero
  have hgY : genericPoint (scheme E) ∈ chart E 1 :=
    ((genericPoint_spec (scheme E)).mem_open_set_iff (chart E 1).isOpen).mpr ⟨O, Set.mem_univ _, h⟩
  have hgZ : genericPoint (scheme E) ∈ chart E 2 := by
    have hs : chartRatio E 1 2 ≠ 0 := fun hs => hvne (by simp [v, hs])
    have hh := germ_injective_of_isIntegral (scheme E) (genericPoint (scheme E)) hgY
    have hunit : IsUnit ((scheme E).presheaf.germ _ _ hgY (chartRatio E 1 2)) :=
      isUnit_iff_ne_zero.mpr (map_ne_zero_iff _ hh |>.mpr hs)
    have hmem := ((scheme E).toRingedSpace.mem_basicOpen (chartRatio E 1 2)
      (genericPoint (scheme E)) hgY).mpr hunit
    change genericPoint (scheme E) ∈ (scheme E).basicOpen (chartRatio E 1 2) at hmem
    rw [ratio_basicOpen] at hmem
    exact hmem.2
  let x : F := (scheme E).presheaf.germ _ _ hgZ (chartRatio E 2 0)
  have hvx : x * algebraMap R F v = algebraMap R F u := by
    letI : Nonempty (chart E 1) := ⟨⟨O, h⟩⟩
    change x * algebraMap R F ((scheme E).presheaf.germ _ _ h (chartRatio E 1 2)) =
      algebraMap R F ((scheme E).presheaf.germ _ _ h (chartRatio E 1 0))
    rw [Scheme.algebraMap_germ_eq_germToFunctionField, Scheme.algebraMap_germ_eq_germToFunctionField]
    exact ratio_relation E 1 2 0 _ hgY hgZ
  have huF : algebraMap R F u ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr hu
  have hunit : x * (algebraMap R F u) ^ 2 = algebraMap R F (↑w⁻¹ : R) := by
    rw [hv', map_mul, map_pow] at hvx
    apply mul_right_cancel₀ (mul_ne_zero huF ((map_ne_zero_iff _ (IsFractionRing.injective R F)).mpr w.ne_zero))
    calc
      (x * (algebraMap R F u) ^ 2) * (algebraMap R F u * algebraMap R F (w : R)) =
        x * ((algebraMap R F u) ^ 3 * algebraMap R F (w : R)) := by ring
      _ = algebraMap R F u := hvx
      _ = algebraMap R F (↑w⁻¹ : R) * (algebraMap R F u * algebraMap R F (w : R)) := by
        rw [mul_left_comm, ← map_mul, Units.inv_mul, map_one, mul_one]
  refine ⟨h, hgZ, ⟨w⁻¹, hunit⟩, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    change algebraMap R F t = x at ht
    have ht' : t * u ^ 2 = (↑w⁻¹ : R) := IsFractionRing.injective R F
      (by rw [map_mul, map_pow, ht, hunit])
    have hm : u ∈ IsLocalRing.maximalIdeal R := hgen.symm ▸ Ideal.subset_span (Set.mem_singleton _)
    have hm' : (↑w⁻¹ : R) ∈ IsLocalRing.maximalIdeal R := by
      rw [← ht']
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_of_mem _ hm 2 (by decide))
    exact ((IsLocalRing.mem_maximalIdeal _).mp hm') (w⁻¹).isUnit
  · intro z hz
    have hz' := chartZ_of_ne_origin E z hz
    refine ⟨(scheme E).presheaf.germ _ _ hz' (chartRatio E 2 0), ?_⟩
    letI : Nonempty (chart E 2) := ⟨⟨z, hz'⟩⟩
    exact Scheme.algebraMap_germ_eq_germToFunctionField _ hz' _


end Infinity

end FieldPoints

end JointGeometry.ShortWeierstrass.Cubic
