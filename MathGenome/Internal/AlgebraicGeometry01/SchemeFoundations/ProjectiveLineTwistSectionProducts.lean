import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveLineTwistSectionProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierWeilComparison
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Polynomial.Ideal
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open LinearAlgebraicGroups.Specs.OrderedCechComparison (groundRingHomOpen)
open SchemeFoundations.LineBundleSpecs SchemeFoundations.DivisorSpecs
open Specs.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open Specs.SchemeFoundations.ProjectiveLineTwistSectionProducts
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule restrictRing)
open Specs.SchemeFoundations.ChowFirstChernAction
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace SchemeFoundations.ProjectiveLineTwistSectionProducts

open private globalLaurent globalLaurent_eq lowerLaurent laurentOfCoeffs laurentOfCoeffs_single
  chart_scalar chart_affine
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology

open private unitExponent laurentMonomial laurentMonomial_add
  allowedExponents_single sum_unitExponent
  from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

/-- For the fixed projective line, a twist of degree at least -1 has no first cohomology. -/
theorem projectiveLine_twist_isZero_H1 (A : CommRingCat.{u})
    (d : ℤ) (hd : -1 ≤ d) :
    IsZero ((baseCohomologyValue
      (Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec A) 1).hom ⊤ 1).obj
        (twist A 1 d)) := by
  let : IsEmpty (Upper 1 d) := ⟨fun a ↦ by
    obtain ha | ha := a.property
    · omega
    have hs := a.val.property
    change (∑ j : Fin 2, a.val.val j) = d at hs
    rw [Fin.sum_univ_two] at hs
    specialize ha 0
    have ht := a.property.resolve_left (by decide) 1
    omega⟩
  obtain ⟨M⟩ := SchemeFoundations.ProjectiveTwistCohomology.projectiveComparison A 1
  have hz : IsZero (H M.p d 1) :=
    ModuleCat.isZero_iff_subsingleton.mpr
      ((M.upper d).injective.subsingleton)
  have transport {P Q : Over (Spec A)} (h : P = Q) (N : Q.left.Modules)
      (hN : IsZero ((baseCohomologyValue Q.hom ⊤ 1).obj N)) :
      IsZero ((baseCohomologyValue P.hom ⊤ 1).obj
        (cast (congrArg (fun Y : Over (Spec A) ↦ Y.left.Modules) h.symm) N)) := by
    subst Q
    exact hN
  rw [M.actual_twist d]
  exact transport (model_eq A 1 M.p) _ hz

private def projectiveLineExponentEquiv (d : ℕ) :
    Lower 1 (d : ℤ) ≃ {a : Fin 2 →₀ ℕ // a.degree = d} where
  toFun a := by
    have hnonneg := a.property.resolve_left (by decide)
    let N : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j ↦ (a.val.val j).toNat
    refine ⟨N, ?_⟩
    rw [Finsupp.degree_eq_sum]
    have h : (∑ j : Fin 2, (a.val.val j).toNat : ℕ) = d := by
      have he : (∑ j : Fin 2, ((a.val.val j).toNat : ℤ)) = (d : ℤ) := by
        simpa only [Int.toNat_of_nonneg (hnonneg _)] using a.val.property
      exact_mod_cast he
    exact h
  invFun a := by
    refine ⟨⟨fun j ↦ (a.val j : ℤ), ?_⟩, Or.inr (fun _ ↦ Int.natCast_nonneg _)⟩
    have h := a.property
    rw [Finsupp.degree_eq_sum] at h
    simpa only [Nat.cast_sum] using congrArg (fun m : ℕ ↦ (m : ℤ)) h
  left_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    funext j
    exact Int.toNat_of_nonneg (a.property.resolve_left (by decide) j)
  right_inv a := by
    apply Subtype.ext
    ext j
    exact Int.toNat_natCast _

set_option backward.isDefEq.respectTransparency false in
/-- Laurent coefficients of sections on the chosen model of the projective line. -/
def projectiveLineLaurentSections {A : CommRingCat.{u}}
    (M : ProjectiveComparison A 1) (d : ℤ) :
    GlobalSections M.p d ≃ₗ[A] (Lower 1 d →₀ A) :=
  let S := LinearAlgebraicGroups.Specs.OrderedCechComparison.sectionsFunctor
    (Over.mk (Model M.p).hom)
  let L := modelTwist M.p d
  let e : GlobalSections M.p d ≅ H M.p d 0 :=
    (S.rightDerivedZeroIsoSelf.app L).symm ≪≫
      (Specs.SchemeFoundations.AffineCoverCohomology.sectionCohomologyIso (Model M.p).hom 0).app L
  e.toLinearEquiv.trans (M.lower d)

set_option backward.isDefEq.respectTransparency false in
/-- The section with a single nonzero coefficient restricts to the corresponding
Laurent monomial in the chart coordinates. -/
theorem projectiveLine_monomialSection_restrict {A : CommRingCat.{u}}
    (M : ProjectiveComparison A 1) (d : ℤ) {s : Finset (Index 1)} (hs : s.Nonempty)
    (a : Lower 1 d) (c : A) :
    ((M.T.sections d hs).toLinearMap
      (restrictModule le_top ((projectiveLineLaurentSections M d).symm (Finsupp.single a c)))).val =
      (AddMonoidAlgebra.single a.val.val c : LaurentPolynomial A (Index 1)) := by
  change globalLaurent M d hs _ = _
  rw [globalLaurent_eq]
  change lowerLaurent (projectiveLineLaurentSections M d
    ((projectiveLineLaurentSections M d).symm (Finsupp.single a c))) = _
  rw [LinearEquiv.apply_symm_apply]
  exact laurentOfCoeffs_single _ a c

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero comparison identifies sections of a nonnegative twist
with the homogeneous component of the indicated degree. -/
def projectiveLine_homogeneousSections {A : CommRingCat.{u}}
    (M : ProjectiveComparison A 1) (d : ℕ) :
    GlobalSections M.p (d : ℤ) ≃ₗ[A] MvPolynomial.homogeneousSubmodule (Fin 2) A d :=
  (projectiveLineLaurentSections M d).trans <|
    (Finsupp.domLCongr (projectiveLineExponentEquiv d)).trans <|
      (AddMonoidAlgebra.supportedEquivFinsupp _).symm.trans <|
        LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported (σ := Fin 2) (R := A) d).symm


variable {A : CommRingCat.{u}} (M : ProjectiveComparison A 1)

private theorem polynomialToLaurent_injective :
    Function.Injective (polynomialToLaurent A) := by
  intro p q h
  apply AddMonoidAlgebra.ext
  apply Finsupp.mapDomain_injective (f := integralExponents)
  · intro a b hab
    ext i
    exact Int.ofNat_inj.mp (congrFun hab i)
  · exact congrArg AddMonoidAlgebra.coeff h

private theorem chart_formula (d : ℕ) {s : Finset (Fin 2)} (hs : s.Nonempty)
    (x : GlobalSections M.p (d : ℤ)) :
    globalLaurent M d hs x =
      polynomialToLaurent A ((projectiveLine_homogeneousSections M d x).val) := by
  let e := projectiveLineLaurentSections M (d : ℤ)
  let g := (Finsupp.domLCongr (R := A) (projectiveLineExponentEquiv d)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp (R := A) (S := A)
      {a : Fin 2 →₀ ℕ | a.degree = d}).symm
  have he (f : Lower 1 (d : ℤ) →₀ A) :
      ((projectiveLine_homogeneousSections M d (e.symm f)).val) = (g f).val := by
    simp only [projectiveLine_homogeneousSections, LinearEquiv.trans_apply,
      show projectiveLineLaurentSections M (d : ℤ) = e from rfl,
      LinearEquiv.apply_symm_apply, LinearEquiv.coe_ofEq_apply]
    rfl
  have aux (f : Lower 1 (d : ℤ) →₀ A) :
      lowerLaurent f = polynomialToLaurent A (g f).val := by
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, g.map_zero, Submodule.coe_zero, map_zero]
    | add f f' hf hf' =>
      have hadd : (g (f + f')).val = (g f).val + (g f').val :=
        congrArg Subtype.val (g.map_add f f')
      rw [hadd, (polynomialToLaurent A).map_add, ← hf, ← hf', map_add]
    | single a c =>
      rw [show lowerLaurent (Finsupp.single a c) = AddMonoidAlgebra.single a.val.val c from
        laurentOfCoeffs_single _ a c]
      simp only [g, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
      apply AddMonoidAlgebra.ext
      change (AddMonoidAlgebra.single a.val.val c).coeff =
        Finsupp.mapDomain integralExponents
          ((Finsupp.supportedEquivFinsupp (R := A) {m : Fin 2 →₀ ℕ | m.degree = d}).symm
            (Finsupp.single (projectiveLineExponentEquiv d a) c)).val
      rw [Finsupp.supportedEquivFinsupp_symm_single, Finsupp.mapDomain_single]
      have ha : a.val.val = integralExponents (projectiveLineExponentEquiv d a).val := by
        funext i
        exact (Int.toNat_of_nonneg (a.property.resolve_left (by decide) i)).symm
      change Finsupp.single a.val.val c =
        Finsupp.single (integralExponents (projectiveLineExponentEquiv d a).val) c
      rw [ha]

  rw [globalLaurent_eq]
  change lowerLaurent (e x) = _
  simpa only [← he, LinearEquiv.symm_apply_apply] using aux (e x)

private theorem product_chart {d e : ℤ} {s : Finset (Fin 2)} (hs : s.Nonempty)
    (x : GlobalSections M.p d) (y : GlobalSections M.p e) :
    globalLaurent M (d + e) hs ((M.T.mulIso d e).hom.app ⊤ (tensorSection _ _ ⊤ x y)) =
      globalLaurent M d hs x * globalLaurent M e hs y := by
  let U := chart M.G s
  let i : U ⟶ ⊤ := homOfLE le_top
  let f := (M.T.mulIso d e).hom
  have h := PresheafOfModules.naturality_apply f.val i.op (tensorSection _ _ ⊤ x y)
  change f.app U (restrictModule le_top (tensorSection _ _ ⊤ x y)) =
    restrictModule le_top (f.app ⊤ (tensorSection _ _ ⊤ x y)) at h
  have ht := LineBundles.restrictSection_tensorSection i x y
  change restrictModule le_top (tensorSection _ _ ⊤ x y) =
    tensorSection _ _ U (restrictModule le_top x) (restrictModule le_top y) at ht
  rw [ht] at h
  unfold globalLaurent
  rw [← h]
  exact M.T.mul d e hs _ _

private theorem transport_chart {d e : ℤ} (h : d = e) {s : Finset (Fin 2)} (hs : s.Nonempty)
    (x : GlobalSections M.p d) :
    globalLaurent M e hs ((eqToHom (congrArg (modelTwist M.p) h)).app ⊤ x) =
      globalLaurent M d hs x := by
  subst e
  rfl

private theorem product_formula {d e : ℕ}
    (x : GlobalSections M.p (d : ℤ)) (y : GlobalSections M.p (e : ℤ)) :
    (projectiveLine_homogeneousSections M (d + e) (sectionProduct M x y)).val =
      (projectiveLine_homogeneousSections M d x).val *
        (projectiveLine_homogeneousSections M e y).val := by
  apply polynomialToLaurent_injective
  let hs := Finset.singleton_nonempty (0 : Fin 2)
  rw [map_mul, ← chart_formula M _ hs, ← chart_formula M _ hs, ← chart_formula M _ hs]
  unfold sectionProduct
  rw [transport_chart M (Int.natCast_add d e).symm hs, product_chart]

private theorem scalar_formula (a : A) :
    (projectiveLine_homogeneousSections M 0 (groundRingHomOpen (Model M.p) ⊤ a)).val =
      MvPolynomial.C a := by
  apply polynomialToLaurent_injective
  let i : Fin 2 := 0
  let hs := Finset.singleton_nonempty i
  have hf := M.T.frame 0 (Finset.mem_singleton_self i)
  change (M.T.sections 0 hs).toLinearMap
    (restrictModule (M := modelTwist M.p 0) le_rfl (1 : Γ(P M.p, chart M.G {i}))) =
      twistGenerator (Finset.mem_singleton_self i) 0 at hf
  have hr : restrictModule (M := modelTwist M.p 0) le_rfl
      (1 : Γ(P M.p, chart M.G {i})) = (1 : Γ(P M.p, chart M.G {i})) := by
    change restrictRing le_rfl (1 : Γ(P M.p, chart M.G {i})) = 1
    exact map_one _
  rw [hr] at hf
  rw [← chart_formula M _ hs]
  have hres : restrictModule (M := modelTwist M.p 0) le_top
      (groundRingHomOpen (Model M.p) ⊤ a) =
      groundRingHomOpen (Model M.p) (chart M.G {i}) a := by
    rw [LinearAlgebraicGroups.Specs.OrderedCechComparison.groundRingHomOpen_top]
    rfl
  unfold globalLaurent
  rw [hres]
  have hm : groundRingHomOpen (Model M.p) (chart M.G {i}) a =
      groundRingHomOpen (Model M.p) (chart M.G {i}) a • (1 : Γ(P M.p, chart M.G {i})) :=
    (mul_one _).symm
  rw [hm]
  change ((M.T.sections 0 hs).toLinearMap
    (groundRingHomOpen (Model M.p) (chart M.G {i}) a •
      (show Γ(modelTwist M.p 0, chart M.G {i}) from (1 : Γ(P M.p, chart M.G {i}))))).val = _
  rw [map_smulₛₗ]
  change ((M.C.ringEquiv hs (groundRingHomOpen (Model M.p) (chart M.G {i}) a)) •
    (M.T.sections 0 hs).toLinearMap (1 : Γ(P M.p, chart M.G {i}))).val = _
  rw [chart_scalar M.C, hf]
  change (algebraMap A (RingOn A {i}) a).val * (twistGenerator (Finset.mem_singleton_self i) 0).val =
    polynomialToLaurent A (MvPolynomial.C a)
  change (AddMonoidAlgebra.single 0 a : LaurentPolynomial A (Fin 2)) *
      laurentMonomial (0 • unitExponent i) = _
  rw [zero_smul, show laurentMonomial (0 : Fin 2 → ℤ) = (1 : LaurentPolynomial A (Fin 2)) from rfl,
    mul_one]
  apply AddMonoidAlgebra.ext
  change Finsupp.single (0 : Fin 2 → ℤ) a =
    Finsupp.mapDomain integralExponents (Finsupp.single (0 : Fin 2 →₀ ℕ) a)
  rw [Finsupp.mapDomain_single, map_zero]

/-- Simultaneous comparison of all twists with the homogeneous pieces. -/
def projectiveLine_sections (M : ProjectiveComparison A 1) : SectionComparison M where
  homogeneous := projectiveLine_homogeneousSections M
  laurent := projectiveLineLaurentSections M
  monomial_restrict := projectiveLine_monomialSection_restrict M
  chart_formula := chart_formula M
  multiply := product_formula M
  scalar := scalar_formula M

theorem projectiveLine_sectionComparison : sectionsType.{u} := by
  intro A
  obtain ⟨M⟩ := ProjectiveTwistCohomology.projectiveComparison A 1
  exact ⟨M, ⟨projectiveLine_sections M⟩⟩


private theorem polynomialToLaurent_X (j : Fin 2) :
    polynomialToLaurent A (MvPolynomial.X j) = laurentMonomial (unitExponent j) := by
  apply AddMonoidAlgebra.ext
  change Finsupp.mapDomain integralExponents (Finsupp.single (Finsupp.single j 1) 1) =
    Finsupp.single (unitExponent j) 1
  rw [Finsupp.mapDomain_single]
  congr 1
  funext i
  simp [integralExponents, Finsupp.single_apply, unitExponent, Pi.single_apply, eq_comm]

private theorem coordinate_chart (S : SectionComparison M) (i j : Fin 2) :
    globalLaurent M 1 (Finset.singleton_nonempty i) (coordinateSection M S j) =
      laurentMonomial (unitExponent j) := by
  unfold globalLaurent
  change ((M.T.sections ((1 : ℕ) : ℤ) (Finset.singleton_nonempty i)).toLinearMap
    (restrictModule le_top (coordinateSection M S j))).val = _
  rw [S.chart_formula]
  unfold coordinateSection
  rw [LinearEquiv.apply_symm_apply]
  exact polynomialToLaurent_X j

private theorem coordinate_formula (S : SectionComparison M) (i j : Fin 2) :
    restrictModule (V := chart M.G {i}) le_top (coordinateSection M S j) =
      coordinateRatioOn M i j • restrictModule (V := chart M.G {i}) le_top (coordinateSection M S i) := by
  let hs := Finset.singleton_nonempty i
  apply (M.T.sections 1 hs).bijective.injective
  apply Subtype.ext
  rw [map_smulₛₗ]
  change globalLaurent M 1 hs (coordinateSection M S j) =
    (M.C.ringEquiv hs (coordinateRatioOn M i j)).val *
      globalLaurent M 1 hs (coordinateSection M S i)
  rw [coordinate_chart, coordinate_chart]
  have h := M.C.ratio i j
  change M.C.ringEquiv hs (coordinateRatioOn M i j) =
    coordinateRatio j i (Finset.mem_singleton_self i) at h
  rw [h]
  change laurentMonomial (unitExponent j) =
    laurentMonomial (unitExponent j - unitExponent i) * laurentMonomial (unitExponent i)
  rw [← laurentMonomial_add, sub_add_cancel]

theorem projectiveLine_coordinateFormula : coordinateFormulaType.{u} :=
  fun {_} M S i j ↦ coordinate_formula M S i j

private theorem coordinate_frame (S : SectionComparison M) (i : Fin 2) :
    IsIso (sectionMap (restrictModule (V := chart M.G {i}) le_top (coordinateSection M S i))) := by
  let hs := Finset.singleton_nonempty i
  let t := signedFrame (frameOne M.D i)
    ((homToSheaf _ _).app (op (chart M.G {i})) (M.T.dualMap i)) 1
  have hT : IsIso (sectionMap t) := M.T.isFrame i 1
  suffices h : restrictModule (V := chart M.G {i}) le_top (coordinateSection M S i) = t by
    rw [h]
    exact hT
  apply (M.T.sections 1 hs).bijective.injective
  apply Subtype.ext
  change globalLaurent M 1 hs (coordinateSection M S i) = ((M.T.sections 1 hs).toLinearMap t).val
  rw [coordinate_chart]
  have h := M.T.frame 1 (Finset.mem_singleton_self i)
  have hres : restrictModule le_rfl t = t := by
    unfold restrictModule
    rw [show (homOfLE le_rfl : chart M.G {i} ⟶ chart M.G {i}) = 𝟙 _ from Subsingleton.elim _ _]
    simp
  change (M.T.sections 1 hs).toLinearMap (restrictModule le_rfl t) =
    twistGenerator (Finset.mem_singleton_self i) 1 at h
  rw [hres, ← Subtype.val_inj] at h
  rw [h]
  change _ = laurentMonomial (1 • unitExponent i)
  rw [one_smul]

theorem projectiveLine_coordinateFrames : coordinateFramesType.{u} :=
  fun {_} M S i ↦ coordinate_frame M S i


section ChartRings

private def chartPowers (i j : Fin 2) : ℕ →+ (Fin 2 → ℤ) where
  toFun n := n • (unitExponent j - unitExponent i)
  map_zero' := zero_nsmul _
  map_add' m n := add_nsmul _ m n

private theorem chartPowers_apply (i j : Fin 2) (hij : j ≠ i) (n : ℕ) :
    chartPowers i j n j = n ∧ chartPowers i j n i = -(n : ℤ) := by
  simp [chartPowers, unitExponent, hij, Ne.symm hij, nsmul_eq_mul]

private theorem chartPowers_allowed (i j : Fin 2) (hij : j ≠ i) (n : ℕ) :
    AllowedExponent {i} 0 (chartPowers i j n) := by
  obtain ⟨hj, hi⟩ := chartPowers_apply i j hij n
  have hfin (k : Fin 2) (hk : k ≠ i) : k = j := by
    omega
  constructor
  · change (∑ k, (n : ℤ) * (unitExponent j k - unitExponent i k)) = 0
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_unitExponent, sum_unitExponent,
      sub_self, mul_zero]
  · intro k hk
    rw [hfin k fun h => hk (Finset.mem_singleton.mpr h), hj]
    exact Int.natCast_nonneg _

private theorem chartPowers_surjective (i j : Fin 2) (hij : j ≠ i)
    (a : Fin 2 → ℤ) (ha : AllowedExponent {i} 0 a) :
    ∃ n, chartPowers i j n = a := by
  have hnonneg := ha.2 j (by simpa using hij)
  refine ⟨(a j).toNat, ?_⟩
  obtain ⟨hj, hi⟩ := chartPowers_apply i j hij (a j).toNat
  rw [Int.toNat_of_nonneg hnonneg] at hi hj
  have hsum := ha.1
  have huniv : (Finset.univ : Finset (Fin 2)) = {i, j} := by
    ext k
    simp only [Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [huniv, Finset.sum_pair (Ne.symm hij)] at hsum
  funext k
  have hk : k = i ∨ k = j := by omega
  rcases hk with hk | hk
  · rw [hk, hi]
    omega
  · rw [hk, hj]

private def polynomialChartHom (A : CommRingCat.{u}) (i j : Fin 2) (hij : j ≠ i) :
    Polynomial A →+* RingOn A {i} := by
  let f := (AddMonoidAlgebra.mapDomainRingHom A (chartPowers i j)).comp
    (Polynomial.toFinsuppIso A).toRingHom
  refine f.codRestrict (RingOn A {i}).toSubring ?_
  intro p a ha
  by_contra hn
  exact ha (Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨n, rfl⟩
    exact hn (chartPowers_allowed i j hij n)))

private theorem polynomialChartHom_bijective (A : CommRingCat.{u}) (i j : Fin 2) (hij : j ≠ i) :
    Function.Bijective (polynomialChartHom A i j hij) := by
  constructor
  · intro p q h
    apply (Polynomial.toFinsuppIso A).injective
    apply AddMonoidAlgebra.mapDomain_injective (f := chartPowers i j)
    · intro m n e
      have hm := (chartPowers_apply i j hij m).1
      have hn := (chartPowers_apply i j hij n).1
      rw [e, hn] at hm
      exact Int.ofNat_inj.mp hm.symm
    · exact congrArg Subtype.val h
  · intro q
    let f := polynomialChartHom A i j hij
    change q ∈ f.range
    have hsingle (a : Fin 2 → ℤ) (ha : a ∈ q.val.coeff.support) :
        (⟨AddMonoidAlgebra.single a (q.val.coeff a),
          allowedExponents_single (q.property a (Finsupp.mem_support_iff.mp ha)) _⟩ :
            RingOn A {i}) ∈ f.range := by
      obtain ⟨n, hn⟩ := chartPowers_surjective i j hij a
        (q.property a (Finsupp.mem_support_iff.mp ha))
      refine ⟨Polynomial.monomial n (q.val.coeff a), Subtype.ext ?_⟩
      change AddMonoidAlgebra.mapDomainRingHom A (chartPowers i j)
        (AddMonoidAlgebra.single n (q.val.coeff a)) = AddMonoidAlgebra.single a (q.val.coeff a)
      exact AddMonoidAlgebra.mapDomain_single.trans (congrArg
        (fun m => AddMonoidAlgebra.single m (q.val.coeff a)) hn)
    let t (a : q.val.coeff.support) : RingOn A {i} :=
      ⟨AddMonoidAlgebra.single a.val (q.val.coeff a.val),
        allowedExponents_single (q.property _ (Finsupp.mem_support_iff.mp a.property)) _⟩
    have ht : (∑ a : q.val.coeff.support, t a) = q := by
      apply Subtype.ext
      rw [show (↑(∑ a : q.val.coeff.support, t a) : LaurentPolynomial A (Fin 2)) =
        ∑ a : q.val.coeff.support, (t a).val from map_sum ((RingOn A {i}).val) _ _]
      rw [Finset.sum_coe_sort q.val.coeff.support (fun a => AddMonoidAlgebra.single a (q.val.coeff a))]
      exact AddMonoidAlgebra.sum_coeff_single q.val
    rw [← ht]
    exact sum_mem fun a _ => hsingle a.val a.property

private def polynomialChart (i j : Fin 2) (hij : j ≠ i) : Polynomial A ≃+* Γ(P M.p, chart M.G {i}) :=
  (RingEquiv.ofBijective (polynomialChartHom A i j hij) (polynomialChartHom_bijective A i j hij)).trans
    (M.C.ringEquiv (Finset.singleton_nonempty i)).symm

private theorem polynomialChart_X (i j : Fin 2) (hij : j ≠ i) :
    polynomialChart M i j hij Polynomial.X = coordinateRatioOn M i j := by
  apply (M.C.ringEquiv (Finset.singleton_nonempty i)).injective
  rw [show M.C.ringEquiv (Finset.singleton_nonempty i) (coordinateRatioOn M i j) = _ from M.C.ratio i j]
  unfold polynomialChart
  rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  apply Subtype.ext
  change AddMonoidAlgebra.mapDomainRingHom A (chartPowers i j) (AddMonoidAlgebra.single 1 1) =
    AddMonoidAlgebra.single (unitExponent j - unitExponent i) 1
  rw [show AddMonoidAlgebra.mapDomainRingHom A (chartPowers i j) (AddMonoidAlgebra.single 1 1) =
    AddMonoidAlgebra.single (chartPowers i j 1) 1 from AddMonoidAlgebra.mapDomain_single]
  change (AddMonoidAlgebra.single (1 • (unitExponent j - unitExponent i)) (1 : A)) = _
  rw [one_nsmul]

private theorem polynomialChart_C (i j : Fin 2) (hij : j ≠ i) (a : A) :
    polynomialChart M i j hij (Polynomial.C a) = groundRingHomOpen (Model M.p) (chart M.G {i}) a := by
  apply (M.C.ringEquiv (Finset.singleton_nonempty i)).injective
  rw [chart_scalar M.C]
  unfold polynomialChart
  rw [RingEquiv.trans_apply, RingEquiv.apply_symm_apply]
  apply Subtype.ext
  change AddMonoidAlgebra.mapDomainRingHom A (chartPowers i j) (AddMonoidAlgebra.single 0 a) =
    AddMonoidAlgebra.single 0 a
  rw [show AddMonoidAlgebra.mapDomainRingHom A (chartPowers i j) (AddMonoidAlgebra.single 0 a) =
    AddMonoidAlgebra.single (chartPowers i j 0) a from AddMonoidAlgebra.mapDomain_single, map_zero]

end ChartRings


section Geometry

open LinearAlgebraicGroups.Specs.ArithmeticProjectiveFiniteness (projectiveSpace homogeneousGrading)
open IsLocalRing Order

attribute [local instance] MvPolynomial.gradedAlgebra

private theorem chart_mem (x : P M.p) : ∃ i : Fin 2, x ∈ chart M.G {i} := by
  have hx : x ∈ (⨆ i, chart M.G {i}) := by rw [M.C.cover]; trivial
  exact Opens.mem_iSup.mp hx

private theorem projectiveLine_isLocallyNoetherian {k : Type u} [Field k]
    (M : ProjectiveComparison (CommRingCat.of k) 1) : IsLocallyNoetherian (P M.p) := by
  let U (i : Fin 2) : (P M.p).affineOpens := ⟨chart M.G {i}, chart_affine M.C (Finset.singleton_nonempty i)⟩
  apply isLocallyNoetherian_of_affine_cover (S := U) M.C.cover
  intro i
  let j : Fin 2 := 1 - i
  have hj : j ≠ i := by fin_cases i <;> decide
  exact isNoetherianRing_of_ringEquiv _ (polynomialChart M i j hj)

private theorem absolute_irreducible {k : Type u} [Field k] :
    IrreducibleSpace (projectiveSpace k 1).left := by
  let G := homogeneousGrading k 1
  let z : ProjectiveSpectrum G := ⟨⊥, by
    change (⊥ : Ideal (MvPolynomial (Fin 2) k)).IsPrime
    infer_instance, by
    intro h
    have hx : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) ∈ HomogeneousIdeal.irrelevant G :=
      HomogeneousIdeal.mem_irrelevant_of_mem G (i := 1) (by decide) (MvPolynomial.isHomogeneous_X k 0)
    exact MvPolynomial.X_ne_zero 0 (Ideal.mem_bot.mp (h hx))⟩
  change IrreducibleSpace (ProjectiveSpectrum G)
  apply (irreducibleSpace_def _).mpr
  change IsIrreducible (Set.univ : Set (ProjectiveSpectrum G))
  have hz : closure ({z} : Set (ProjectiveSpectrum G)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact (ProjectiveSpectrum.le_iff_mem_closure G z y).mp
      (show (⊥ : HomogeneousIdeal G) ≤ y.asHomogeneousIdeal from bot_le)
  rw [← hz]
  exact (isIrreducible_singleton (x := z)).closure

private theorem projectiveLine_isIntegral {k : Type u} [Field k]
    (M : ProjectiveComparison (CommRingCat.of k) 1) : IsIntegral (P M.p) := by
  let U (i : Fin 2) := chart M.G {i}
  let cover := (P M.p).openCoverOfIsOpenCover U M.C.cover
  haveI : ∀ i, IsReduced (cover.X i) := by
    intro i
    change Fin 2 at i
    let h := chart_affine M.C (Finset.singleton_nonempty i)
    let j : Fin 2 := 1 - i
    have hj : j ≠ i := by fin_cases i <;> decide
    haveI : IsDomain Γ(P M.p, U i) :=
      (polynomialChart M i j hj).symm.toMulEquiv.isDomain _
    change IsReduced (U i).toScheme
    exact isReduced_of_isOpenImmersion h.isoSpec.hom
  letI : IsReduced (P M.p) := IsReduced.of_openCover _ cover
  letI : IrreducibleSpace (projectiveSpace k 1).left := absolute_irreducible
  letI : IrreducibleSpace (P M.p) := M.C.compare.hom.homeomorph.irreducibleSpace_iff.mp inferInstance
  exact isIntegral_of_irreducibleSpace_of_isReduced _

private theorem basicOpen_coordinateRatio (i j : Fin 2) :
    (P M.p).basicOpen (coordinateRatioOn M i j) = chart M.G (insert j {i}) := by
  let hs := Finset.singleton_nonempty i
  let f := M.C.compare.hom
  let r := coordinateRatioOn M i j
  have he := (M.C.ringEquiv_apply hs r).symm.trans (M.C.ratio i j)
  have he' := congrArg (projectiveChartRingEquiv A 1 hs).symm he
  rw [RingEquiv.symm_apply_apply] at he'
  change f.appLE (chart M.G {i}) (standardOpen A 1 {i}) (M.C.preimage {i}).ge r =
    projectiveChartScalar A 1 {i} (coordinateRatio j i (Finset.mem_singleton_self i)) at he'
  have h := basicOpen_projectiveChartRatio A 1 j i (Finset.mem_singleton_self i)
  rw [← he', Scheme.basicOpen_appLE, ← M.C.preimage] at h
  rw [inf_eq_right.mpr (f.preimage_mono ((P M.p).basicOpen_le r))] at h
  rw [← M.C.preimage (insert j {i})] at h
  change M.C.compare.hom ⁻¹ᵁ (P M.p).basicOpen r =
    M.C.compare.hom ⁻¹ᵁ chart M.G (insert j {i}) at h
  have e := congrArg (fun U => M.C.compare.inv ⁻¹ᵁ U) h
  simpa only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage] using e

private theorem chart_pair :
    chart M.G ({0, 1} : Finset (Fin 2)) = chart M.G ({0} : Finset (Fin 2)) ⊓ chart M.G {1} := by
  have e : Function.Injective (fun U : (P M.p).Opens => M.C.compare.hom ⁻¹ᵁ U) := by
    intro U V h
    have h' := congrArg (fun W => M.C.compare.inv ⁻¹ᵁ W) h
    simpa only [← Scheme.Hom.comp_preimage, Iso.inv_hom_id, Scheme.Hom.id_preimage] using h'
  apply e
  change M.C.compare.hom ⁻¹ᵁ chart M.G ({0, 1} : Finset (Fin 2)) =
    M.C.compare.hom ⁻¹ᵁ (chart M.G {0} ⊓ chart M.G {1})
  rw [Scheme.Hom.preimage_inf, M.C.preimage, M.C.preimage, M.C.preimage]
  ext y
  change y ∈ standardOpen A 1 ({0, 1} : Finset (Fin 2)) ↔
    y ∈ standardOpen A 1 ({0} : Finset (Fin 2)) ∧ y ∈ standardOpen A 1 {1}
  simp only [mem_standardOpen, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

private theorem residueDegree_of_section {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (s : Spec (.of k) ⟶ X) (h : s ≫ p = 𝟙 _) (z : Spec (.of k)) :
    p.residueDegree (s z) = 1 := by
  let i := p.residueFieldMap (s z)
  let j := s.residueFieldMap z
  haveI : IsIso (i ≫ j) := by
    change IsIso ((p.residueFieldMap (s z)) ≫ s.residueFieldMap z)
    rw [← Scheme.residueFieldMap_comp]
    have aux (f : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (hf : f = 𝟙 _) :
        IsIso (f.residueFieldMap z) := by
      subst f
      rw [Scheme.residueFieldMap_id]
      exact (Iso.refl ((Spec (CommRingCat.of k)).residueField z)).isIso_hom
    exact aux _ h
  have hsurj : Function.Surjective i := by
    intro y
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso (i ≫ j)).surjective (j y)
    exact ⟨a, j.hom.injective ha⟩
  letI := i.hom.toAlgebra
  exact Module.finrank_of_bijective_algebraMap ⟨i.hom.injective, hsurj⟩

private theorem coordinate_zero_point {k : Type u} [Field k]
    (M : ProjectiveComparison (CommRingCat.of k) 1) :
    let U := chart M.G ({1} : Finset (Fin 2))
    let hU := chart_affine M.C (Finset.singleton_nonempty (1 : Fin 2))
    ∃ (x : P M.p) (hx : x ∈ U), IsClosed ({x} : Set (P M.p)) ∧
      (Model M.p).hom.residueDegree x = 1 ∧
      (hU.primeIdealOf ⟨x, hx⟩).asIdeal = Ideal.span {coordinateRatioOn M 1 0} := by
  let U := chart M.G ({1} : Finset (Fin 2))
  let hU := chart_affine M.C (Finset.singleton_nonempty (1 : Fin 2))
  let e := polynomialChart M (1 : Fin 2) (0 : Fin 2) (by decide)
  let a : Γ(P M.p, U) →+* k := (Polynomial.evalRingHom 0).comp e.symm.toRingHom
  let q : Spec (CommRingCat.of k) ⟶ P M.p := Spec.map (CommRingCat.ofHom a) ≫ hU.fromSpec
  let z := closedPoint k
  let y : Spec Γ(P M.p, U) := Spec.map (CommRingCat.ofHom a) z
  let x := q z
  have hx : x ∈ U := by
    change hU.fromSpec y ∈ (U : Set (P M.p))
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self y
  have hq : q ≫ (Model M.p).hom = 𝟙 _ := by
    let V := (⊤ : (Spec (CommRingCat.of k)).Opens)
    let hV := isAffineOpen_top (Spec (CommRingCat.of k))
    change (Spec.map (CommRingCat.ofHom a) ≫ hU.fromSpec) ≫ (Model M.p).hom = _
    have htop : U ≤ (Model M.p).hom ⁻¹ᵁ V := by rw [Scheme.Hom.preimage_top]; exact le_top
    rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec _ hV hU htop,
      ← Spec.map_comp_assoc, IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp,
      ← Spec.map_id]
    congr 1
    ext r
    change a (groundRingHomOpen (Model M.p) U r) = r
    rw [← polynomialChart_C M 1 0 (by decide)]
    change Polynomial.eval 0 (e.symm (e (Polynomial.C r))) = r
    rw [RingEquiv.symm_apply_apply, Polynomial.eval_C]
  letI : IsClosedImmersion q := isClosedImmersion_of_comp_eq_id _ _ hq
  have hc : IsClosed ({x} : Set (P M.p)) := by
    have H : Set.range q = {x} := by
      ext w
      exact ⟨fun ⟨s, hs⟩ => Set.mem_singleton_iff.mpr (hs.symm.trans (congrArg q (Subsingleton.elim s z))),
        fun hw => ⟨z, (Set.mem_singleton_iff.mp hw).symm⟩⟩
    rw [← H]
    exact q.isClosedEmbedding.isClosed_range
  refine ⟨x, hx, hc, residueDegree_of_section _ q hq z, ?_⟩
  have hpoint : hU.primeIdealOf ⟨x, hx⟩ = y :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf ⟨x, hx⟩)
  rw [hpoint]
  change Ideal.comap a (maximalIdeal k) = Ideal.span {coordinateRatioOn M 1 0}
  rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, ← polynomialChart_X M 1 0 (by decide)]
  change RingHom.ker ((Polynomial.evalRingHom 0).comp e.symm.toRingHom) = Ideal.span {e Polynomial.X}
  change (RingHom.ker (Polynomial.evalRingHom 0)).comap e.symm.toRingHom = _
  rw [Polynomial.ker_evalRingHom, Polynomial.C_0, sub_zero]
  change Ideal.comap (↑e.symm : Γ(P M.p, U) →+* Polynomial k) _ = _
  calc
    _ = Ideal.map (↑e : Polynomial k →+* Γ(P M.p, U)) (Ideal.span {Polynomial.X}) :=
      Ideal.comap_symm e
    _ = _ := by rw [Ideal.map_span, Set.image_singleton]; rfl

private theorem germ_isUnit_iff_notMem {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)
    (x : U) (t : Γ(X, U)) :
    IsUnit (X.presheaf.germ U x.val x.property t) ↔ t ∉ (hU.primeIdealOf x).asIdeal := by
  rw [hU.primeIdealOf_eq_map_closedPoint]
  change IsUnit (X.presheaf.germ U x.val x.property t) ↔
    X.presheaf.germ U x.val x.property t ∉ maximalIdeal (X.presheaf.stalk x.val)
  exact IsLocalRing.notMem_maximalIdeal.symm

private theorem ord_eq_one_of_maximal_generator {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    {U : X.Opens} [Nonempty U] (x : U) (r : Γ(X, U)) (hr : r ≠ 0)
    (hU : IsAffineOpen U) (hp : (hU.primeIdealOf x).asIdeal = Ideal.span {r}) :
    X.ord (X.germToFunctionField U r) x.val = 1 := by
  let R := X.presheaf.stalk x.val
  let g : R := X.presheaf.germ U x.val x.property r
  let p := (hU.primeIdealOf x).asIdeal
  letI := (X.presheaf.germ U x.val x.property).hom.toAlgebra
  haveI : IsLocalization.AtPrime R p := hU.isLocalization_stalk x
  change p = Ideal.span {r} at hp
  have hgi : algebraMap R X.functionField g = X.germToFunctionField U r :=
    X.algebraMap_germ_eq_germToFunctionField x.property r
  have hne : X.germToFunctionField U r ≠ 0 :=
    (map_ne_zero_iff _ (X.germToFunctionField_injective U)).mpr hr
  have hg : g ≠ 0 := by intro hg; apply hne; rw [← hgi, hg, map_zero]
  have hspan : Ideal.span {g} = maximalIdeal R := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p R, hp, Ideal.map_span, Set.image_singleton]
    rfl
  have hu : ¬ IsUnit g := mem_nonunits_iff.mp
    ((IsLocalRing.mem_maximalIdeal _).mp (hspan ▸ Ideal.mem_span_singleton_self g))
  have hheight : (maximalIdeal R).height = 1 := by
    rw [← hspan]
    exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_iff_ne_zero.mpr hg) hu
  have hc : coheight x.val = 1 := by
    apply WithBot.coe_injective
    rw [← ringKrullDim_stalk_eq_coheight, ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, hheight]
  have hord : Ring.ord R g = 1 := by
    rw [Ring.ord, Module.length_eq_one_iff]
    letI : (Ideal.span {g}).IsMaximal := hspan.symm ▸ inferInstanceAs (maximalIdeal R).IsMaximal
    letI := Ideal.Quotient.field (Ideal.span {g})
    rw [isSimpleModule_iff_isSimpleModule_of_algebraMap_surjective (S := R ⧸ Ideal.span {g})
      Ideal.Quotient.mk_surjective]
    infer_instance
  rw [Scheme.ord_eq_iff hc hne, ← hgi]
  haveI : Ring.KrullDimLE 1 R := krullDimLE_of_coheight_le hc.le
  change Ring.ordFrac R (algebraMap R X.functionField g) = _
  rw [Ring.ordFrac_eq_ord R hg]
  exact Ring.ordMonoidWithZeroHom_eq_coe R (mem_nonZeroDivisors_iff_ne_zero.mpr hg) (n := 1) hord

end Geometry

open private frameStalkEquiv germ_restrict germ_smul from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles

theorem projectiveLine_coordinateDivisor : coordinateDivisorType.{u} := by
  classical
  intro k _ M S
  let X := P M.p
  letI : IsIntegral X := projectiveLine_isIntegral M
  letI : IsLocallyNoetherian X := projectiveLine_isLocallyNoetherian M
  let U (i : Fin 2) := chart M.G {i}
  let L := modelTwist M.p 1
  let t (i : Fin 2) : Section L (U i) := restrictModule le_top (coordinateSection M S i)
  have ht (i : Fin 2) : IsIso (sectionMap (t i)) := coordinate_frame M S i
  let hU := chart_affine M.C (Finset.singleton_nonempty (1 : Fin 2))
  obtain ⟨x, hx, hclosed, hdegree, hprime⟩ := coordinate_zero_point M
  let r : Γ(X, U 1) := coordinateRatioOn M 1 0
  have hr : r ≠ 0 := by
    rw [show r = _ from (polynomialChart_X M 1 0 (by decide)).symm]
    exact (map_ne_zero_iff _ (polynomialChart M 1 0 (by decide)).injective).2 Polynomial.X_ne_zero
  have hη (i : Fin 2) {y : X} (hy : y ∈ U i) : genericPoint X ∈ U i :=
    (genericPoint_spec X).mem_open_set_iff (U i).isOpen |>.mpr ⟨y, trivial, hy⟩
  let η := genericPoint X
  let s : Section L ⊤ := coordinateSection M S 0
  have hη₁ : η ∈ U 1 := hη 1 hx
  letI : Nonempty (U 1) := ⟨⟨x, hx⟩⟩
  let a := X.germToFunctionField (U 1) r
  have ha : a ≠ 0 := (map_ne_zero_iff _ (X.germToFunctionField_injective _)).2 hr
  have hgs : germ η (by trivial) s = a • germ η hη₁ (t 1) := by
    calc
      germ η (by trivial) s = germ η hη₁ (restrictModule le_top s) :=
        (germ_restrict s (homOfLE le_top) η hη₁).symm
      _ = germ η hη₁ (r • t 1) := congrArg (germ η hη₁) (coordinate_formula M S 1 0)
      _ = _ := germ_smul (t 1) r η hη₁
  let rs : RationalSection L := ⟨germ η (by trivial) s, by
    rw [hgs]
    let E := frameStalkEquiv (t 1) (ht 1) η hη₁
    exact fun hz => ha (E.injective (hz.trans (E.map_zero).symm))⟩
  let a1 : X.functionFieldˣ := Units.mk0 a ha
  have hunit (y : U 1) :
      IsUnit (X.presheaf.germ (U 1) y.val y.property r) ↔ y.val ≠ x := by
    rw [germ_isUnit_iff_notMem hU]
    have hp : (Ideal.span {r}).IsMaximal := by
      rw [← hprime]
      exact hU.primeIdealOf_isMaximal_of_isClosed ⟨x, hx⟩ hclosed
    constructor
    · intro hn e
      have hEq : y = ⟨x, hx⟩ := Subtype.ext e
      exact hn (hEq.symm ▸ hprime.symm ▸ Ideal.mem_span_singleton_self r)
    · intro hne hy
      have hp' := hp.eq_of_le (hU.primeIdealOf y).isPrime.ne_top
        ((Ideal.span_singleton_le_iff_mem _).mpr hy)
      have heq : hU.primeIdealOf ⟨x, hx⟩ = hU.primeIdealOf y :=
        PrimeSpectrum.ext (hprime.trans hp')
      exact hne ((hU.fromSpec_primeIdealOf y).symm.trans
        ((congrArg hU.fromSpec heq).symm.trans (hU.fromSpec_primeIdealOf ⟨x, hx⟩)))
  have hchart (y : U 1) : y.val ∈ U 0 ↔ y.val ≠ x := by
    have hopen : X.basicOpen r = U 0 ⊓ U 1 :=
      (basicOpen_coordinateRatio M 1 0).trans (chart_pair M)
    have H := (X.mem_basicOpen r y.val y.property).trans (hunit y)
    rw [hopen, Opens.mem_inf, and_iff_left y.property] at H
    exact H
  have hx₀ : x ∉ U 0 := fun h => (hchart ⟨x, hx⟩).mp h rfl
  have hu₀ (y : X) (hy : y ∉ U 0) : y ∈ U 1 := by
    obtain ⟨i, hi⟩ := chart_mem M y
    have hii : i = 0 ∨ i = 1 := by omega
    rcases hii with rfl | rfl
    · exact (hy hi).elim
    · exact hi
  have hagree (y : U 1) (hy : y.val ∈ U 0) : equationClass y.val a1 = 1 := by
    apply (QuotientGroup.eq_one_iff _).2
    obtain ⟨b, hb⟩ := (hunit y).mpr ((hchart y).mp hy)
    refine ⟨b, Units.ext ?_⟩
    change algebraMap (X.presheaf.stalk y.val) X.functionField (b : X.presheaf.stalk y.val) = a
    rw [hb]
    exact X.algebraMap_germ_eq_germToFunctionField y.property r
  let eqn (y : (⊤ : X.Opens)) : CartierFiber X y.val :=
    if y.val ∈ U 0 then equationClass y.val 1 else equationClass y.val a1
  have he₀ (y : U 0) : eqn ⟨y.val, trivial⟩ = equationClass y.val 1 := by
    exact ite_eq_left y.property
  have he₁ (y : U 1) : eqn ⟨y.val, trivial⟩ = equationClass y.val a1 := by
    by_cases hy : y.val ∈ U 0
    · change (if y.val ∈ U 0 then equationClass y.val 1 else equationClass y.val a1) = _
      rw [ite_eq_left hy, map_one, hagree y hy]
    · exact ite_eq_right hy
  let D : CartierDiv X := Additive.ofMul ⟨eqn, by
    intro y
    by_cases hy : y.val ∈ U 0
    · exact ⟨U 0, hy, homOfLE le_top, 1, he₀⟩
    · exact ⟨U 1, hu₀ y.val hy, homOfLE le_top, a1, he₁⟩⟩
  have hD : IsSectionDivisor rs D := by
    intro y
    by_cases hy : y ∈ U 0
    · have hη₀ := hη 0 hy
      refine ⟨U 0, hy, hη₀, t 0, ht 0, 1, ?_, he₀⟩
      change germ η (by trivial) s = (1 : X.functionField) • germ η hη₀ (t 0)
      rw [one_smul]
      exact (germ_restrict s (homOfLE le_top) η hη₀).symm
    · exact ⟨U 1, hu₀ y hy, hη₁, t 1, ht 1, a1, hgs, he₁⟩
  let W := CartierWeilComparison.toWeil X D
  have hW : IsDivisorCycle D W := fun y V hy f hf ↦ CartierWeilComparison.toWeil_equation hf ⟨y, hy⟩
  refine ⟨inferInstance, inferInstance, x, rs, D, W, hx, hx₀, hclosed, hdegree, rfl, hD, hW, ?_⟩
  intro y
  by_cases hy : y = x
  · subst y
    rw [ite_eq_left rfl, hW x (U 1) hx a1 he₁]
    exact ord_eq_one_of_maximal_generator ⟨x, hx⟩ r hr hU hprime
  · rw [ite_eq_right hy]
    have hy₀ : y ∈ U 0 := by
      obtain ⟨i, hi⟩ := chart_mem M y
      have hii : i = 0 ∨ i = 1 := by omega
      rcases hii with rfl | rfl
      · exact hi
      · exact (hchart ⟨y, hi⟩).mpr hy
    rw [hW y (U 0) hy₀ 1 he₀]
    have h := Scheme.ord_mul (x := y) (one_ne_zero : (1 : X.functionField) ≠ 0) one_ne_zero
    rw [one_mul] at h
    change X.ord (1 : X.functionField) y = 0
    omega


end SchemeFoundations.ProjectiveLineTwistSectionProducts
