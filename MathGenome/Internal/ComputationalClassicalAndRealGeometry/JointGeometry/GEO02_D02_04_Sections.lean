import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_04_Sections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_PlaneCurve
import Batteries.Tactic.OpenPrivate

noncomputable section

set_option linter.style.haveILetI false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open scoped AlgebraicGeometry
open LinearAlgebraicGroups.Specs.OrderedCechComparison (sectionsFunctor cohomologyZero sectionsPullback pushforwardSectionsIso)

universe u

namespace JointGeometry.PlaneCurveSections

open Specs.JointGeometry.PlaneCurveSections
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (Equation)
open Specs.SchemeFoundations.ProjectiveTwistCohomology
open Specs.SchemeFoundations.ProjectiveTwistSheaves (Model modelTwist chart)
open Specs.SchemeFoundations.AffineCoverCohomology (sectionCohomologyIso)
open Specs.SchemeFoundations.ProjTwistingLine (restrictModule)
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
  (LaurentPolynomial)

open private polynomialExponent polynomialToLaurent polynomialToLaurent_monomial
  polynomialToLaurent_injective from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

open private globalLaurent globalLaurent_eq lowerLaurent lowerLaurent_coeff laurentOfCoeffs laurentOfCoeffs_single
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology

variable {k : Type u} [Field k]

/-! Ambient global sections and homogeneous polynomial coordinates. -/

private def exponentEquiv (m : ℕ) :
    {e : Fin 3 →₀ ℕ // e.degree = m} ≃ Lower 2 (m : ℤ) where
  toFun e := ⟨⟨polynomialExponent e.val, by
    change ∑ i : Fin 3, (e.val i : ℤ) = (m : ℤ)
    exact_mod_cast (Finsupp.degree_eq_sum e.val).symm.trans e.property⟩,
    Or.inr (fun i => Int.natCast_nonneg _)⟩
  invFun e := ⟨Finsupp.equivFunOnFinite.symm (fun i => (e.val.val i).toNat), by
    rw [Finsupp.degree_eq_sum]
    have h (i : Fin 3) : ((e.val.val i).toNat : ℤ) = e.val.val i :=
      Int.toNat_of_nonneg (e.property.resolve_left (by decide) i)
    have hs : (∑ i : Fin 3, ((e.val.val i).toNat : ℤ)) = (m : ℤ) := by
      simpa only [h] using e.val.property
    exact_mod_cast hs⟩
  left_inv e := by
    apply Subtype.ext
    ext i
    exact Int.toNat_natCast _
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Int.toNat_of_nonneg (e.property.resolve_left (by decide) i)

private def formSupport (m : ℕ) :
    Equation k m ≃ₗ[k] ({e : Fin 3 →₀ ℕ // e.degree = m} →₀ k) :=
  (LinearEquiv.ofEq _ _ (MvPolynomial.homogeneousSubmodule_eq_finsupp_supported
    (σ := Fin 3) (R := k) m)).trans (AddMonoidAlgebra.supportedEquivFinsupp _)

private def formCoefficients (m : ℕ) : Equation k m ≃ₗ[k] (Lower 2 (m : ℤ) →₀ k) :=
  (formSupport m).trans (Finsupp.domLCongr (exponentEquiv m))

private def sectionsToCohomology (M : ProjectiveComparison (.of k) 2) (a : ℤ) :
    GlobalSections M.p a ≅ H M.p a 0 :=
  ((cohomologyZero (Over.mk (Model M.p).hom)).symm ≪≫
    sectionCohomologyIso (Model M.p).hom 0).app (modelTwist M.p a)

private def ambientCoefficients (M : ProjectiveComparison (.of k) 2) (a : ℤ) :
    GlobalSections M.p a ≃ₗ[k] (Lower 2 a →₀ k) :=
  (sectionsToCohomology M a).toLinearEquiv.trans (M.lower a)

private def ambientSections (M : ProjectiveComparison (.of k) 2) (m : ℕ) :
    Equation k m ≃ₗ[k] GlobalSections M.p (m : ℤ) :=
  (formCoefficients m).trans (ambientCoefficients M (m : ℤ)).symm

private theorem ambient_negative_subsingleton (M : ProjectiveComparison (.of k) 2)
    {a : ℤ} (ha : a < 0) : Subsingleton (GlobalSections M.p a) := by
  have : IsEmpty (Lower 2 a) := ⟨fun e => by
    have h : 0 ≤ ∑ i : Fin 3, e.val.val i :=
      Finset.sum_nonneg (fun i _ => e.property.resolve_left (by decide) i)
    exact (not_le_of_gt ha) (e.val.property ▸ h)⟩
  exact (ambientCoefficients M a).injective.subsingleton


private theorem lowerLaurent_formCoefficients {m : ℕ} (p : Equation k m) :
    lowerLaurent (A := CommRingCat.of k) (n := 2) (formCoefficients m p) = polynomialToLaurent p.val := by
  classical
  let s : Set (Fin 3 →₀ ℕ) := {e | e.degree = m}
  obtain ⟨f, rfl⟩ := (formSupport (k := k) m).symm.surjective p
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg =>
    simp only [map_add, Submodule.coe_add] at *
    exact congrArg₂ (· + ·) hf hg
  | single a b =>
    have he : formCoefficients m ((formSupport m).symm (Finsupp.single a b)) =
        Finsupp.single (exponentEquiv m a) b := by
      simp [formCoefficients]
    have hp : ((formSupport m).symm (Finsupp.single a b)).val =
        MvPolynomial.monomial a.val b := by
      simp only [formSupport, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
        LinearEquiv.coe_ofEq_apply]
      change AddMonoidAlgebra.ofCoeff
        (((Finsupp.supportedEquivFinsupp (R := k) (M := k) s).symm
          (Finsupp.single a b)).val) = _
      rw [Finsupp.supportedEquivFinsupp_symm_single, AddMonoidAlgebra.ofCoeff_single]
      exact MvPolynomial.single_eq_monomial _ _
    rw [he, hp, polynomialToLaurent_monomial]
    exact laurentOfCoeffs_single _ _ _

private theorem ambientSections_laurent (M : ProjectiveComparison (.of k) 2) {m : ℕ}
    (p : Equation k m) {s : Finset (Fin 3)} (hs : s.Nonempty) :
    globalLaurent M (m : ℤ) hs (ambientSections M m p) = polynomialToLaurent p.val := by
  rw [globalLaurent_eq]
  have h : M.lower (m : ℤ) (sectionUnit M.p (m : ℤ) (ambientSections M m p)) =
      formCoefficients m p :=
    (ambientCoefficients M (m : ℤ)).apply_symm_apply (formCoefficients m p)
  rw [h, lowerLaurent_formCoefficients]


private abbrev curveEmbedding (C : PlaneCurve.Data k) (M : ProjectiveComparison (.of k) 2) :=
  PlaneCurve.modelInclusion C M

private abbrev restrictionUnit (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) (a : ℤ) :=
  (Scheme.Modules.pullbackPushforwardAdjunction (curveEmbedding C M)).unit.app
    (modelTwist M.p a)

private theorem embedding_over (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) :
    curveEmbedding C M ≫ (Model M.p).hom =
      PlaneCurve.structureMap C ≫ Spec.map (CommRingCat.ofHom (RingHom.id k)) := by
  simpa only [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id] using
    PlaneCurve.modelInclusion_over_base C M

set_option backward.isDefEq.respectTransparency false in
private def restrictSections (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) (m : ℕ) :
    GlobalSections M.p (m : ℤ) →ₗ[k] Sections C M m :=
  (sectionsPullback
      (X := Over.mk (Model M.p).hom) (Y := Over.mk (PlaneCurve.structureMap C))
      (F := modelTwist M.p (m : ℤ)) (G := PlaneCurve.twist C M (m : ℤ))
      (RingHom.id k) (curveEmbedding C M)
      (embedding_over C M) (restrictionUnit C M m) ≫
    (ModuleCat.restrictScalarsId k).hom.app (Sections C M m)).hom


open Specs.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)
open Specs.AdvancedHomologicalAlgebra.UniversalDeltaFunctors (IsCohomological)
open SchemeFoundations.DerivedSchemeSections (baseCohomologySystem longExact)

open private transportIsCohomological from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSchemeSections

private def globalZeroIso {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) :
    sectionsFunctor (Over.mk p) ≅ baseCohomologyValue p ⊤ 0 :=
  (cohomologyZero (Over.mk p)).symm ≪≫ sectionCohomologyIso p 0

set_option backward.isDefEq.respectTransparency false in
private theorem globalExactOfVanishes {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hzero : IsZero ((baseCohomologyValue p ⊤ 1).obj S.X₁)) :
    Function.Exact ((sectionsFunctor (Over.mk p)).map S.f)
        ((sectionsFunctor (Over.mk p)).map S.g) ∧
      Function.Surjective ((sectionsFunctor (Over.mk p)).map S.g) := by
  let T := baseCohomologySystem p ⊤
  have hT : IsCohomological T :=
    transportIsCohomological _ (longExact.2.2 p ⊤) _ _
  let E := globalZeroIso p
  have hw : Function.Exact ((T.value 0).map S.f) ((T.value 0).map S.g) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (hT.exact₂ hS 0).exact
  have hs : Function.Surjective ((T.value 0).map S.g) := by
    have hz : T.δ hS 0 = 0 := hzero.eq_of_tgt _ _
    exact (ModuleCat.epi_iff_surjective _).mp
      (((ShortComplex.mk _ _ (hT.exact₃ hS 0).zero).exact_iff_epi hz).mp
        (hT.exact₃ hS 0).exact)
  have natural {F G : X.Modules} (f : F ⟶ G) (x : (sectionsFunctor (Over.mk p)).obj F) :
      E.hom.app G ((sectionsFunctor (Over.mk p)).map f x) =
        (T.value 0).map f (E.hom.app F x) :=
    ConcreteCategory.congr_hom (E.hom.naturality f) x
  constructor
  · intro y
    constructor
    · intro hy
      have hy' : (T.value 0).map S.g (E.hom.app S.X₂ y) = 0 := by
        rw [← natural S.g, hy, map_zero]
      obtain ⟨x, hx⟩ := (hw _).mp hy'
      refine ⟨E.inv.app S.X₁ x, (ConcreteCategory.bijective_of_isIso
        (E.hom.app S.X₂)).injective ?_⟩
      rw [natural S.f]
      exact (congrArg ((T.value 0).map S.f : (T.value 0).obj S.X₁ → _)
        ((E.app S.X₁).inv_hom_id_apply x)).trans hx
    · rintro ⟨x, rfl⟩
      apply (ConcreteCategory.bijective_of_isIso (E.hom.app S.X₃)).injective
      rw [natural S.g, natural S.f, map_zero]
      exact (hw _).mpr ⟨_, rfl⟩
  · intro y
    obtain ⟨x, hx⟩ := hs (E.hom.app S.X₃ y)
    refine ⟨E.inv.app S.X₂ x, (ConcreteCategory.bijective_of_isIso
      (E.hom.app S.X₃)).injective ?_⟩
    rw [natural S.g]
    exact (congrArg ((T.value 0).map S.g : (T.value 0).obj S.X₂ → _)
      ((E.app S.X₂).inv_hom_id_apply x)).trans hx

private theorem twistGlobalExact (M : ProjectiveComparison (.of k) 2)
    {S : ShortComplex (Model M.p).left.Modules} (hS : S.ShortExact)
    {a : ℤ} (hleft : S.X₁ = modelTwist M.p a) :
    Function.Exact ((sectionsFunctor (Over.mk (Model M.p).hom)).map S.f)
        ((sectionsFunctor (Over.mk (Model M.p).hom)).map S.g) ∧
      Function.Surjective ((sectionsFunctor (Over.mk (Model M.p).hom)).map S.g) := by
  apply globalExactOfVanishes _ hS
  rw [hleft]
  exact M.vanishes 1 a (by decide) (by decide)


open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence
  (chartEquation fixedChart chart_preimage)
open Specs.SchemeFoundations.RelativeProjectiveSpace (grading)
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
  (chartProduct projectiveChartRingEquiv homogeneousChartRingEquiv standardOpen)

open private unitExponent chartExponent chartProduct_mem laurentMonomial
  homogeneousToLaurent_mk laurentMonomial_add from
  MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness

attribute [local instance] MvPolynomial.gradedAlgebra

/-! The signed frame on a chart turns a homogeneous form into its degree-zero fraction. -/

private theorem sectionFraction_transport {x y f : MvPolynomial (Fin 3) k}
    {a b : ℕ} (h : x = y) (hd : a = b)
    (hx : x ∈ grading k 2 a) (hy : y ∈ grading k 2 b)
    (m : ℕ) (hf : f ∈ grading k 2 (m • a)) (hf' : f ∈ grading k 2 (m • b)) :
    (Proj (grading k 2)).presheaf.map
        (eqToHom (congrArg (Proj.basicOpen (grading k 2)) h.symm)).op
        ((Proj.awayToSection (grading k 2) x)
          (HomogeneousLocalization.Away.mk (grading k 2) hx m f hf)) =
      (Proj.awayToSection (grading k 2) y)
        (HomogeneousLocalization.Away.mk (grading k 2) hy m f hf') := by
  subst y
  subst b
  simp


open SchemeFoundations.PlaneHypersurfaceTwistSequence (planeChartEquation_eq_fraction)

private theorem singletonProduct (i : Fin 3) : chartProduct k {i} = MvPolynomial.X i := by
  simp [chartProduct]

private theorem section_chartFraction {m : ℕ} (p : Equation k m) (i : Fin 3) :
    let s : Finset (Fin 3) := {i}
    let hs := Finset.singleton_nonempty i
    let σ : standardOpen k 2 s = fixedChart k i := congrArg (Proj.basicOpen (grading k 2))
      (singletonProduct i)
    ((projectiveChartRingEquiv k 2 hs
      ((Proj (grading k 2)).presheaf.map (eqToHom σ).op (chartEquation p i))).val) =
      polynomialToLaurent p.val * laurentMonomial (-((m : ℤ) • unitExponent i)) := by
  dsimp only
  let s : Finset (Fin 3) := {i}
  let z := HomogeneousLocalization.Away.mk (grading k 2)
    (chartProduct_mem (A := k) s) m p.val
    (by simpa only [s, Finset.card_singleton, smul_eq_mul, Nat.mul_one] using p.property)
  have hz := sectionFraction_transport (singletonProduct (k := k) i).symm
    (Finset.card_singleton i).symm (MvPolynomial.isHomogeneous_X k i)
    (chartProduct_mem (A := k) s) m (f := p.val) (by simpa using p.property)
    (by simpa only [s, Finset.card_singleton, smul_eq_mul, Nat.mul_one] using p.property)
  have hce : chartEquation p i = (Proj.awayToSection (grading k 2) (MvPolynomial.X i))
      (HomogeneousLocalization.Away.mk (grading k 2) (MvPolynomial.isHomogeneous_X k i)
        m p.val (by simpa using p.property)) := by
    unfold chartEquation
    rw [planeChartEquation_eq_fraction]
  rw [hce]
  erw [hz]
  have h : ((projectiveChartRingEquiv k 2 (Finset.singleton_nonempty i))
    ((Proj.awayToSection (grading k 2) (chartProduct k s)) z)).val =
      (homogeneousChartRingEquiv (A := k) s z).val := by
    change ((homogeneousChartRingEquiv (A := k) s)
      ((Proj.basicOpenIsoAway (grading k 2) _ (chartProduct_mem (A := k) s)
        (Finset.singleton_nonempty i).card_pos).inv
        ((Proj.basicOpenIsoAway (grading k 2) _ (chartProduct_mem (A := k) s)
          (Finset.singleton_nonempty i).card_pos).hom z))).val = _
    rw [Iso.hom_inv_id_apply]
  erw [h]
  change _ = _
  rw [show (homogeneousChartRingEquiv (A := k) s z).val =
    polynomialToLaurent p.val * laurentMonomial (-(m • chartExponent s)) from
    homogeneousToLaurent_mk s m p.val _]
  have he : chartExponent s = unitExponent i := by simp [s, chartExponent]
  rw [he, ← natCast_zsmul]


private def ambientChartValue (M : ProjectiveComparison (.of k) 2) {m : ℕ}
    (p : Equation k m) (i : Fin 3) : Γ((Model M.p).left, chart M.G {i}) :=
  M.C.compare.inv.appLE _ _ (by
    rw [← chart_preimage M i, ← Scheme.Hom.comp_preimage, Iso.inv_hom_id,
      Scheme.Hom.id_preimage]) (chartEquation p i)

private theorem id_appLE {X : Scheme.{u}} {f : X ⟶ X} (hf : f = 𝟙 X)
      {V W : X.Opens} (e : W ≤ f ⁻¹ᵁ V) (e' : W ⟶ V) :
      f.appLE V W e = X.presheaf.map e'.op := by
    subst f
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
    congr 1
private theorem compare_chartValue (M : ProjectiveComparison (.of k) 2) {m : ℕ}
    (p : Equation k m) (i : Fin 3) :
    M.C.compare.hom.appLE _ _ (M.C.preimage {i}).ge (ambientChartValue M p i) =
      (Proj (grading k 2)).presheaf.map
        (eqToHom (congrArg (Proj.basicOpen (grading k 2)) (singletonProduct i))).op
        (chartEquation p i) := by
  unfold ambientChartValue
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  have h : M.C.compare.hom ≫ M.C.compare.inv = 𝟙 _ := M.C.compare.hom_inv_id
  rw [id_appLE h _ (eqToHom (congrArg (Proj.basicOpen (grading k 2))
    (singletonProduct i)))]
  rfl

private theorem restrictModule_self {X : Scheme.{u}} {F : X.Modules} {U : X.Opens}
    (x : Γ(F, U)) : restrictModule (le_rfl : U ≤ U) x = x := by
  unfold restrictModule
  rw [show (homOfLE (le_rfl : U ≤ U)).op = 𝟙 (op U) from Subsingleton.elim _ _,
    F.presheaf.map_id]
  rfl

private theorem frameLaurent (M : ProjectiveComparison (.of k) 2) (a : ℤ) (i : Fin 3) :
    ((M.T.sections a (Finset.singleton_nonempty i)).toLinearMap
      (PlaneCurve.ambientFrame M a i)).val =
      laurentMonomial (a • unitExponent i) := by
  have h := M.T.frame a (s := {i}) (Finset.mem_singleton_self i)
  change (M.T.sections a _).toLinearMap
    (restrictModule (le_rfl : chart M.G {i} ≤ chart M.G {i})
      (PlaneCurve.ambientFrame M a i)) = _ at h
  rw [restrictModule_self] at h
  exact congrArg Subtype.val h

private theorem ambientSections_chart (M : ProjectiveComparison (.of k) 2) {m : ℕ}
    (p : Equation k m) (i : Fin 3) :
    restrictModule le_top (ambientSections M m p : Γ(modelTwist M.p (m : ℤ), ⊤)) =
      ambientChartValue M p i • PlaneCurve.ambientFrame M (m : ℤ) i := by
  let hs := Finset.singleton_nonempty i
  apply (M.T.sections (m : ℤ) hs).bijective.injective
  apply Subtype.ext
  change globalLaurent M (m : ℤ) hs (ambientSections M m p) = _
  rw [ambientSections_laurent, (M.T.sections (m : ℤ) hs).toLinearMap.map_smulₛₗ]
  change polynomialToLaurent p.val = (M.C.ringEquiv hs (ambientChartValue M p i)).val * _
  rw [frameLaurent, M.C.ringEquiv_apply, compare_chartValue, section_chartFraction]
  rw [mul_assoc, ← laurentMonomial_add, neg_add_cancel]
  exact (mul_one _).symm


set_option backward.isDefEq.respectTransparency false in
private theorem restrictForms_chart (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) {m : ℕ} (p : Equation k m) (i : Fin 3) :
    restrictModule le_top (restrictSections C M m (ambientSections M m p) :
        Γ(PlaneCurve.twist C M (m : ℤ), ⊤)) =
      chartValue C M p i • PlaneCurve.chartFrame C M (m : ℤ) i := by
  let U := chart M.G {i}
  let g := restrictionUnit C M (m : ℤ)
  change restrictModule le_top (g.app ⊤ (ambientSections M m p)) = _
  have h := PresheafOfModules.naturality_apply g.val
    (homOfLE le_top : U ⟶ ⊤).op (ambientSections M m p)
  change g.app U (restrictModule le_top (ambientSections M m p)) = _ at h
  refine h.symm.trans ((congrArg (fun v => g.app U v) (ambientSections_chart M p i)).trans ?_)
  exact (g.val.app (op U)).hom.map_smul _ _


open private multiplyBySection_apply from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistCohomology

private def multiplyForm (M : ProjectiveComparison (.of k) 2)
    {d : ℕ} (F : Equation k d) (a : ℤ) :
    modelTwist M.p a ⟶ modelTwist M.p ((d : ℤ) + a) :=
  multiplyBySection M.T (ambientSections M d F)

private theorem multiplyForm_chart (M : ProjectiveComparison (.of k) 2)
    {d : ℕ} (F : Equation k d) (a : ℤ) (i : Fin 3) :
    (multiplyForm M F a).app (chart M.G {i}) (PlaneCurve.ambientFrame M a i) =
      ambientChartValue M F i • PlaneCurve.ambientFrame M ((d : ℤ) + a) i := by
  let hs := Finset.singleton_nonempty i
  apply (M.T.sections ((d : ℤ) + a) hs).bijective.injective
  apply Subtype.ext
  unfold multiplyForm
  rw [multiplyBySection_apply, M.T.mul]
  change globalLaurent M (d : ℤ) hs (ambientSections M d F) * _ = _
  rw [ambientSections_laurent, frameLaurent,
    (M.T.sections ((d : ℤ) + a) hs).toLinearMap.map_smulₛₗ]
  change _ = (M.C.ringEquiv hs (ambientChartValue M F i)).val * _
  rw [frameLaurent, M.C.ringEquiv_apply, compare_chartValue, section_chartFraction,
    mul_assoc, ← laurentMonomial_add]
  congr 2
  rw [add_smul, ← add_assoc, neg_add_cancel, zero_add]

set_option backward.isDefEq.respectTransparency false in
private theorem multiplyForm_globalLaurent (M : ProjectiveComparison (.of k) 2)
    {d : ℕ} (F : Equation k d) {a : ℤ} (x : GlobalSections M.p a)
    {s : Finset (Fin 3)} (hs : s.Nonempty) :
    globalLaurent M ((d : ℤ) + a) hs
          ((sectionsFunctor (Over.mk (Model M.p).hom)).map (multiplyForm M F a) x) =
      polynomialToLaurent F.val * globalLaurent M a hs x := by
  unfold globalLaurent
  change ((M.T.sections ((d : ℤ) + a) hs).toLinearMap
    (restrictModule le_top ((multiplyForm M F a).app ⊤ x))).val = _
  have h := PresheafOfModules.naturality_apply (multiplyForm M F a).val
    (homOfLE le_top : chart M.G s ⟶ ⊤).op x
  change (multiplyForm M F a).app (chart M.G s) (restrictModule le_top x) = _ at h
  refine (congrArg (fun y => ((M.T.sections ((d : ℤ) + a) hs).toLinearMap y).val)
    h.symm).trans ?_
  rw [multiplyForm, multiplyBySection_apply, M.T.mul]
  change globalLaurent M (d : ℤ) hs (ambientSections M d F) * _ = _
  rw [ambientSections_laurent]


private theorem restrictionUnit_surjective_of_shortExact (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) (m : ℕ)
    {a : ℤ} (f : modelTwist M.p a ⟶ modelTwist M.p (m : ℤ))
    (w : f ≫ restrictionUnit C M m = 0)
    (h : (ShortComplex.mk f (restrictionUnit C M m) w).ShortExact) :
    Function.Exact ((sectionsFunctor (Over.mk (Model M.p).hom)).map f)
        (restrictSections C M m) ∧ Function.Surjective (restrictSections C M m) := by
  let E := (pushforwardSectionsIso (X := Over.mk (Model M.p).hom)
      (Y := Over.mk (PlaneCurve.structureMap C)) (RingHom.id k) (curveEmbedding C M)
        (embedding_over C M)).app (PlaneCurve.twist C M (m : ℤ)) ≪≫
    (ModuleCat.restrictScalarsId k).app (Sections C M m)
  obtain ⟨he, hs⟩ := twistGlobalExact M h rfl
  have hres (x : GlobalSections M.p (m : ℤ)) :
      restrictSections C M m x =
        E.hom ((sectionsFunctor (Over.mk (Model M.p).hom)).map (restrictionUnit C M m) x) :=
    rfl
  constructor
  · intro x
    constructor
    · intro hx
      apply (he x).mp
      apply (ConcreteCategory.bijective_of_isIso E.hom).injective
      exact (hres x).symm.trans (hx.trans (E.hom.hom.map_zero).symm)
    · intro hx
      exact (hres x).trans ((congrArg E.hom ((he x).mpr hx)).trans E.hom.hom.map_zero)
  · intro y
    obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso E.hom).surjective y
    obtain ⟨x, hx⟩ := hs z
    exact ⟨x, (hres x).trans (congrArg E.hom hx)⟩


open LinearAlgebraicGroups.Specs.OrderedCechComparison (openEvaluation)

/-! Exactness can be checked on the affine opens subordinate to the chart cover. -/

private def kernelEval {X : Scheme.{u}} {B D : X.Modules} (g : B ⟶ D) (U : X.Opens) :
    (openEvaluation U).obj (kernel g) ≅
      ModuleCat.of Γ(X, U) (LinearMap.ker ((openEvaluation U).map g).hom) :=
  PreservesKernel.iso (openEvaluation U) g ≪≫ ModuleCat.kernelIsoKer ((openEvaluation U).map g)

private theorem kernelEval_apply {X : Scheme.{u}} {B D : X.Modules} (g : B ⟶ D)
    (U : X.Opens) (x : Γ(kernel g, U)) :
    ((kernelEval g U).hom x).val = (kernel.ι g).app U x := by
  let E := openEvaluation U
  have h : (kernelEval g U).hom ≫ ModuleCat.ofHom (LinearMap.ker (E.map g).hom).subtype =
      E.map (kernel.ι g) := by
    unfold kernelEval
    rw [Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  exact ConcreteCategory.congr_hom h x

private theorem exactOnOpen {X : Scheme.{u}} {S : ShortComplex X.Modules}
    (h : S.ShortExact) (U : X.Opens) :
    Function.Injective (S.f.app U) ∧ Function.Exact (S.f.app U) (S.g.app U) := by
  let l := kernel.lift S.g S.f S.zero
  haveI : Epi l := h.exact.epi_kernelLift
  haveI : Mono S.f := h.mono_f
  haveI : Mono l := mono_of_mono_fac (kernel.lift_ι _ _ _)
  haveI : IsIso l := isIso_of_mono_of_epi _
  let e := (openEvaluation U).mapIso (asIso l) ≪≫ kernelEval S.g U
  have he (x : Γ(S.X₁, U)) : (e.hom x).val = S.f.app U x := by
    refine (kernelEval_apply S.g U _).trans ?_
    exact congrArg (fun m : S.X₁ ⟶ S.X₂ => m.app U x) (kernel.lift_ι _ _ _)
  constructor
  · intro x y hxy
    apply (ConcreteCategory.bijective_of_isIso e.hom).injective
    exact Subtype.ext ((he x).trans (hxy.trans (he y).symm))
  · intro y
    constructor
    · intro hy
      have hy' : y ∈ LinearMap.ker ((openEvaluation U).map S.g).hom := hy
      obtain ⟨x, hx⟩ := (ConcreteCategory.bijective_of_isIso e.hom).surjective ⟨y, hy'⟩
      exact ⟨x, (he x).symm.trans (congrArg Subtype.val hx)⟩
    · rintro ⟨x, rfl⟩
      rw [← he]
      exact (e.hom x).property


set_option backward.isDefEq.respectTransparency false in
private theorem shortExactOfBasis {X : Scheme.{u}} {A B D : X.Modules}
    (f : A ⟶ B) (g : B ⟶ D) {ι : Type u} (U : ι → X.Opens)
    (hU : TopologicalSpace.Opens.IsBasis (Set.range U))
    (h : ∀ i, Function.Injective (f.app (U i)) ∧
      Function.Exact (f.app (U i)) (g.app (U i)) ∧ Function.Surjective (g.app (U i))) :
    ∃ w : f ≫ g = 0, (ShortComplex.mk f g w).ShortExact := by
  let T := SheafOfModules.toSheaf.{u} X.ringCatSheaf
  have nbhd (V : X.Opens) (x : X) (hx : x ∈ V) : ∃ i, x ∈ U i ∧ U i ≤ V := by
    obtain ⟨_, ⟨i, rfl⟩, hxi, hiV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp hU) hx
    exact ⟨i, hxi, hiV⟩
  have w : f ≫ g = 0 := by
    apply Scheme.Modules.hom_ext
    intro V
    apply AddCommGrpCat.hom_ext
    apply DFunLike.ext
    intro y
    let i (x : V) := (nbhd V x.val x.property).choose
    have hi (x : V) := (nbhd V x.val x.property).choose_spec
    apply TopCat.Sheaf.eq_of_locally_eq' (T.obj D) (U := fun x : V => U (i x))
      V (fun x => homOfLE (hi x).2)
    · intro x hx
      exact (le_iSup (fun x : V => U (i x)) ⟨x, hx⟩) (hi ⟨x, hx⟩).1
    · intro x
      have hnat := PresheafOfModules.naturality_apply (f ≫ g).val
        (homOfLE (hi x).2).op y
      refine hnat.symm.trans ?_
      change g.app (U (i x)) (f.app (U (i x)) (restrictModule (hi x).2 y)) =
        D.presheaf.map (homOfLE (hi x).2).op (0 : Γ(D, V))
      rw [map_zero]
      exact ((h (i x)).2.1 _).mpr ⟨_, rfl⟩
  let l := kernel.lift g f w
  have hcomp (W : X.Opens) (y : Γ(A, W)) :
      ((kernelEval g W).hom (l.app W y)).val = f.app W y :=
    (kernelEval_apply g W _).trans
      (congrArg (fun m : A ⟶ B => m.app W y) (kernel.lift_ι _ _ _))
  have hl : IsIso l := by
    have hl' : IsIso (T.map l) := by
      apply TopCat.Sheaf.isIso_iff_isIso_basis (φ := T.map l) hU
      intro i
      change IsIso (l.app (U i))
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      let e := kernelEval g (U i)
      have he := ConcreteCategory.bijective_of_isIso e.hom
      constructor
      · intro x y hxy
        apply (h i).1
        rw [← hcomp, ← hcomp, hxy]
      · intro y
        have hy := (e.hom y).property
        change g.app (U i) (e.hom y).val = 0 at hy
        obtain ⟨x, hx⟩ := ((h i).2.1 _).mp hy
        exact ⟨x, he.injective (Subtype.ext ((hcomp _ _).trans hx))⟩
    have : IsIso ((Scheme.Modules.toPresheaf X).map l) :=
      Functor.map_isIso (TopCat.Sheaf.forget Ab X) (T.map l)
    exact isIso_of_reflects_iso l (Scheme.Modules.toPresheaf X)
  have hg : Epi g := by
    letI : T.Faithful := inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Faithful
    apply T.epi_of_epi_map
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi (T.map g)).mp
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro V t x hx
    obtain ⟨i, hxi, hiV⟩ := nbhd V x hx
    exact ⟨U i, hiV, (h i).2.2 _, hxi⟩
  let S := ShortComplex.mk f g w
  have hse : S.Exact ∧ Mono S.f := by
    apply (S.exact_and_mono_f_iff_f_is_kernel).mpr
    exact ⟨IsLimit.ofIsoLimit (kernelIsKernel g)
      (Fork.ext (asIso l).symm (by
        change (asIso l).inv ≫ f = kernel.ι g
        calc
          _ = (asIso l).inv ≫ l ≫ kernel.ι g :=
            congrArg ((asIso l).inv ≫ ·) (kernel.lift_ι g f w).symm
          _ = _ := (asIso l).inv_hom_id_assoc _))⟩
  exact ⟨w, ShortComplex.ShortExact.mk' hse.1 hse.2 hg⟩


open Specs.SchemeFoundations.ProjTwistingLine (restrictRing)
open Specs.SchemeFoundations.PlaneHypersurfaceTwistSequence (restrictionMap)
open SchemeFoundations.PlaneHypersurfaceTwistSequence (twistSequence)
open _root_.SchemeFoundations.LineBundleSpecs (unit)

open private restrictModule_smul pullback_frame_bijective from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjTwistingLine
open private isIso_sectionMap_iff from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.LineBundles
open private pullRing_iso from
  MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProjectiveTwistSheaves

private abbrev frameOn (M : ProjectiveComparison (.of k) 2) (a : ℤ) (i : Fin 3)
    {W : (Model M.p).left.Opens} (h : W ≤ chart M.G {i}) : Γ(modelTwist M.p a, W) :=
  restrictModule h (PlaneCurve.ambientFrame M a i)

private abbrev curveFrameOn (C : PlaneCurve.Data k) (M : ProjectiveComparison (.of k) 2)
    (a : ℤ) (i : Fin 3) {W : (Model M.p).left.Opens} (h : W ≤ chart M.G {i}) :
    Γ(PlaneCurve.twist C M a, curveEmbedding C M ⁻¹ᵁ W) :=
  restrictModule ((curveEmbedding C M).preimage_mono h) (PlaneCurve.chartFrame C M a i)

private theorem frameOn_bijective (M : ProjectiveComparison (.of k) 2) (a : ℤ) (i : Fin 3)
    {W : (Model M.p).left.Opens} (h : W ≤ chart M.G {i}) :
    Function.Bijective (fun r : Γ((Model M.p).left, W) => r • frameOn M a i h) :=
  (isIso_sectionMap_iff _).mp (M.T.isFrame i a) W h

private theorem curveFrameOn_bijective (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) (a : ℤ) (i : Fin 3)
    {W : (Model M.p).left.Opens} (h : W ≤ chart M.G {i}) :
    Function.Bijective (fun r : Γ(PlaneCurve.scheme C, curveEmbedding C M ⁻¹ᵁ W) =>
      r • curveFrameOn C M a i h) :=
  pullback_frame_bijective (curveEmbedding C M) (PlaneCurve.ambientFrame M a i)
    (M.T.isFrame i a) ((curveEmbedding C M).preimage_mono h)

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionUnit_frameOn (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) (a : ℤ) (i : Fin 3)
    {W : (Model M.p).left.Opens} (h : W ≤ chart M.G {i}) (r : Γ((Model M.p).left, W)) :
    (restrictionUnit C M a).app W (r • frameOn M a i h) =
      (curveEmbedding C M).app W r • curveFrameOn C M a i h := by
  let g := restrictionUnit C M a
  have hn := PresheafOfModules.naturality_apply g.val (homOfLE h).op
    (PlaneCurve.ambientFrame M a i)
  change g.app W (frameOn M a i h) = curveFrameOn C M a i h at hn
  exact ((g.val.app (op W)).hom.map_smul r _).trans
    (congrArg (fun s : Γ(PlaneCurve.twist C M a, curveEmbedding C M ⁻¹ᵁ W) =>
      (curveEmbedding C M).app W r • s) hn)

set_option backward.isDefEq.respectTransparency false in
private theorem multiplyForm_frameOn (M : ProjectiveComparison (.of k) 2)
    {d : ℕ} (F : Equation k d) (a : ℤ) (i : Fin 3)
    {W : (Model M.p).left.Opens} (h : W ≤ chart M.G {i}) (r : Γ((Model M.p).left, W)) :
    (multiplyForm M F a).app W (r • frameOn M a i h) =
      (r * restrictRing h (ambientChartValue M F i)) • frameOn M ((d : ℤ) + a) i h := by
  rw [Scheme.Modules.Hom.app_smul, ← smul_smul]
  apply congrArg (r • ·)
  exact (PresheafOfModules.naturality_apply (multiplyForm M F a).val (homOfLE h).op
    (PlaneCurve.ambientFrame M a i)).trans
      ((congrArg (restrictModule h) (multiplyForm_chart M F a i)).trans
        (restrictModule_smul h _ _))

private theorem ambientChartValue_back (M : ProjectiveComparison (.of k) 2)
    {m : ℕ} (p : Equation k m) (i : Fin 3) :
    M.C.compare.hom.appLE _ _ (chart_preimage M i).ge (ambientChartValue M p i) =
      chartEquation p i := by
  unfold ambientChartValue
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE,
    id_appLE M.C.compare.hom_inv_id _ (𝟙 (fixedChart k i)), op_id]
  exact ConcreteCategory.congr_hom
    ((Proj (grading k 2)).presheaf.map_id (op (fixedChart k i))) (chartEquation p i)

set_option backward.isDefEq.respectTransparency false in
private theorem equationFrameOn (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2)
    (f : modelTwist M.p (-(C.degree : ℤ)) ⟶ unit (Model M.p).left)
    (hf : ∀ i, M.C.compare.hom.appLE _ _ (chart_preimage M i).ge
        (f.app (chart M.G {i}) (PlaneCurve.ambientFrame M (-(C.degree : ℤ)) i)) =
      chartEquation C.equation i)
    (i : Fin 3) {W : (Model M.p).left.Opens} (h : W ≤ chart M.G {i})
    (r : Γ((Model M.p).left, W)) :
    f.app W (r • frameOn M (-(C.degree : ℤ)) i h) =
      r * restrictRing h (ambientChartValue M C.equation i) := by
  haveI := pullRing_iso M.C.compare.hom (chart M.G {i}) (fixedChart k i) (chart_preimage M i)
  have he : f.app (chart M.G {i}) (PlaneCurve.ambientFrame M (-(C.degree : ℤ)) i) =
      ambientChartValue M C.equation i :=
    (ConcreteCategory.bijective_of_isIso
      (M.C.compare.hom.appLE _ _ (chart_preimage M i).ge)).injective
      ((hf i).trans (ambientChartValue_back M C.equation i).symm)
  rw [Scheme.Modules.Hom.app_smul]
  exact congrArg (r • ·) ((PresheafOfModules.naturality_apply f.val (homOfLE h).op
    (PlaneCurve.ambientFrame M (-(C.degree : ℤ)) i)).trans (congrArg (restrictRing h) he))


set_option backward.isDefEq.respectTransparency false in
private theorem twistedShortExact (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) (a : ℤ) :
    ∃ w : multiplyForm M C.equation a ≫ restrictionUnit C M ((C.degree : ℤ) + a) = 0,
      (ShortComplex.mk (multiplyForm M C.equation a)
        (restrictionUnit C M ((C.degree : ℤ) + a)) w).ShortExact := by
  obtain ⟨f₀, w₀, he₀, hf₀⟩ := twistSequence C.equation C.nonzero
    (PlaneCurve.ideal C) rfl M
  let P := (Model M.p).left
  let b := (C.degree : ℤ) + a
  let I := { W : P.Opens // IsAffineOpen W ∧ ∃ i : Fin 3, W ≤ chart M.G {i} }
  have hI : TopologicalSpace.Opens.IsBasis (Set.range (Subtype.val : I → P.Opens)) := by
    rw [TopologicalSpace.Opens.isBasis_iff_nbhd]
    intro V x hx
    have hx' : x ∈ ⨆ i : Fin 3, chart M.G {i} := by rw [M.C.cover]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx'
    obtain ⟨W, hW, hxW, hWV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp P.isBasis_affineOpens)
      (show x ∈ V ⊓ chart M.G {i} from ⟨hx, hi⟩)
    exact ⟨W, ⟨⟨W, hW, i, hWV.trans inf_le_right⟩, rfl⟩, hxW, hWV.trans inf_le_left⟩
  apply shortExactOfBasis _ _ (Subtype.val : I → P.Opens) hI
  rintro ⟨W, hW, i, hi⟩
  have hA := frameOn_bijective M a i hi
  have hB := frameOn_bijective M b i hi
  have hT := curveFrameOn_bijective C M b i hi
  have hZ := frameOn_bijective M (-(C.degree : ℤ)) i hi
  obtain ⟨hfInj, hfEx⟩ := exactOnOpen he₀ W
  let l : Γ(P, W) → Γ(P, W) := fun r => r * restrictRing hi (ambientChartValue M C.equation i)
  have hl (r : Γ(P, W)) :
      f₀.app W (r • frameOn M (-(C.degree : ℤ)) i hi) = l r :=
    equationFrameOn C M f₀ hf₀ i hi r
  have hk (r : Γ(P, W)) : (curveEmbedding C M).app W r = 0 ↔ ∃ t, l t = r := by
    change (restrictionMap (PlaneCurve.ideal C) M).app W r = 0 ↔ _
    rw [hfEx r]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨t, rfl⟩ := hZ.surjective x
      exact ⟨t, (hl t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, hl t⟩
  have hlInj : Function.Injective l := by
    intro r t h
    apply hZ.injective
    apply hfInj
    rw [hl, hl, h]
  constructor
  · intro x y h
    obtain ⟨r, rfl⟩ := hA.surjective x
    obtain ⟨t, rfl⟩ := hA.surjective y
    rw [multiplyForm_frameOn M C.equation a i hi,
      multiplyForm_frameOn M C.equation a i hi] at h
    exact congrArg (fun r : Γ(P, W) => r • frameOn M a i hi) (hlInj (hB.injective h))
  constructor
  · intro x
    obtain ⟨r, rfl⟩ := hB.surjective x
    change (restrictionUnit C M b).app W (r • frameOn M b i hi) = 0 ↔
      ∃ y : Γ(modelTwist M.p a, W), (multiplyForm M C.equation a).app W y =
        r • frameOn M b i hi
    rw [restrictionUnit_frameOn C M b i hi]
    constructor
    · intro hx
      have hr := hT.injective (hx.trans (zero_smul Γ(PlaneCurve.scheme C, curveEmbedding C M ⁻¹ᵁ W)
        (curveFrameOn C M b i hi)).symm)
      obtain ⟨t, ht⟩ := (hk r).mp hr
      refine ⟨t • frameOn M a i hi, ?_⟩
      exact (multiplyForm_frameOn M C.equation a i hi t).trans
        (congrArg (· • frameOn M b i hi) ht)
    · rintro ⟨y, hy⟩
      obtain ⟨t, rfl⟩ := hA.surjective y
      rw [multiplyForm_frameOn M C.equation a i hi] at hy
      have hr : l t = r := hB.injective hy
      rw [(hk r).mpr ⟨t, hr⟩, zero_smul]
  · intro y
    obtain ⟨r, rfl⟩ := hT.surjective y
    haveI : IsClosedImmersion (PlaneCurve.inclusion C) := PlaneCurve.inclusion_closed C
    haveI : IsClosedImmersion (curveEmbedding C M) :=
      inferInstanceAs (IsClosedImmersion (PlaneCurve.inclusion C ≫ M.C.compare.hom))
    obtain ⟨t, ht⟩ := (curveEmbedding C M).app_surjective W hW r
    exact ⟨t • frameOn M b i hi, (restrictionUnit_frameOn C M b i hi t).trans
      (congrArg (· • curveFrameOn C M b i hi) ht)⟩


private def multiplyFormTo (M : ProjectiveComparison (.of k) 2) {d : ℕ}
    (F : Equation k d) {a b : ℤ} (h : (d : ℤ) + a = b) :
    modelTwist M.p a ⟶ modelTwist M.p b :=
  multiplyForm M F a ≫ eqToHom (congrArg (modelTwist M.p) h)

private theorem twistedShortExactTo (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) {a b : ℤ} (h : (C.degree : ℤ) + a = b) :
    ∃ w : multiplyFormTo M C.equation h ≫ restrictionUnit C M b = 0,
      (ShortComplex.mk (multiplyFormTo M C.equation h) (restrictionUnit C M b) w).ShortExact := by
  subst b
  simpa [multiplyFormTo] using twistedShortExact C M a

private theorem multiplyFormTo_laurent (M : ProjectiveComparison (.of k) 2)
    {d : ℕ} (F : Equation k d) {a b : ℤ} (h : (d : ℤ) + a = b)
    (x : GlobalSections M.p a) {s : Finset (Fin 3)} (hs : s.Nonempty) :
    globalLaurent M b hs
          ((sectionsFunctor (Over.mk (Model M.p).hom)).map (multiplyFormTo M F h) x) =
      polynomialToLaurent F.val * globalLaurent M a hs x := by
  subst b
  simpa [multiplyFormTo] using multiplyForm_globalLaurent M F x hs

private theorem globalLaurent_injective (M : ProjectiveComparison (.of k) 2)
    (a : ℤ) {s : Finset (Fin 3)} (hs : s.Nonempty) :
    Function.Injective (globalLaurent M a hs) := by
  intro x y h
  apply (ambientCoefficients M a).injective
  ext e
  rw [globalLaurent_eq, globalLaurent_eq] at h
  have hh := congrArg (fun f : LaurentPolynomial k (Fin 3) => f.coeff e.val.val) h
  change (lowerLaurent (A := .of k) (n := 2) (M.lower a (sectionUnit M.p a x))).coeff
      e.val.val = (lowerLaurent (A := .of k) (n := 2)
        (M.lower a (sectionUnit M.p a y))).coeff e.val.val at hh
  rw [lowerLaurent_coeff _ e.val, lowerLaurent_coeff _ e.val,
    dite_eq_left e.property, dite_eq_left e.property] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
private theorem multiplyFormTo_form (M : ProjectiveComparison (.of k) 2)
    {d n m : ℕ} (F : Equation k d) (p : Equation k m) (q : Equation k n)
    (h : (d : ℤ) + (n : ℤ) = (m : ℤ)) :
    (sectionsFunctor (Over.mk (Model M.p).hom)).map (multiplyFormTo M F h)
        (ambientSections M n q) = ambientSections M m p ↔ p.val = F.val * q.val := by
  let hs : ({0} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty 0
  rw [← (globalLaurent_injective M (m : ℤ) hs).eq_iff, multiplyFormTo_laurent,
    ambientSections_laurent, ambientSections_laurent, ← map_mul,
    polynomialToLaurent_injective.eq_iff, eq_comm]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionExact (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) (m : ℕ) {a : ℤ} (ha : (C.degree : ℤ) + a = m) :
    Function.Exact
      ((sectionsFunctor (Over.mk (Model M.p).hom)).map (multiplyFormTo M C.equation ha))
      (restrictSections C M m) ∧ Function.Surjective (restrictSections C M m) := by
  obtain ⟨w, h⟩ := twistedShortExactTo C M ha
  exact restrictionUnit_surjective_of_shortExact C M m _ w h

private def restrictForms (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) (m : ℕ) :=
  (restrictSections C M m).comp (ambientSections M m).toLinearMap

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionKernelNonnegative (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) {m n : ℕ}
    (hdeg : (C.degree : ℤ) + (n : ℤ) = (m : ℤ)) (p : Equation k m) :
    restrictForms C M m p = 0 ↔ ∃ q : Equation k n, p.val = C.equation.val * q.val := by
  have he := (restrictionExact C M m hdeg).1
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := (he (ambientSections M m p)).mp hp
    obtain ⟨q, hq⟩ := (ambientSections M n).surjective x
    have hmul := congrArg (fun t : GlobalSections M.p (n : ℤ) =>
      (sectionsFunctor (Over.mk (Model M.p).hom)).map
        (multiplyFormTo M C.equation hdeg) t) hq
    exact ⟨q, (multiplyFormTo_form M C.equation p q hdeg).mp (hmul.trans hx)⟩
  · rintro ⟨q, hq⟩
    exact (he (ambientSections M m p)).mpr ⟨ambientSections M n q,
      (multiplyFormTo_form M C.equation p q hdeg).mpr hq⟩

set_option backward.isDefEq.respectTransparency false in
private theorem restrictionKernelNegative (C : PlaneCurve.Data k)
    (M : ProjectiveComparison (.of k) 2) {m : ℕ} (hd : m < C.degree) (p : Equation k m) :
    restrictForms C M m p = 0 ↔ p = 0 := by
  let a : ℤ := (m : ℤ) - (C.degree : ℤ)
  have ha : (C.degree : ℤ) + a = m := by dsimp [a]; omega
  have he := (restrictionExact C M m ha).1
  have hsub : Subsingleton (GlobalSections M.p a) :=
    ambient_negative_subsingleton M (by dsimp [a]; omega)
  constructor
  · intro hp
    obtain ⟨x, hx⟩ := (he (ambientSections M m p)).mp hp
    have hx₀ : x = 0 := hsub.elim _ _
    have hzero := ((sectionsFunctor (Over.mk (Model M.p).hom)).map
      (multiplyFormTo M C.equation ha)).hom.map_zero
    have hz := (congrArg (fun x : GlobalSections M.p a =>
      (sectionsFunctor (Over.mk (Model M.p).hom)).map
        (multiplyFormTo M C.equation ha) x) hx₀).trans hzero
    exact (ambientSections M m).injective (hx.symm.trans
      (hz.trans (ambientSections M m).map_zero.symm))
  · rintro rfl
    exact (restrictForms C M m).map_zero

set_option backward.isDefEq.respectTransparency false in
/-- Degree-m forms restrict onto the global sections of the curve's twist.
Their kernel is the degree-m part of the principal homogeneous ideal. -/
theorem restriction : RestrictionStatement.{u} := by
  intro k _ C _ _ M m
  refine ⟨restrictForms C M m, restrictForms_chart C M, ?_, ?_⟩
  · have ha : (C.degree : ℤ) + ((m : ℤ) - (C.degree : ℤ)) = m := by omega
    exact (restrictionExact C M m ha).2.comp (ambientSections M m).surjective
  · intro p
    by_cases hd : C.degree ≤ m
    · have hdeg : (C.degree : ℤ) + ((m - C.degree : ℕ) : ℤ) = (m : ℤ) := by omega
      constructor
      · exact fun hp => Or.inr ⟨hd, (restrictionKernelNonnegative C M hdeg p).mp hp⟩
      · rintro (rfl | ⟨_, hq⟩)
        · exact (restrictForms C M m).map_zero
        · exact (restrictionKernelNonnegative C M hdeg p).mpr hq
    · rw [restrictionKernelNegative C M (Nat.lt_of_not_ge hd) p]
      exact ⟨Or.inl, fun h => h.elim id (fun h => (hd h.1).elim)⟩

end JointGeometry.PlaneCurveSections
