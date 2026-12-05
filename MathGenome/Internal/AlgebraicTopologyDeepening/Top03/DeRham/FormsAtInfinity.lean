import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.FormsAtInfinity
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.Cutoff
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.DeRham.Forms
set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open SmoothManifolds SmoothManifolds.ModelData SmoothManifolds.MayerVietorisData
open SmoothManifolds.DeRhamData SmoothManifolds.ExteriorData SmoothManifolds.PartitionData

universe u

namespace Top03.DeRham

open Specs.Top03.DeRham

def formsOutsideCompact_conditional : FormsOutsideCompactType.{u} := formsOutsideCompactValue

def formsOutsideCompactMap_conditional : FormsOutsideCompactMapType.{u} :=
  formsOutsideCompactMapValue

def formsAtInfinity_conditional : FormsType.{u} := formsAtInfinityValue

def formsAtInfinityOf_conditional : FormsAtInfinityOfType.{u} := formsAtInfinityOfValue

def restrictAtInfinity_conditional : RestrictAtInfinityType.{u} := restrictAtInfinityValue

theorem formsOutsideCompact_system_conditional
    (hid : RestrictBetweenId.{u}) (hcomp : RestrictBetweenComp.{u}) :
    FormsOutsideCompactSystem.{u} := by
  intro n M inst S
  exact ⟨fun K => hid S _, fun K L H h k => hcomp S _ _ _ _ _⟩

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

private theorem stage_compat (S : Manifold n M) (q : ℤ) (K L : Compacts M) (h : K ≤ L)
    (x : (formsOutsideCompactValue S K).X q) :
    (formsAtInfinityOfValue S L).f q ((formsOutsideCompactMapValue S K L h).f q x) =
      (formsAtInfinityOfValue S K).f q x := by
  classical
  exact Module.DirectLimit.of_f (f := compactTransition S q)

theorem restrictAtInfinity_stage_conditional (hnested : RestrictFormsNested.{u}) :
    RestrictAtInfinityStage.{u} := by
  intro n M inst S K
  have h := hnested S (compactComplementValue S ⊥) (compactComplementValue S K)
    (Set.compl_subset_compl.mpr bot_le)
  change restrictFormsValue S (compactComplementValue S ⊥) ≫
    formsOutsideCompactMapValue S ⊥ K bot_le = restrictFormsValue S (compactComplementValue S K) at h
  ext q x
  have he := congrArg (fun f => f.f q x) h
  change (formsAtInfinityOfValue S K).f q ((restrictFormsValue S (compactComplementValue S K)).f q x) =
    (formsAtInfinityOfValue S ⊥).f q ((restrictFormsValue S (compactComplementValue S ⊥)).f q x)
  exact (congrArg (fun y => (formsAtInfinityOfValue S K).f q y) he.symm).trans
    (stage_compat S q ⊥ K bot_le _)

theorem formsAtInfinity_representative_conditional : FormsAtInfinityRepresentative.{u} := by
  classical
  intro n M inst S q z
  exact Module.DirectLimit.exists_of (f := compactTransition S q) z

theorem formsAtInfinity_eq_conditional
    (hid : RestrictBetweenId.{u}) (hcomp : RestrictBetweenComp.{u}) :
    FormsAtInfinityEq.{u} := by
  classical
  intro n M inst S q K L x y
  obtain ⟨hid, hcomp⟩ := formsOutsideCompact_system_conditional hid hcomp S
  let : DirectedSystem (fun K : Compacts M => (formsOutsideCompactValue S K).X q)
      (compactTransition S q · · ·) :=
    ⟨fun K z => by
        have h := congrArg (fun f => f.f q z) (hid K)
        exact h,
      fun H L K h k z => by
        have he := congrArg (fun f => f.f q z) (hcomp K L H h k)
        exact he⟩
  constructor
  · intro he
    obtain ⟨J, hK, hL⟩ := exists_ge_ge K L
    have h : (formsAtInfinityOfValue S J).f q
        ((formsOutsideCompactMapValue S K J hK).f q x) =
        (formsAtInfinityOfValue S J).f q
        ((formsOutsideCompactMapValue S L J hL).f q y) := by
      rw [stage_compat, stage_compat, he]
    obtain ⟨H, hJ, h⟩ := Module.DirectLimit.exists_eq_of_of_eq (f := compactTransition S q) h
    refine ⟨H, hK.trans hJ, hL.trans hJ, ?_⟩
    have hk := congrArg (fun f => f.f q x) (hcomp K J H hK hJ)
    have hl := congrArg (fun f => f.f q y) (hcomp L J H hL hJ)
    exact hk.symm.trans (h.trans hl)
  · rintro ⟨H, hK, hL, h⟩
    rw [← stage_compat S q K H hK, ← stage_compat S q L H hL, h]

private theorem degree_map_apply (hdegree : ExtendCochainMapDegree.{u})
    {A B : Cochain.{u}} (f : ChainMap A B) (q : ℕ)
    (x : (extendCochain.obj (moduleCochain A)).X (q : ℤ)) :
    (extendDegree B q).hom ((extendCochain.map (moduleCochainMap f)).f (q : ℤ) x) =
      f.map q ((extendDegree A q).hom x) :=
  congrArg (fun g => g x) (hdegree f q)

private abbrev ambientMap (S : Manifold n M) (U : Opens M) :=
  OpenForms.globalRestriction (calculus S) U (restrictedCalculus S U)

private theorem restriction_val (hdegree : ExtendCochainMapDegree.{u})
    (hcompare : RestrictFormsComparison.{u}) (hfield : OpenFormsComparisonField.{u})
    (S : Manifold n M) (U : Opens M) (q : ℕ) (x : (formsValue S).X (q : ℤ)) (p : U) :
    ((formsDegree (openManifold S U) q).hom ((restrictFormsValue S U).f (q : ℤ) x)).val p =
      FormPullbackData.fiberPullback
        (V := TangentData.TangentSpace (openManifold S U) p)
        (W := TangentData.TangentSpace S p.val) q
        (P202.DeRhamComparison.openInclusionTangentEquiv S U p).toLinearMap
        (((formsDegree S q).hom x).val p.val) := by
  have h := congrArg (fun f => f.f (q : ℤ) x) (hcompare S U)
  have ha := degree_map_apply hdegree (ambientMap S U) q x
  have hc := degree_map_apply hdegree (openFormsComparisonChain S U) q
    ((ambientRestrictionValue S U).f (q : ℤ) x)
  change (formsDegree (openManifold S U) q).hom
      ((openFormsComparisonValue S U).f (q : ℤ) ((ambientRestrictionValue S U).f (q : ℤ) x)) =
    _ at hc
  have he := hc.symm.trans (congrArg (fun y => (formsDegree (openManifold S U) q).hom y) h)
  refine (congrArg (fun w : (calculus (openManifold S U)).forms q => w.val p) he.symm).trans ?_
  refine (hfield S U q _ p).trans ?_
  change (restrictedFormsDegree S U q).hom ((ambientRestrictionValue S U).f (q : ℤ) x) =
    _ at ha
  have hv := congrArg (fun a => (restrictedCalculus S U).field q a p) ha
  have hglobal := congrFun (OpenForms.globalRestriction_field (calculus S) U
    (restrictedCalculus S U) q ((formsDegree S q).hom x)) p
  exact congrArg (fun v => FormPullbackData.fiberPullback
    (V := TangentData.TangentSpace (openManifold S U) p)
    (W := TangentData.TangentSpace S p.val) q
    (P202.DeRhamComparison.openInclusionTangentEquiv S U p).toLinearMap v) (hv.trans hglobal)

private theorem fiber_pullback_comp {V W Z : Type u} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z] (q : ℕ)
    (f : V →ₗ[ℝ] W) (g : W →ₗ[ℝ] Z) (w : Fiber Z q) :
    FormPullbackData.fiberPullback q f (FormPullbackData.fiberPullback q g w) =
      FormPullbackData.fiberPullback q (g.comp f) w := by
  simp only [FormPullbackData.fiberPullback, ← LinearMap.dualMap_comp_dualMap,
    exteriorPower.map_comp, LinearMap.comp_apply]

set_option maxHeartbeats 600000 in
private theorem restrict_comparison_val (hdegree : ExtendCochainMapDegree.{u})
    (hpull : PullbackChainField.{u}) (hfield : OpenFormsComparisonField.{u})
    (S : Manifold n M) (U V : Opens M) (h : V ≤ U) (q : ℕ)
    (b : (restrictedFormsValue S U).X (q : ℤ)) (p : V) :
    ((formsDegree (openManifold S V) q).hom
      ((restrictBetweenValue S U V h).f (q : ℤ) ((openFormsComparisonValue S U).f (q : ℤ) b))).val p =
      FormPullbackData.fiberPullback
        (V := TangentData.TangentSpace (openManifold S V) p)
        (W := TangentData.TangentSpace S p.val) q
        (P202.DeRhamComparison.openInclusionTangentEquiv S V p).toLinearMap
        ((restrictedCalculus S U).field q ((restrictedFormsDegree S U q).hom b)
          (P202.DeRhamComparison.openInclusionMap U V h p)) := by
  let f := P202.DeRhamComparison.openInclusionMap U V h
  let hf := P202.DeRhamComparison.openInclusionMap_smooth S U V h
  have hr := degree_map_apply hdegree (pullbackChainValue (openManifold S V) (openManifold S U)
    f hf) q ((openFormsComparisonValue S U).f (q : ℤ) b)
  have hc := degree_map_apply hdegree (openFormsComparisonChain S U) q b
  change (formsDegree (openManifold S V) q).hom
      ((restrictBetweenValue S U V h).f (q : ℤ) ((openFormsComparisonValue S U).f (q : ℤ) b)) =
    (pullbackChainValue (openManifold S V) (openManifold S U) f hf).map q
      ((formsDegree (openManifold S U) q).hom ((openFormsComparisonValue S U).f (q : ℤ) b)) at hr
  change (formsDegree (openManifold S U) q).hom ((openFormsComparisonValue S U).f (q : ℤ) b) =
    (openFormsComparisonChain S U).map q ((restrictedFormsDegree S U q).hom b) at hc
  refine (congrArg (fun w : (calculus (openManifold S V)).forms q => w.val p) hr).trans ?_
  have hcall := hpull (openManifold S V) (openManifold S U) f hf q
    ((formsDegree (openManifold S U) q).hom ((openFormsComparisonValue S U).f (q : ℤ) b))
  refine (congrFun hcall p).trans ?_
  change FormPullbackData.fiberPullback
      (V := TangentData.TangentSpace (openManifold S V) p)
      (W := TangentData.TangentSpace (openManifold S U) (f p)) q
      (P202.DeRhamComparison.nestedOpenDifferential S U V h p)
      (((formsDegree (openManifold S U) q).hom ((openFormsComparisonValue S U).f (q : ℤ) b)).val
        (f p)) = _
  have hv := (congrArg (fun w : (calculus (openManifold S U)).forms q => w.val (f p)) hc).trans
    (hfield S U q _ (f p))
  refine (congrArg (FormPullbackData.fiberPullback
      (V := TangentData.TangentSpace (openManifold S V) p)
      (W := TangentData.TangentSpace (openManifold S U) (f p)) q
      (P202.DeRhamComparison.nestedOpenDifferential S U V h p)) hv).trans ?_
  have hcomp := P202.DeRhamComparison.nestedOpenDifferential_comp S U V h p
  refine (fiber_pullback_comp q _ _ _).trans ?_
  exact congrArg (fun g => FormPullbackData.fiberPullback
    (V := TangentData.TangentSpace (openManifold S V) p)
    (W := TangentData.TangentSpace S p.val) q g
    ((restrictedCalculus S U).field q ((restrictedFormsDegree S U q).hom b) (f p))) hcomp

private theorem smooth_weighted_extension (S : Manifold n M) (U : Opens M) (q : ℕ)
    (ρ : M → ℝ) (hρ : PartitionData.ScalarSmooth S.smoothStructure.val ρ)
    (ω : RestrictedField S U q) (hω : IsRestrictedForm (formBundle S q) U ω)
    (hs : ModelData.sectionSupport ρ ⊆ (U : Set M)) :
    IsForm (formBundle S q) (zeroExtend (fun p : U => ρ p.val • ω p)) := by
  let D := formBundle S q
  let := (CovectorData.cotangentSpace (cotangent S)).topology
  let := D.space.topology
  let F : M → Bundle.TotalSpace (ModelData.Euclidean (n.choose q))
      (fun p => Fiber (TangentData.TangentSpace S p) q) :=
    fun p => ⟨p, zeroExtend (fun w : U => ρ w.val • ω w) p⟩
  have h := OpenForms.weighted_extension D U ⊤ ρ hρ ω hω
    (fun _ hp => hs hp.1)
  change IsRestrictedForm D ⊤ (fun p => zeroExtend (fun w : U => ρ w.val • ω w) p.val) at h
  have hOn := (manifoldContDiff_restrict_open (⊤ : ℕ∞) S.smoothStructure.val
    D.space.bundle.totalManifold.smoothStructure.val F Set.univ isOpen_univ).mpr h
  exact fun p => hOn p (Set.mem_univ p)

private theorem exists_extension_at_stage (S : Manifold n M) (K : Compacts M) (q : ℕ)
    (b : (restrictedFormsValue S (compactComplementValue S K)).X (q : ℤ)) :
    ∃ (L : Compacts M) (h : K ≤ L) (ω : (calculus S).forms q),
      ∀ p : compactComplementValue S L,
        ω.val p.val = (restrictedCalculus S (compactComplementValue S K)).field q
          ((restrictedFormsDegree S (compactComplementValue S K) q).hom b)
          (P202.DeRhamComparison.openInclusionMap _ _ (Set.compl_subset_compl.mpr h) p) := by
  classical
  let U := compactComplementValue S K
  let β := (restrictedCalculus S U).field q ((restrictedFormsDegree S U q).hom b)
  obtain ⟨χ, hχ, _, hcompact, V, hV, hKV, hOne⟩ := exists_smooth_cutoff S (K : Set M) K.isCompact'
  let ρ : M → ℝ := fun x => 1 - χ x
  have hρ : PartitionData.ScalarSmooth S.smoothStructure.val ρ := by
    simpa only [ρ, sub_eq_add_neg, neg_one_mul] using
      scalarContDiff_add (scalarContDiff_const ⊤ S.smoothStructure.val 1)
        (scalarContDiff_mul (scalarContDiff_const ⊤ S.smoothStructure.val (-1)) hχ)
  have hs : ModelData.sectionSupport ρ ⊆ (U : Set M) := by
    have hc : ModelData.sectionSupport ρ ⊆ Vᶜ :=
      closure_minimal (fun x hx hxV => hx (sub_eq_zero.mpr (hOne hxV).symm)) hV.isClosed_compl
    exact fun x hx hxK => hc hx (hKV hxK)
  have hβ := OpenForms.field_smooth (restrictedCalculus S U) q
    ((restrictedFormsDegree S U q).hom b)
  let ω := zeroExtend (fun p : U => ρ p.val • β p)
  have hω : IsForm (formBundle S q) ω := smooth_weighted_extension S U q ρ hρ β hβ hs
  let C : Compacts M := ⟨ModelData.sectionSupport χ, hcompact⟩
  refine ⟨K ⊔ C, le_sup_left, ⟨ω, ((calculus S).mem_forms q ω).mpr hω⟩, ?_⟩
  intro p
  have hp : p.val ∈ U := Set.compl_subset_compl.mpr (le_sup_left : K ≤ K ⊔ C) p.property
  have hχ0 : χ p.val = 0 := by
    by_contra hn
    have hC : p.val ∈ (C : Set M) := subset_closure hn
    exact p.property ((le_sup_right : C ≤ K ⊔ C) hC)
  change zeroExtend (fun p : U => ρ p.val • β p) p.val = β ⟨p.val, hp⟩
  simp only [zeroExtend, dite_eq_left hp, ρ, hχ0, sub_zero, one_smul]

private theorem restrictAtInfinity_surj_nat (hdegree : ExtendCochainMapDegree.{u})
    (hcompare : RestrictFormsComparison.{u}) (hfield : OpenFormsComparisonField.{u})
    (hpull : PullbackChainField.{u}) (hiso : OpenFormsComparisonIsIso.{u})
    (hnested : RestrictFormsNested.{u}) (S : Manifold n M) (q : ℕ)
    (K : Compacts M) (x : (formsOutsideCompactValue S K).X (q : ℤ)) :
    ∃ y : (formsValue S).X (q : ℤ),
      (restrictAtInfinityValue S).f (q : ℤ) y = (formsAtInfinityOfValue S K).f (q : ℤ) x := by
  let U := compactComplementValue S K
  have := hiso S U
  let e := HomologicalComplex.Hom.isoApp (asIso (openFormsComparisonValue S U)) (q : ℤ)
  let b := e.inv x
  have hb : (openFormsComparisonValue S U).f (q : ℤ) b = x := ModuleCat.hom_inv_apply e x
  obtain ⟨L, hKL, ω, hω⟩ := exists_extension_at_stage S K q b
  let V := compactComplementValue S L
  let y := (formsDegree S q).inv ω
  have hy : (formsDegree S q).hom y = ω := ModuleCat.hom_inv_apply (formsDegree S q) ω
  have ha : (restrictFormsValue S V).f (q : ℤ) y =
      (formsOutsideCompactMapValue S K L hKL).f (q : ℤ) x := by
    apply (ModuleCat.mono_iff_injective (formsDegree (openManifold S V) q).hom).1 inferInstance
    apply Subtype.ext
    funext p
    have he₁ := restriction_val hdegree hcompare hfield S V q y p
    have he₂ := restrict_comparison_val hdegree hpull hfield S U V
      (Set.compl_subset_compl.mpr hKL) q b p
    have hβ := congrArg (fun x => ((formsDegree (openManifold S V) q).hom
      ((formsOutsideCompactMapValue S K L hKL).f (q : ℤ) x)).val p) hb
    refine he₁.trans (?_ : _ = _)
    refine Eq.trans ?_ (he₂.symm.trans hβ)
    exact congrArg (FormPullbackData.fiberPullback
      (V := TangentData.TangentSpace (openManifold S V) p)
      (W := TangentData.TangentSpace S p.val) q
      (P202.DeRhamComparison.openInclusionTangentEquiv S V p).toLinearMap)
      ((congrArg (fun w : (calculus S).forms q => w.val p.val) hy).trans (hω p))
  refine ⟨y, ?_⟩
  have hl := congrArg (fun f => f.f (q : ℤ) y) (restrictAtInfinity_stage_conditional hnested S L)
  exact hl.symm.trans ((congrArg (fun z => (formsAtInfinityOfValue S L).f (q : ℤ) z) ha).trans
    (stage_compat S (q : ℤ) K L hKL x))

theorem restrictAtInfinity_surjective_conditional
    (hdegree : ExtendCochainMapDegree.{u}) (hcompare : RestrictFormsComparison.{u})
    (hfield : OpenFormsComparisonField.{u}) (hpull : PullbackChainField.{u})
    (hiso : OpenFormsComparisonIsIso.{u}) (hnested : RestrictFormsNested.{u})
    (hneg : FormsNegative.{u}) :
    RestrictAtInfinitySurjective.{u} := by
  intro n M inst S j z
  obtain ⟨K, x, rfl⟩ := formsAtInfinity_representative_conditional S j z
  cases j with
  | ofNat q =>
    exact restrictAtInfinity_surj_nat hdegree hcompare hfield hpull hiso hnested S q K x
  | negSucc q =>
    let j := Int.negSucc q
    have hj : j < 0 := Int.negSucc_lt_zero q
    have : Subsingleton ((formsOutsideCompactValue S K).X j) :=
      ModuleCat.subsingleton_of_isZero (hneg (openManifold S (compactComplementValue S K)) j hj).1
    have hx : x = 0 := Subsingleton.elim _ _
    exact ⟨0, (map_zero _).trans ((congrArg (fun w => (formsAtInfinityOfValue S K).f j w) hx).trans
      (map_zero _)).symm⟩

private theorem restriction_eq_zero (hdegree : ExtendCochainMapDegree.{u})
    (hcompare : RestrictFormsComparison.{u}) (hiso : OpenFormsComparisonIsIso.{u})
    (S : Manifold n M) (U : Opens M) (q : ℕ) (x : (formsValue S).X (q : ℤ)) :
    (restrictFormsValue S U).f (q : ℤ) x = 0 ↔
      ∀ p : U, ((formsDegree S q).hom x).val p.val = 0 := by
  have := hiso S U
  let a := (ambientRestrictionValue S U).f (q : ℤ) x
  let e := HomologicalComplex.Hom.isoApp (asIso (openFormsComparisonValue S U)) (q : ℤ)
  let D := restrictedCalculus S U
  let k := restrictedFormsDegree S U q
  have hr : e.hom a = (restrictFormsValue S U).f (q : ℤ) x :=
    congrArg (fun f => f.f (q : ℤ) x) (hcompare S U)
  have ha : k.hom a = (ambientMap S U).map q ((formsDegree S q).hom x) :=
    degree_map_apply hdegree (ambientMap S U) q x
  have hval : D.field q (k.hom a) = fun p : U => ((formsDegree S q).hom x).val p.val :=
    (congrArg (D.field q) ha).trans (OpenForms.globalRestriction_field (calculus S) U D q _)
  have hzero : D.field q (k.hom 0) = 0 :=
    (congrArg (fun a => D.field q a) (map_zero k.hom.hom)).trans (map_zero _)
  constructor
  · intro h p
    have h0 : e.hom a = e.hom 0 := (hr.trans h).trans (map_zero _).symm
    have ha0 : a = 0 := (ModuleCat.mono_iff_injective e.hom).mp inferInstance h0
    have hh : D.field q (k.hom a) = 0 :=
      (congrArg (fun b => D.field q (k.hom b)) ha0).trans hzero
    exact congrFun (hval.symm.trans hh) p
  · intro h
    have he : D.field q (k.hom a) = D.field q (k.hom 0) :=
      hval.trans ((funext h).trans hzero.symm)
    have ha0 : a = 0 := (ModuleCat.mono_iff_injective k.hom).mp inferInstance (D.injective q he)
    exact hr.symm.trans ((congrArg (fun a => e.hom a) ha0).trans (map_zero _))

private theorem compact_iff_vanishes_away (S : Manifold n M) (q : ℕ)
    (ω : (calculus S).forms q) :
    IsCompact (ModelData.sectionSupport ω.val) ↔
      ∃ K : Compacts M, ∀ p : compactComplementValue S K, ω.val p.val = 0 := by
  let := S.topologicalManifold.hausdorff
  constructor
  · intro h
    refine ⟨⟨_, h⟩, fun p => ?_⟩
    by_contra hn
    exact p.property (subset_closure hn)
  · rintro ⟨K, hK⟩
    apply K.isCompact'.of_isClosed_subset isClosed_closure
    apply closure_minimal _ K.isCompact'.isClosed
    intro p hp
    by_contra h
    exact hp (hK ⟨p, h⟩)

private theorem restrictAtInfinity_eq_zero_nat (hid : RestrictBetweenId.{u})
    (hcomp : RestrictBetweenComp.{u}) (hnested : RestrictFormsNested.{u})
    (hdegree : ExtendCochainMapDegree.{u}) (hcompare : RestrictFormsComparison.{u})
    (hiso : OpenFormsComparisonIsIso.{u}) (S : Manifold n M) (q : ℕ)
    (x : (formsValue S).X (q : ℤ)) :
    (restrictAtInfinityValue S).f (q : ℤ) x = 0 ↔
      IsCompact (ModelData.sectionSupport ((formsDegree S q).hom x).val) := by
  refine Iff.trans ?_ (compact_iff_vanishes_away S q ((formsDegree S q).hom x)).symm
  constructor
  · intro h
    let r := (restrictFormsValue S (compactComplementValue S ⊥)).f (q : ℤ) x
    have h' : (formsAtInfinityOfValue S ⊥).f (q : ℤ) r =
        (formsAtInfinityOfValue S ⊥).f (q : ℤ) 0 := h.trans (map_zero _).symm
    obtain ⟨K, hK, hL, he⟩ := (formsAtInfinity_eq_conditional hid hcomp S _ ⊥ ⊥ r 0).mp h'
    have hn := hnested S (compactComplementValue S ⊥) (compactComplementValue S K)
      (Set.compl_subset_compl.mpr hK)
    have hzero : (restrictFormsValue S (compactComplementValue S K)).f (q : ℤ) x = 0 :=
      (congrArg (fun f => f.f (q : ℤ) x) hn).symm.trans (he.trans (map_zero _))
    exact ⟨K, (restriction_eq_zero hdegree hcompare hiso S _ q x).mp hzero⟩
  · rintro ⟨K, hK⟩
    have h := (restriction_eq_zero hdegree hcompare hiso S _ q x).mpr hK
    have hs := congrArg (fun f => f.f (q : ℤ) x) (restrictAtInfinity_stage_conditional hnested S K)
    exact hs.symm.trans ((congrArg (fun z => (formsAtInfinityOfValue S K).f (q : ℤ) z) h).trans
      (map_zero _))

private theorem restrictAtInfinity_range (hid : RestrictBetweenId.{u})
    (hcomp : RestrictBetweenComp.{u}) (hnested : RestrictFormsNested.{u})
    (hdegree : ExtendCochainMapDegree.{u}) (hcompare : RestrictFormsComparison.{u})
    (hiso : OpenFormsComparisonIsIso.{u}) (hneg : FormsNegative.{u})
    (hrange : CompactFormsInclusionRange.{u}) (S : Manifold n M) (j : ℤ)
    (x : (formsValue S).X j) :
    (restrictAtInfinityValue S).f j x = 0 ↔
      ∃ z : (compactFormsValue S).X j, (compactFormsInclusionValue S).f j z = x := by
  cases j with
  | ofNat q =>
    refine (restrictAtInfinity_eq_zero_nat hid hcomp hnested hdegree hcompare hiso S q x).trans ?_
    have hr := hrange S q ((formsDegree S q).hom x)
    refine hr.trans ⟨?_, ?_⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, (ModuleCat.mono_iff_injective (formsDegree S q).hom).mp inferInstance hz⟩
    · rintro ⟨z, hz⟩
      exact ⟨z, congrArg (fun y => (formsDegree S q).hom y) hz⟩
  | negSucc q =>
    let j := Int.negSucc q
    have : Subsingleton ((formsValue S).X j) :=
      ModuleCat.subsingleton_of_isZero (hneg S j (Int.negSucc_lt_zero q)).1
    have h0 : x = 0 := Subsingleton.elim _ _
    exact ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ =>
      (congrArg (fun y => (restrictAtInfinityValue S).f j y) h0).trans (map_zero _)⟩

theorem restrictAtInfinity_kernel_conditional (hid : RestrictBetweenId.{u})
    (hcomp : RestrictBetweenComp.{u}) (hnested : RestrictFormsNested.{u})
    (hdegree : ExtendCochainMapDegree.{u}) (hcompare : RestrictFormsComparison.{u})
    (hiso : OpenFormsComparisonIsIso.{u}) (hneg : FormsNegative.{u})
    (hrange : CompactFormsInclusionRange.{u}) (hmono : CompactFormsInclusionMono.{u}) :
    RestrictAtInfinityKernel.{u} := by
  intro n M inst S
  have hr := restrictAtInfinity_range hid hcomp hnested hdegree hcompare hiso hneg hrange S
  have hzero : compactFormsInclusionValue S ≫ restrictAtInfinityValue S = 0 := by
    ext j x
    exact (hr j ((compactFormsInclusionValue S).f j x)).mpr ⟨x, rfl⟩
  let A := ShortComplex.mk (compactFormsInclusionValue S) (restrictAtInfinityValue S) hzero
  have hExact : A.Exact := HomologicalComplex.exact_of_degreewise_exact A (fun j =>
    (ShortComplex.moduleCat_exact_iff _).mpr (fun x hx => (hr j x).mp hx))
  have : Mono A.f := hmono S
  exact ⟨hzero, ⟨hExact.fIsKernel⟩⟩

end Top03.DeRham

universe v8_closure_11f7ed26a754b384_u0
noncomputable def _root_.«Top03».«DeRham».«formsAtInfinity» : _root_.«Specs».«Top03».«DeRham».«FormsType».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«formsAtInfinity_conditional».{v8_closure_11f7ed26a754b384_u0}
noncomputable def _root_.«Top03».«DeRham».«formsAtInfinityOf» : _root_.«Specs».«Top03».«DeRham».«FormsAtInfinityOfType».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«formsAtInfinityOf_conditional».{v8_closure_11f7ed26a754b384_u0}
theorem _root_.«Top03».«DeRham».«formsAtInfinity_eq» : _root_.«Specs».«Top03».«DeRham».«FormsAtInfinityEq».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«formsAtInfinity_eq_conditional».{v8_closure_11f7ed26a754b384_u0} (@_root_.«Top03».«DeRham».«restrictBetween_id».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«restrictBetween_comp».{v8_closure_11f7ed26a754b384_u0})
theorem _root_.«Top03».«DeRham».«formsAtInfinity_representative» : _root_.«Specs».«Top03».«DeRham».«FormsAtInfinityRepresentative».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«formsAtInfinity_representative_conditional».{v8_closure_11f7ed26a754b384_u0}
noncomputable def _root_.«Top03».«DeRham».«formsOutsideCompact» : _root_.«Specs».«Top03».«DeRham».«FormsOutsideCompactType».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«formsOutsideCompact_conditional».{v8_closure_11f7ed26a754b384_u0}
noncomputable def _root_.«Top03».«DeRham».«formsOutsideCompactMap» : _root_.«Specs».«Top03».«DeRham».«FormsOutsideCompactMapType».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«formsOutsideCompactMap_conditional».{v8_closure_11f7ed26a754b384_u0}
theorem _root_.«Top03».«DeRham».«formsOutsideCompact_system» : _root_.«Specs».«Top03».«DeRham».«FormsOutsideCompactSystem».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«formsOutsideCompact_system_conditional».{v8_closure_11f7ed26a754b384_u0} (@_root_.«Top03».«DeRham».«restrictBetween_id».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«restrictBetween_comp».{v8_closure_11f7ed26a754b384_u0})
noncomputable def _root_.«Top03».«DeRham».«restrictAtInfinity» : _root_.«Specs».«Top03».«DeRham».«RestrictAtInfinityType».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«restrictAtInfinity_conditional».{v8_closure_11f7ed26a754b384_u0}
theorem _root_.«Top03».«DeRham».«restrictAtInfinity_kernel» : _root_.«Specs».«Top03».«DeRham».«RestrictAtInfinityKernel».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«restrictAtInfinity_kernel_conditional».{v8_closure_11f7ed26a754b384_u0} (@_root_.«Top03».«DeRham».«restrictBetween_id».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«restrictBetween_comp».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«restrictForms_nested».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«extendCochainMap_degree».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«restrictForms_comparison».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«openFormsComparison_isIso».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«forms_negative».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«compactFormsInclusion_range».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«compactFormsInclusion_mono».{v8_closure_11f7ed26a754b384_u0})
theorem _root_.«Top03».«DeRham».«restrictAtInfinity_stage» : _root_.«Specs».«Top03».«DeRham».«RestrictAtInfinityStage».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«restrictAtInfinity_stage_conditional».{v8_closure_11f7ed26a754b384_u0} (@_root_.«Top03».«DeRham».«restrictForms_nested».{v8_closure_11f7ed26a754b384_u0})
theorem _root_.«Top03».«DeRham».«restrictAtInfinity_surjective» : _root_.«Specs».«Top03».«DeRham».«RestrictAtInfinitySurjective».{v8_closure_11f7ed26a754b384_u0} :=
  @_root_.«Top03».«DeRham».«restrictAtInfinity_surjective_conditional».{v8_closure_11f7ed26a754b384_u0} (@_root_.«Top03».«DeRham».«extendCochainMap_degree».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«restrictForms_comparison».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«openFormsComparison_field».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«pullbackChain_field».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«openFormsComparison_isIso».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«restrictForms_nested».{v8_closure_11f7ed26a754b384_u0}) (@_root_.«Top03».«DeRham».«forms_negative».{v8_closure_11f7ed26a754b384_u0})
