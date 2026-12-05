import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.DeRham.Forms
import Mathlib.Algebra.Category.ModuleCat.EpiMono

/-! Pullback, restriction, and support for the Chapter 3 de Rham complexes. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory TopologicalSpace
open SmoothManifolds SmoothManifolds.MayerVietorisData
open Specs.Top03.DeRham

universe u

namespace Top03.DeRham

variable {n m l : ℕ} {M N P : Type u}
  [TopologicalSpace M] [TopologicalSpace N] [TopologicalSpace P]

/-- The complex of smooth differential forms with the exterior derivative. -/
abbrev forms (S : Manifold n M) := formsValue S

/-- The nonnegative pullback on the intrinsic form spaces. -/
abbrev pullbackChain (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) :=
  pullbackChainValue S T f hf

abbrev pullbackForms (S : Manifold n M) (T : Manifold m N) (f : M → N)
    (hf : MapData.IsSmoothMap S T f) : forms T ⟶ forms S :=
  pullbackFormsValue S T f hf

abbrev compactComplement (S : Manifold n M) (K : Compacts M) := compactComplementValue S K

/-- The full subcomplex of forms with compact closed support. -/
abbrev compactForms (S : Manifold n M) := compactFormsValue S

abbrev compactFormsInclusion (S : Manifold n M) : compactForms S ⟶ forms S :=
  compactFormsInclusionValue S

abbrev restrictForms (S : Manifold n M) (U : Opens M) : forms S ⟶ forms (openManifold S U) :=
  restrictFormsValue S U

abbrev restrictBetween (S : Manifold n M) (U V : Opens M) (h : V ≤ U) :
    forms (openManifold S U) ⟶ forms (openManifold S V) :=
  restrictBetweenValue S U V h

/-- The restricted ambient sections, with the local exterior derivative. -/
abbrev restrictedForms (S : Manifold n M) (U : Opens M) := restrictedFormsValue S U

abbrev ambientRestriction (S : Manifold n M) (U : Opens M) : forms S ⟶ restrictedForms S U :=
  ambientRestrictionValue S U

/-- Identify restricted ambient sections with intrinsic forms on an open submanifold. -/
abbrev openFormsComparison (S : Manifold n M) (U : Opens M) :
    restrictedForms S U ⟶ forms (openManifold S U) :=
  openFormsComparisonValue S U

theorem extendCochainMap_degree {A B : Cochain.{u}} (f : ChainMap A B) (q : ℕ) :
    (extendCochain.map (moduleCochainMap f)).f (q : ℤ) ≫ (extendDegree B q).hom =
      (extendDegree A q).hom ≫ ModuleCat.ofHom (f.map q) := by
  change (HomologicalComplex.extendMap (moduleCochainMap f) ComplexShape.embeddingUpNat).f
    (q : ℤ) ≫ _ = _
  rw [HomologicalComplex.extendMap_f (moduleCochainMap f) ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)]
  simp only [extendDegree, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

theorem extendCochain_d (A : Cochain.{u}) (q : ℕ) :
    (extendCochain.obj (moduleCochain A)).d (q : ℤ) ((q + 1 : ℕ) : ℤ) ≫
        (extendDegree A (q + 1)).hom =
      (extendDegree A q).hom ≫ ModuleCat.ofHom (A.d q) := by
  change ((moduleCochain A).extend ComplexShape.embeddingUpNat).d
    (q : ℤ) ((q + 1 : ℕ) : ℤ) ≫ _ = _
  rw [HomologicalComplex.extend_d_eq (moduleCochain A) ComplexShape.embeddingUpNat
    (show ComplexShape.embeddingUpNat.f q = (q : ℤ) from rfl)
    (show ComplexShape.embeddingUpNat.f (q + 1) = ((q + 1 : ℕ) : ℤ) from rfl)]
  simp only [extendDegree, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    moduleCochain, CochainComplex.of_d]

private theorem extendedNegative (A : Cochain.{u}) (j : ℤ) (hj : j < 0) :
    Limits.IsZero ((extendCochain.obj (moduleCochain A)).X j) :=
  (moduleCochain A).isZero_extend_X _ j (fun q h => by
    change (q : ℤ) = j at h
    exact (not_lt_of_ge (Int.natCast_nonneg q)) (h.symm ▸ hj))

theorem forms_negative (S : Manifold n M) (j : ℤ) (hj : j < 0) :
    Limits.IsZero ((forms S).X j) ∧ Limits.IsZero ((compactForms S).X j) :=
  ⟨extendedNegative _ j hj, extendedNegative _ j hj⟩

theorem forms_empty [IsEmpty M] (S : Manifold n M) (j : ℤ) :
    Limits.IsZero ((forms S).X j) ∧ Limits.IsZero ((compactForms S).X j) := by
  cases j with
  | ofNat q =>
    refine ⟨Limits.IsZero.of_iso ?_ (formsDegree S q),
      Limits.IsZero.of_iso ?_ (compactFormsDegree S q)⟩
    · exact ModuleCat.isZero_iff_subsingleton.mpr
        ⟨fun ω η => Subtype.ext (funext fun p => isEmptyElim p)⟩
    · exact ModuleCat.isZero_iff_subsingleton.mpr
        ⟨fun ω η => Subtype.ext (Subtype.ext (funext fun p => isEmptyElim p))⟩
  | negSucc q => exact forms_negative S _ (Int.negSucc_lt_zero q)

theorem pullbackChain_field (S : Manifold n M) (T : Manifold m N)
    (f : M → N) (hf : MapData.IsSmoothMap S T f) (q : ℕ) (ω : (calculus T).forms q) :
    ((pullbackChain S T f hf).map q ω).val =
      FormPullbackData.pullbackField S T f (SmoothManifolds.differential S T f hf) ω.val :=
  rfl

theorem pullbackChain_support (S : Manifold n M) (T : Manifold m N)
    (f : M → N) (hf : MapData.IsSmoothMap S T f) (q : ℕ) (ω : (calculus T).forms q) :
    ModelData.sectionSupport ((pullbackChain S T f hf).map q ω).val ⊆
      f ⁻¹' ModelData.sectionSupport ω.val := by
  rw [pullbackChain_field]
  exact ExteriorDerivativeResults.pullback_support S T f
    (continuous_iff_continuousAt.mpr fun p => (hf p).1)
    (SmoothManifolds.differential S T f hf) q ω.val

theorem pullbackForms_id (S : Manifold n M) :
    pullbackForms S S id (smoothId S) = 𝟙 (forms S) := by
  change extendCochain.map (moduleCochainMap (pullbackChain S S id (smoothId S))) = 𝟙 _
  refine (congrArg extendCochain.map ?_).trans (CategoryTheory.Functor.map_id extendCochain _)
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ω
  apply Subtype.ext
  exact FormPullbackResults.pullback_id S
    (SmoothManifolds.differential S S id (smoothId S))
    (SmoothManifolds.differential_spec S S id (smoothId S)) q ω.val

theorem pullbackForms_comp (S : Manifold n M) (T : Manifold m N) (U : Manifold l P)
    (f : M → N) (g : N → P) (hf : MapData.IsSmoothMap S T f) (hg : MapData.IsSmoothMap T U g) :
    pullbackForms S U (g ∘ f) (smoothComp hf hg) =
      pullbackForms T U g hg ≫ pullbackForms S T f hf := by
  change extendCochain.map (moduleCochainMap (pullbackChain S U (g ∘ f) (smoothComp hf hg))) =
    extendCochain.map (moduleCochainMap (pullbackChain T U g hg)) ≫
      extendCochain.map (moduleCochainMap (pullbackChain S T f hf))
  rw [← Functor.map_comp]
  apply congrArg extendCochain.map
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ω
  apply Subtype.ext
  exact FormPullbackResults.pullback_comp S T U f g hf hg
    (SmoothManifolds.differential S T f hf) (SmoothManifolds.differential T U g hg)
    (SmoothManifolds.differential S U (g ∘ f) (smoothComp hf hg))
    (SmoothManifolds.differential_spec S T f hf) (SmoothManifolds.differential_spec T U g hg)
    (SmoothManifolds.differential_spec S U (g ∘ f) (smoothComp hf hg)) q ω.val

theorem openFormsComparison_isIso (S : Manifold n M) (U : Opens M) :
    IsIso (openFormsComparison S U) := by
  let f := moduleCochainMap (openFormsComparisonChain S U)
  have (q : ℕ) : IsIso (f.f q) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr
      (P202.DeRhamComparison.openFormsPullbackChain_bijective S U (calculus S)
        (calculus (openManifold S U)) (restrictedCalculus S U) q)
  have : IsIso f := HomologicalComplex.Hom.isIso_of_components f
  exact Functor.map_isIso extendCochain f

theorem openFormsComparison_field (S : Manifold n M) (U : Opens M)
    (q : ℕ) (ω : (restrictedCalculus S U).complex.Obj q) (p : U) :
    ((openFormsComparisonChain S U).map q ω).val p =
      FormPullbackData.fiberPullback
        (V := TangentData.TangentSpace (openManifold S U) p)
        (W := TangentData.TangentSpace S p.val) q
        (P202.DeRhamComparison.openInclusionTangentEquiv S U p).toLinearMap
        ((restrictedCalculus S U).field q ω p) :=
  P202.DeRhamComparison.openFormsPullbackChain_field S U (calculus S)
    (calculus (openManifold S U)) (restrictedCalculus S U) q ω p

theorem restrictForms_comparison (S : Manifold n M) (U : Opens M) :
    ambientRestriction S U ≫ openFormsComparison S U = restrictForms S U := by
  let R := OpenForms.globalRestriction (calculus S) U (restrictedCalculus S U)
  let E := openFormsComparisonChain S U
  let hi := P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U
  change extendCochain.map (moduleCochainMap R) ≫ extendCochain.map (moduleCochainMap E) =
    extendCochain.map (moduleCochainMap (pullbackChain (openManifold S U) S Subtype.val hi))
  rw [← Functor.map_comp]
  apply congrArg extendCochain.map
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ω
  apply Subtype.ext
  funext p
  change ((openFormsComparisonChain S U).map q
    ((OpenForms.globalRestriction (calculus S) U (restrictedCalculus S U)).map q ω)).val p = _
  rw [openFormsComparison_field, OpenForms.globalRestriction_field]
  rfl

section NestedRestriction

attribute [local irreducible] TangentData.smoothGermAlgebra TangentData.pointDerivations

set_option maxHeartbeats 900000 in
private theorem restrictBetween_compare_degree (S : Manifold n M) (U V : Opens M) (h : V ≤ U)
    (q : ℕ) (ω : (restrictedCalculus S U).complex.Obj q) :
    (pullbackChain (openManifold S V) (openManifold S U)
      (P202.DeRhamComparison.openInclusionMap U V h)
      (P202.DeRhamComparison.openInclusionMap_smooth S U V h)).map q
        ((openFormsComparisonChain S U).map q ω) =
      (openFormsComparisonChain S V).map q
        ((OpenForms.openRestriction U V h (restrictedCalculus S U)
          (restrictedCalculus S V)).map q ω) := by
  apply Subtype.ext
  rw [pullbackChain_field]
  funext p
  change FormPullbackData.pullbackField (openManifold S V) (openManifold S U)
      (P202.DeRhamComparison.openInclusionMap U V h)
      (P202.DeRhamComparison.nestedOpenDifferential S U V h)
      ((openFormsComparisonChain S U).map q ω).val p = _
  unfold FormPullbackData.pullbackField
  rw [openFormsComparison_field S U q ω (P202.DeRhamComparison.openInclusionMap U V h p)]
  refine Eq.trans ?_ (openFormsComparison_field S V q
    ((OpenForms.openRestriction U V h (restrictedCalculus S U)
      (restrictedCalculus S V)).map q ω) p).symm
  symm
  have hr : (restrictedCalculus S V).field q
      ((OpenForms.openRestriction U V h (restrictedCalculus S U)
        (restrictedCalculus S V)).map q ω) p =
      (restrictedCalculus S U).field q ω (P202.DeRhamComparison.openInclusionMap U V h p) :=
    congrFun (OpenForms.openRestriction_field U V h
      (restrictedCalculus S U) (restrictedCalculus S V) q ω) p
  refine (congrArg (FormPullbackData.fiberPullback
    (V := TangentData.TangentSpace (openManifold S V) p)
    (W := TangentData.TangentSpace S p.val) q
    (P202.DeRhamComparison.openInclusionTangentEquiv S V p).toLinearMap) hr).trans ?_
  rw [← P202.DeRhamComparison.nestedOpenDifferential_comp S U V h p]
  simp only [FormPullbackData.fiberPullback, ← LinearMap.dualMap_comp_dualMap,
    exteriorPower.map_comp, LinearMap.comp_apply]

end NestedRestriction

/-- Pulling back an intrinsic form between two open submanifolds agrees
with restricting its ambient section to the smaller open set. -/
theorem restrictBetween_comparison (S : Manifold n M) (U V : Opens M) (h : V ≤ U) :
    openFormsComparison S U ≫ restrictBetween S U V h =
      extendCochain.map (moduleCochainMap
        (OpenForms.openRestriction U V h (restrictedCalculus S U) (restrictedCalculus S V))) ≫
        openFormsComparison S V := by
  let R := OpenForms.openRestriction U V h (restrictedCalculus S U) (restrictedCalculus S V)
  let F := pullbackChain (openManifold S V) (openManifold S U)
    (P202.DeRhamComparison.openInclusionMap U V h)
    (P202.DeRhamComparison.openInclusionMap_smooth S U V h)
  change extendCochain.map (moduleCochainMap (openFormsComparisonChain S U)) ≫
        extendCochain.map (moduleCochainMap F) =
      extendCochain.map (moduleCochainMap R) ≫
        extendCochain.map (moduleCochainMap (openFormsComparisonChain S V))
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
  apply congrArg extendCochain.map
  apply HomologicalComplex.hom_ext
  intro q
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro ω
  exact restrictBetween_compare_degree S U V h q ω

theorem restrictForms_nested (S : Manifold n M) (U V : Opens M) (h : V ≤ U) :
    restrictForms S U ≫ restrictBetween S U V h = restrictForms S V := by
  exact (pullbackForms_comp (openManifold S V) (openManifold S U) S
    (P202.DeRhamComparison.openInclusionMap U V h) Subtype.val
    (P202.DeRhamComparison.openInclusionMap_smooth S U V h)
    (P202.DeRhamComparison.openSubmanifold_inclusion_smooth S U)).symm

theorem restrictBetween_comp (S : Manifold n M) (U V W : Opens M) (h : V ≤ U) (k : W ≤ V) :
    restrictBetween S U V h ≫ restrictBetween S V W k =
      restrictBetween S U W (k.trans h) := by
  exact (pullbackForms_comp (openManifold S W) (openManifold S V) (openManifold S U)
    (P202.DeRhamComparison.openInclusionMap V W k) (P202.DeRhamComparison.openInclusionMap U V h)
    (P202.DeRhamComparison.openInclusionMap_smooth S V W k)
    (P202.DeRhamComparison.openInclusionMap_smooth S U V h)).symm

@[simp] theorem restrictBetween_id (S : Manifold n M) (U : Opens M) :
    restrictBetween S U U le_rfl = 𝟙 (forms (openManifold S U)) :=
  pullbackForms_id (openManifold S U)

@[simp] theorem compactComplement_coe (S : Manifold n M) (K : Compacts M) :
    (compactComplement S K : Set M) = (K : Set M)ᶜ :=
  rfl

theorem compactComplement_antitone (S : Manifold n M) :
    Antitone (compactComplement S) :=
  fun _ _ h => Set.compl_subset_compl.mpr h

private theorem compactInclusion_degree_apply (S : Manifold n M) (q : ℕ)
    (x : (compactForms S).X (q : ℤ)) :
    (formsDegree S q).hom ((compactFormsInclusion S).f (q : ℤ) x) =
      (compactCalculus S).inclusion.map q ((compactFormsDegree S q).hom x) :=
  congrArg (fun f => f x) (extendCochainMap_degree (compactCalculus S).inclusion q)

theorem compactFormsInclusion_range (S : Manifold n M) (q : ℕ) (ω : (calculus S).forms q) :
    IsCompact (ModelData.sectionSupport ω.val) ↔
      ∃ x : (compactForms S).X (q : ℤ),
        (formsDegree S q).hom ((compactFormsInclusion S).f (q : ℤ) x) = ω := by
  have hr := (compactCalculus S).range q ω
  constructor
  · intro hω
    obtain ⟨x, hx⟩ := hr.mp ⟨hω, Set.subset_univ _⟩
    refine ⟨(compactFormsDegree S q).inv x, ?_⟩
    rw [compactInclusion_degree_apply]
    have he := congrArg (fun f => f x) (compactFormsDegree S q).inv_hom_id
    exact (congrArg ((compactCalculus S).inclusion.map q) he).trans hx
  · rintro ⟨x, hx⟩
    exact (hr.mpr ⟨(compactFormsDegree S q).hom x,
      (compactInclusion_degree_apply S q x).symm.trans hx⟩).1

theorem compactFormsInclusion_mono (S : Manifold n M) : Mono (compactFormsInclusion S) := by
  apply HomologicalComplex.mono_of_mono_f
  intro j
  cases j with
  | ofNat q =>
    refine (ModuleCat.mono_iff_injective _).mpr (fun x y h => ?_)
    apply (compactFormsDegree S q).toLinearEquiv.injective
    apply (compactCalculus S).injective q
    change (compactCalculus S).inclusion.map q ((compactFormsDegree S q).hom x) =
      (compactCalculus S).inclusion.map q ((compactFormsDegree S q).hom y)
    exact (compactInclusion_degree_apply S q x).symm.trans
      ((congrArg (formsDegree S q).hom h).trans (compactInclusion_degree_apply S q y))
  | negSucc q =>
    exact (forms_negative S _ (Int.negSucc_lt_zero q)).2.mono _

end Top03.DeRham
