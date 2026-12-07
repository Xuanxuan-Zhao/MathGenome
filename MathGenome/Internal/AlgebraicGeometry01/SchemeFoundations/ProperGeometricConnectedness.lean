import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperGeometricConnectedness
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FormalFunctions
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Spectrum.Prime.RingHom
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FormalFunctions
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology
open Specs.SchemeFoundations.FormalFunctions
open scoped TensorProduct IntermediateField.algebraAdjoinAdjoin

universe u

namespace SchemeFoundations.ProperGeometricConnectedness

attribute [local instance] Classical.propDecidable

/-- The indicator of a clopen of a scheme, as a global function. -/
private theorem exists_indicator (X : Scheme.{u}) {s : Set X} (hs : IsClopen s) :
    ∃ e : Γ(X, ⊤), ∀ x : X, X.presheaf.Γgerm x e = if x ∈ s then 1 else 0 := by
  classical
  let U : Bool → X.Opens
    | true => ⟨s, hs.2⟩
    | false => ⟨sᶜ, hs.1.isOpen_compl⟩
  let v (i : Bool) : Γ(X, U i) := if i then 1 else 0
  have hcov : (⊤ : X.Opens) ≤ iSup U := by
    intro x _
    rw [Opens.mem_iSup]
    by_cases h : x ∈ s
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨e, he, -⟩ := X.sheaf.existsUnique_gluing' U ⊤
    (fun i => (U i).leTop) hcov v (by
      intro i j
      rcases i <;> rcases j
      · rfl
      · have hb : U false ⊓ U true = ⊥ := by
          ext x
          change ((x ∉ s) ∧ x ∈ s) ↔ False
          simp
        have h : Subsingleton Γ(X, U false ⊓ U true) := hb ▸ inferInstance
        exact @Subsingleton.elim _ h _ _
      · have hb : U true ⊓ U false = ⊥ := by
          ext x
          change ((x ∈ s) ∧ x ∉ s) ↔ False
          simp
        have h : Subsingleton Γ(X, U true ⊓ U false) := hb ▸ inferInstance
        exact @Subsingleton.elim _ h _ _
      · rfl)
  change Γ(X, ⊤) at e
  change ∀ i, X.presheaf.map (U i).leTop.op e = v i at he
  refine ⟨e, fun x => ?_⟩
  by_cases h : x ∈ s
  · have hx : x ∈ U true := h
    rw [ite_eq_left h, ← X.presheaf.Γgerm_res_apply x hx (i := (U true).leTop), he true]
    exact map_one (X.presheaf.germ _ x hx).hom
  · have hx : x ∈ U false := h
    rw [ite_eq_right h, ← X.presheaf.Γgerm_res_apply x hx (i := (U false).leTop), he false]
    exact map_zero (X.presheaf.germ _ x hx).hom

private def indicator (X : Scheme.{u}) {s : Set X} (hs : IsClopen s) : Γ(X, ⊤) := by
  classical
  exact (exists_indicator X hs).choose

private theorem indicator_germ (X : Scheme.{u}) {s : Set X} (hs : IsClopen s) (x : X) :
    X.presheaf.Γgerm x (indicator X hs) = if x ∈ s then 1 else 0 := by
  classical
  exact (exists_indicator X hs).choose_spec x

private theorem indicator_idempotent (X : Scheme.{u}) {s : Set X} (hs : IsClopen s) :
    IsIdempotentElem (indicator X hs) := by
  classical
  apply TopCat.Presheaf.section_ext X.sheaf ⊤
  intro x _
  change (X.presheaf.Γgerm x).hom (_ * _) = (X.presheaf.Γgerm x).hom _
  rw [map_mul]
  change X.presheaf.Γgerm x _ * X.presheaf.Γgerm x _ = X.presheaf.Γgerm x _
  by_cases h : x ∈ s <;> simp [indicator_germ, h]

private theorem appTop_indicator {X Y : Scheme.{u}} (f : X ⟶ Y) {s : Set Y} (hs : IsClopen s) :
    f.appTop (indicator Y hs) = indicator X (hs.preimage f.continuous) := by
  classical
  apply TopCat.Presheaf.section_ext X.sheaf ⊤
  intro x _
  change X.presheaf.Γgerm x _ = X.presheaf.Γgerm x _
  have h := f.germ_stalkMap_apply ⊤ x (by trivial) (indicator Y hs)
  change f.stalkMap x (Y.presheaf.Γgerm (f x) (indicator Y hs)) =
    X.presheaf.Γgerm x (f.appTop (indicator Y hs)) at h
  rw [← h, indicator_germ, indicator_germ]
  by_cases hx : f x ∈ s
  · rw [ite_eq_left hx, ite_eq_left (show x ∈ f ⁻¹' s from hx)]
    exact map_one (f.stalkMap x).hom
  · rw [ite_eq_right hx, ite_eq_right (show x ∉ f ⁻¹' s from hx)]
    exact map_zero (f.stalkMap x).hom

private theorem indicator_eq_empty_or_univ (X : Scheme.{u}) {s : Set X} (hs : IsClopen s)
    (he : indicator X hs = 0 ∨ indicator X hs = 1) : s = ∅ ∨ s = Set.univ := by
  classical
  rcases he with he | he
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h := indicator_germ X hs x
    rw [he, ite_eq_left hx] at h
    exact zero_ne_one ((map_zero (X.presheaf.Γgerm x).hom).symm.trans h)
  · right
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    have h := indicator_germ X hs x
    rw [he, ite_eq_right hx] at h
    exact one_ne_zero ((map_one (X.presheaf.Γgerm x).hom).symm.trans h)

section Thickenings

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (I : Ideal A)

private theorem thickening_range (m : ℕ) :
    Set.range (thickeningι f I m) = f ⁻¹' PrimeSpectrum.zeroLocus ((I ^ m : Ideal A) : Set A) := by
  rw [thickeningι, Scheme.Pullback.range_fst]
  congr 1
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I ^ m))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker]

private theorem thickening_range_subset (m : ℕ) :
    Set.range (thickeningι f I m) ⊆ Set.range (thickeningι f I 1) := by
  rw [thickening_range, thickening_range, pow_one]
  rcases m.eq_zero_or_pos with rfl | hm
  · simp only [pow_zero, Ideal.one_eq_top, Submodule.top_coe, PrimeSpectrum.zeroLocus_univ]
    intro x hx
    exact hx.elim
  · rw [PrimeSpectrum.zeroLocus_pow I hm.ne']
  
private theorem thickening_closedEmbedding (m : ℕ) :
    IsClosedEmbedding (thickeningι f I m) := by
  let : IsClosedImmersion
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ m)))) :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  exact Scheme.Hom.isClosedEmbedding _

private theorem thickening_clopen {s : Set (thickening f I 1)} (hs : IsClopen s) (m : ℕ) :
    IsClopen ((thickeningι f I m) ⁻¹' (thickeningι f I 1 '' s)) := by
  let i := thickeningι f I 1
  let j := thickeningι f I m
  have hc := (thickening_closedEmbedding f I 1).isClosedMap
  have hinj := (thickening_closedEmbedding f I 1).injective
  have hcompl : (j ⁻¹' (i '' s))ᶜ = j ⁻¹' (i '' sᶜ) := by
    ext x
    obtain ⟨y, hy⟩ := thickening_range_subset f I m ⟨x, rfl⟩
    change i y = j x at hy
    change j x ∉ i '' s ↔ j x ∈ i '' sᶜ
    constructor
    · intro hx
      exact ⟨y, fun hys => hx ⟨y, hys, hy⟩, hy⟩
    · rintro ⟨z, hz, hzx⟩ ⟨w, hw, hwx⟩
      exact hz (hinj (hzx.trans hwx.symm) ▸ hw)
  refine ⟨(hc s hs.1).preimage j.continuous, ?_⟩
  rw [← isClosed_compl_iff, hcompl]
  exact (hc sᶜ hs.2.isClosed_compl).preimage j.continuous

/-- A clopen of the first thickening gives compatible idempotents on all thickenings. -/
private def thickeningIndicator {s : Set (thickening f I 1)} (hs : IsClopen s) :
    structureLimit f I :=
  ⟨fun m => indicator _ (thickening_clopen f I hs m), fun m l h => by
    rw [appTop_indicator]
    have he : (thickeningTransition f I h) ⁻¹'
        ((thickeningι f I l) ⁻¹' (thickeningι f I 1 '' s)) =
        (thickeningι f I m) ⁻¹' (thickeningι f I 1 '' s) := by
      ext x
      change (thickeningι f I l) (thickeningTransition f I h x) ∈ (thickeningι f I 1) '' s ↔
        (thickeningι f I m) x ∈ (thickeningι f I 1) '' s
      rw [← Scheme.Hom.comp_apply, thickeningTransition_ι]
    let cl₁ : {t : Set (thickening f I m) // IsClopen t} :=
      ⟨_, (thickening_clopen f I hs l).preimage (thickeningTransition f I h).continuous⟩
    let cl₂ : {t : Set (thickening f I m) // IsClopen t} := ⟨_, thickening_clopen f I hs m⟩
    exact congrArg (fun t => indicator _ t.2) (show cl₁ = cl₂ from Subtype.ext he)⟩

private theorem thickeningIndicator_one {s : Set (thickening f I 1)} (hs : IsClopen s) :
    (thickeningIndicator f I hs).1 1 = indicator _ hs := by
  have he := Set.preimage_image_eq s (thickening_closedEmbedding f I 1).injective
  let cl₁ : {t : Set (thickening f I 1) // IsClopen t} := ⟨_, thickening_clopen f I hs 1⟩
  let cl₂ : {t : Set (thickening f I 1) // IsClopen t} := ⟨s, hs⟩
  exact congrArg (fun t => indicator _ t.2) (show cl₁ = cl₂ from Subtype.ext he)

/-- The degree-zero ring theorem forces connectedness of every closed fibre over a
maximal ideal when the canonical affine base map on global functions is invertible. -/
theorem connected_maximal_fibre (ff : formalFunctionsRingType.{u})
    [IsNoetherianRing A] [IsProper f] (hI : I.IsMaximal)
    (hf : Function.Bijective (globalBaseMap f).hom) :
    ConnectedSpace (thickening f I 1) := by
  let J := I.map (globalBaseMap f).hom
  obtain ⟨e, he⟩ := ff f I
  have hJ : J.IsMaximal := Ideal.IsMaximal.map_bijective _ hf hI
  have hJ' : (J ^ 1).IsMaximal := by simpa only [pow_one] using hJ
  let : Field (Γ(X, ⊤) ⧸ J ^ 1) := Ideal.Quotient.field _
  let ev : structureLimit f I →+* (Γ(X, ⊤) ⧸ J ^ 1) :=
    (AdicCompletion.evalₐ J 1).toRingHom.comp e.symm.toRingHom
  rw [connectedSpace_iff_clopen]
  constructor
  · by_contra hn
    have hempty : ∀ m, IsEmpty (thickening f I m) := by
      intro m
      refine ⟨fun x => ?_⟩
      obtain ⟨y, _⟩ := thickening_range_subset f I m ⟨x, rfl⟩
      exact hn ⟨y⟩
    have hz : (0 : structureLimit f I) = 1 := by
      apply Subtype.ext
      funext m
      exact TopCat.Presheaf.section_ext (thickening f I m).sheaf ⊤ _ _
        (fun x _ => (hempty m).false x |>.elim)
    exact zero_ne_one ((map_zero ev).symm.trans ((congrArg ev hz).trans (map_one ev)))
  · intro s hs
    let z := thickeningIndicator f I hs
    have hid : IsIdempotentElem z := by
      apply Subtype.ext
      funext m
      exact indicator_idempotent _ (thickening_clopen f I hs m)
    let a := AdicCompletion.evalₐ J 1 (e.symm z)
    have ha : IsIdempotentElem a := by
      change IsIdempotentElem (ev z)
      exact hid.map ev
    apply indicator_eq_empty_or_univ _ hs
    have hs' := thickeningIndicator_one f I hs
    rcases IsIdempotentElem.iff_eq_zero_or_one.mp ha with h | h
    · left
      have h' := he (e.symm z) 1 0 (h.trans (map_zero _).symm)
      simpa only [RingEquiv.apply_symm_apply, z, hs', map_zero] using h'
    · right
      have h' := he (e.symm z) 1 1 (h.trans (map_one _).symm)
      simpa only [RingEquiv.apply_symm_apply, z, hs', map_one] using h'

end Thickenings

section Sections

private theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) : f.appLE ⊤ ⊤ h = f.appTop :=
  f.appLE_eq_app (U := ⊤)

private theorem isIso_app_of_structureMap {X Y : Scheme.{u}} (p : X ⟶ Y)
    (h : IsIso (Specs.SchemeFoundations.AssociatedAffineSheaves.structureMap p))
    (U : Y.Opens) : IsIso (p.app U) := by
  let F := TopCat.Sheaf.forget CommRingCat.{u} Y.carrier ⋙
    (CategoryTheory.evaluation _ _).obj (op U)
  exact (inferInstance : IsIso (F.map (Specs.SchemeFoundations.AssociatedAffineSheaves.structureMap p)))

private theorem globalBaseMap_eq {A : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec A) :
    globalBaseMap p = (Scheme.ΓSpecIso A).inv ≫ p.appTop := by
  change (Scheme.ΓSpecIso A).inv ≫ p.appLE ⊤ ⊤ le_top = _
  exact congrArg (fun b => (Scheme.ΓSpecIso A).inv ≫ b) (appLE_top_top p le_top)

private theorem globalBaseMap_isPushout {A B : CommRingCat.{u}} {X Y : Scheme.{u}}
    {p : X ⟶ Spec A} {q : Y ⟶ Spec B} {a : Y ⟶ X} {φ : A ⟶ B}
    (h : IsPullback a q p (Spec.map φ)) [QuasiCompact p] [QuasiSeparated p] [Flat (Spec.map φ)] :
    IsPushout (globalBaseMap p) φ a.appTop (globalBaseMap q) := by
  let V : (Spec A).Opens := ⊤
  let W : (Spec B).Opens := ⊤
  let U : X.Opens := ⊤
  let Z : Y.Opens := ⊤
  have hW : W ≤ (Spec.map φ) ⁻¹ᵁ V := by simp [W, V]
  have hU : U ≤ p ⁻¹ᵁ V := by simp [U, V]
  have hZ : Z = a ⁻¹ᵁ U ⊓ q ⁻¹ᵁ W := by simp [Z, U, W]
  have hP := (isIso_pushoutSection_iff h hW hU hZ).mp
    (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right h hW hU hZ
      (isAffineOpen_top _) (isAffineOpen_top _)
      (by simpa only [U, Opens.map_top] using p.isCompact_preimage (isAffineOpen_top (Spec A)).isCompact)
      (by simpa only [U, Opens.map_top] using
        p.isQuasiSeparated_preimage (isAffineOpen_top (Spec A)).isQuasiSeparated))
  have hP' : IsPushout p.appTop (Spec.map φ).appTop a.appTop q.appTop := by
    simpa only [V, W, U, Z, appLE_top_top] using hP
  refine hP'.of_iso (Scheme.ΓSpecIso A) (.refl _) (Scheme.ΓSpecIso B) (.refl _) ?_ ?_ ?_ ?_
  · rw [globalBaseMap_eq]
    simp
  · exact Scheme.ΓSpecIso_naturality φ
  · simp
  · rw [globalBaseMap_eq]
    simp

private theorem flat_fromSpecStalk {X : Scheme.{u}} {x : X} {U : X.Opens}
    (hU : IsAffineOpen U) (hx : x ∈ U) : Flat (X.fromSpecStalk x) := by
  rw [← hU.fromSpecStalk_eq_fromSpecStalk hx, IsAffineOpen.fromSpecStalk]
  have hg : Flat (Spec.map (X.presheaf.germ U x hx)) := by
    rw [Flat.SpecMap_iff]
    let := X.presheaf.algebra_section_stalk ⟨x, hx⟩
    let := hU.isLocalization_stalk ⟨x, hx⟩
    exact RingHom.flat_algebraMap_iff.mpr
      (IsLocalization.flat (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl)
  infer_instance

/-- The canonical isomorphism on functions remains an isomorphism after passage to a local
base at a point. -/
private theorem isIso_globalBaseMap_stalk {X S : Scheme.{u}} (p : X ⟶ S)
    [QuasiCompact p] [QuasiSeparated p]
    (hp : IsIso (Specs.SchemeFoundations.AssociatedAffineSheaves.structureMap p)) (x : S) :
    IsIso (globalBaseMap (pullback.snd p (S.fromSpecStalk x))) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hx, -⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let g := S.fromSpecStalk x
  let h := IsPullback.of_hasPullback p g
  let a := pullback.fst p g
  let q := pullback.snd p g
  have hUtop : (⊤ : (Spec (S.presheaf.stalk x)).Opens) ≤ g ⁻¹ᵁ U := by
    intro y _
    have hy : g y ⤳ x := by
      change g y ∈ {z : S | z ⤳ x}
      rw [← S.range_fromSpecStalk]
      exact ⟨y, rfl⟩
    exact hy.mem_open U.2 hx
  have hg : Flat g := flat_fromSpecStalk hU hx
  have hpre : (⊤ : (pullback p g : Scheme).Opens) = a ⁻¹ᵁ (p ⁻¹ᵁ U) ⊓ q ⁻¹ᵁ ⊤ := by
    rw [Opens.map_top, inf_top_eq]
    change ⊤ = (pullback.fst p g) ⁻¹ᵁ (p ⁻¹ᵁ U)
    rw [← Scheme.Hom.comp_preimage, pullback.condition, Scheme.Hom.comp_preimage,
      top_unique hUtop, Opens.map_top]
  have hs := (isIso_pushoutSection_iff h hUtop le_rfl hpre).mp
    (isIso_pushoutSection_of_isQuasiSeparated_of_flat_right h hUtop le_rfl hpre hU
      (isAffineOpen_top _) (p.isCompact_preimage hU.isCompact)
      (p.isQuasiSeparated_preimage hU.isQuasiSeparated))
  have hp' : IsIso (p.appLE U (p ⁻¹ᵁ U) le_rfl) := by
    rw [p.appLE_eq_app]
    exact isIso_app_of_structureMap p hp U
  have hq := hs.isIso_inr_of_isIso
  rw [globalBaseMap_eq]
  let : IsIso q.appTop := by simpa only [appLE_top_top] using hq
  infer_instance

end Sections

section FieldExtensions

private theorem germs_eq_zero_or_one {X : Scheme.{u}} {e : Γ(X, ⊤)}
    (he : IsIdempotentElem e) (x : X) :
    X.presheaf.Γgerm x e = 0 ∨ X.presheaf.Γgerm x e = 1 := by
  let g := (X.presheaf.Γgerm x).hom
  have hg : IsIdempotentElem (g e) := he.map g
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (g e) with h | h
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp hg)
  · exact Or.inl (sub_eq_self.mp
      ((IsIdempotentElem.iff_eq_one_of_isUnit h).mp hg.one_sub))

private theorem eq_zero_or_one_of_preconnected {X : Scheme.{u}} [PreconnectedSpace X]
    {e : Γ(X, ⊤)} (he : IsIdempotentElem e) : e = 0 ∨ e = 1 := by
  let U := X.basicOpen e
  have hcompl : (U : Set X)ᶜ = X.basicOpen (1 - e) := by
    ext x
    change (x ∉ X.basicOpen e ↔ x ∈ X.basicOpen (1 - e))
    rw [Scheme.mem_basicOpen_top, Scheme.mem_basicOpen_top]
    change ¬IsUnit ((X.presheaf.Γgerm x).hom e) ↔
      IsUnit ((X.presheaf.Γgerm x).hom (1 - e))
    rw [map_sub, map_one]
    rcases germs_eq_zero_or_one he x with h | h
    · rw [show (X.presheaf.Γgerm x).hom e = 0 from h]
      simp
    · rw [show (X.presheaf.Γgerm x).hom e = 1 from h]
      simp
  have hc : IsClopen (U : Set X) :=
    ⟨isOpen_compl_iff.mp (hcompl.symm ▸ (X.basicOpen (1 - e)).2), U.2⟩
  rcases preconnectedSpace_iff_clopen.mp inferInstance _ hc with h | h
  · left
    apply TopCat.Presheaf.section_ext X.sheaf ⊤
    intro x _
    change X.presheaf.Γgerm x e = (X.presheaf.Γgerm x).hom 0
    rw [map_zero]
    rcases germs_eq_zero_or_one he x with hg | hg
    · exact hg
    · have hx : x ∈ U := (Scheme.mem_basicOpen_top X e x).mpr (hg.symm ▸ isUnit_one)
      exact (show x ∈ (∅ : Set X) from h ▸ hx).elim
  · right
    apply TopCat.Presheaf.section_ext X.sheaf ⊤
    intro x _
    change X.presheaf.Γgerm x e = (X.presheaf.Γgerm x).hom 1
    rw [map_one]
    have hx : x ∈ (U : Set X) := h.symm ▸ Set.mem_univ x
    exact (IsIdempotentElem.iff_eq_one_of_isUnit
      ((Scheme.mem_basicOpen_top X e x).mp hx)).mp (he.map (X.presheaf.Γgerm x).hom)

/-- A finitely generated subfield over a field quotient can be obtained as the residue field
of a flat Noetherian algebra. Use a polynomial algebra on the generators and localize
at the kernel of evaluation. -/
private theorem lift_generated_field {A : CommRingCat.{u}} [IsNoetherianRing A]
    {k K : Type u} [Field k] [Field K] [Algebra k K]
    (ρ : A →+* k) (hρ : Function.Surjective ρ) (s : Finset K) :
    ∃ (B : CommRingCat.{u}), IsNoetherianRing B ∧
      ∃ (φ : A →+* B) (σ : B →+* IntermediateField.adjoin k (s : Set K)),
        φ.Flat ∧ Function.Surjective σ ∧ σ.comp φ = (algebraMap k _).comp ρ := by
  classical
  let D := Algebra.adjoin k (s : Set K)
  let L := IntermediateField.adjoin k (s : Set K)
  let ι := {x : K // x ∈ s}
  let v : ι → D := fun a => ⟨a, Algebra.subset_adjoin a.2⟩
  let P := MvPolynomial ι A
  let δ : P →+* D := (MvPolynomial.aeval v).toRingHom.comp (MvPolynomial.map ρ)
  have hδ : Function.Surjective δ := by
    intro a
    have ha : (a : K) ∈ (MvPolynomial.aeval (R := k) ((↑) : ι → K)).range := by
      rw [← Algebra.adjoin_eq_range]
      exact a.2
    obtain ⟨b, hb⟩ := ha
    obtain ⟨c, hc⟩ := MvPolynomial.map_surjective ρ hρ b
    refine ⟨c, Subtype.ext ?_⟩
    change D.val (MvPolynomial.aeval v (MvPolynomial.map ρ c)) = _
    rw [hc]
    have hv : D.val.comp (MvPolynomial.aeval v) = MvPolynomial.aeval (R := k) ((↑) : ι → K) := by
      ext i
      simp [v]
    exact (congrArg (fun f : MvPolynomial ι k →ₐ[k] K => f b) hv).trans hb
  let q : P →+* L := (algebraMap D L).comp δ
  let m := RingHom.ker q
  let : m.IsPrime := RingHom.ker_isPrime q
  let B := Localization.AtPrime m
  have hu (a : m.primeCompl) : IsUnit (q a) :=
    isUnit_iff_ne_zero.mpr a.2
  let σ : B →+* L := IsLocalization.lift hu
  let φ : A →+* B := (algebraMap P B).comp (algebraMap A P)
  have hflat : φ.Flat := by
    apply RingHom.Flat.comp <;> apply RingHom.flat_algebraMap_iff.mpr <;> infer_instance
  have hσ : Function.Surjective σ := by
    intro y
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors D) y
    obtain ⟨x, hx⟩ := hδ a
    obtain ⟨t, ht⟩ := hδ b
    have ht' : t ∈ m.primeCompl := by
      change q t ≠ 0
      change algebraMap D L (δ t) ≠ 0
      rw [ht]
      exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective D L)).mpr
        (mem_nonZeroDivisors_iff_ne_zero.mp b.2)
    refine ⟨IsLocalization.mk' B x ⟨t, ht'⟩, ?_⟩
    rw [show σ = IsLocalization.lift hu from rfl, IsLocalization.lift_mk'_spec]
    change algebraMap D L (δ x) = algebraMap D L (δ t) * y
    rw [hx, ht, mul_comm]
    exact hab.symm
  refine ⟨CommRingCat.of B, inferInstance, φ, σ, hflat, hσ, ?_⟩
  change σ.comp ((algebraMap P B).comp (algebraMap A P)) = _
  rw [← RingHom.comp_assoc, IsLocalization.lift_comp]
  apply RingHom.ext
  intro a
  change algebraMap D L (MvPolynomial.aeval v (MvPolynomial.map ρ (MvPolynomial.C a))) = _
  rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
  exact (IsScalarTower.algebraMap_apply k D L (ρ a)).symm

variable (k : Type u) [Field k] (K : Type u) [Field K] [Algebra k K]
  (M : Type u) [CommRing M] [Algebra k M]

private def tensorInclusion (L : IntermediateField k K) :
    L ⊗[k] M →ₐ[k] K ⊗[k] M :=
  Algebra.TensorProduct.map L.val (AlgHom.id k M)

private theorem tensorInclusion_injective (L : IntermediateField k K) :
    Function.Injective (tensorInclusion k K M L) :=
  Module.Flat.rTensor_preserves_injective_linearMap L.val.toLinearMap Subtype.val_injective

private theorem tensorInclusion_comp {L U : IntermediateField k K} (h : L ≤ U)
    (w : L ⊗[k] M) :
    tensorInclusion k K M U
      (Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id k M) w) =
      tensorInclusion k K M L w := by
  change ((tensorInclusion k K M U).comp
    (Algebra.TensorProduct.map (IntermediateField.inclusion h) (AlgHom.id k M))) w = _
  rw [tensorInclusion, ← Algebra.TensorProduct.map_comp]
  rfl

set_option maxHeartbeats 800000 in
private theorem exists_tensor_lift (z : K ⊗[k] M) :
    ∃ (s : Finset K) (w : IntermediateField.adjoin k (s : Set K) ⊗[k] M),
      tensorInclusion k K M _ w = z := by
  classical
  refine TensorProduct.inductionOn z (motive := fun z =>
    ∃ (s : Finset K) (w : IntermediateField.adjoin k (s : Set K) ⊗[k] M),
      tensorInclusion k K M _ w = z) ?_ ?_
  · intro x m
    let s : Finset K := {x}
    let L := IntermediateField.adjoin k (s : Set K)
    let x' : L := ⟨x, IntermediateField.subset_adjoin _ _ (by simp [s])⟩
    exact ⟨s, x' ⊗ₜ[k] m, rfl⟩
  · intro x y hx hy
    obtain ⟨s, v, hv⟩ := hx
    obtain ⟨t, w, hw⟩ := hy
    let U := IntermediateField.adjoin k (↑(s ∪ t) : Set K)
    have h₁ : IntermediateField.adjoin k (s : Set K) ≤ U :=
      IntermediateField.adjoin.mono k _ _ (fun _ hx => Finset.mem_union_left t hx)
    have h₂ : IntermediateField.adjoin k (t : Set K) ≤ U :=
      IntermediateField.adjoin.mono k _ _ (fun _ hx => Finset.mem_union_right s hx)
    refine ⟨s ∪ t, Algebra.TensorProduct.map (IntermediateField.inclusion h₁) (AlgHom.id k M) v +
      Algebra.TensorProduct.map (IntermediateField.inclusion h₂) (AlgHom.id k M) w, ?_⟩
    rw [map_add, tensorInclusion_comp, tensorInclusion_comp, hv, hw]

end FieldExtensions

section GeometricFibres

private theorem connected_fibre_of_surjection (ff : formalFunctionsRingType.{u})
    {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec A)
    [IsProper f] [IsIso (globalBaseMap f)] {k : Type u} [Field k]
    (ρ : A →+* k) (hρ : Function.Surjective ρ) :
    ConnectedSpace (pullback f (Spec.map (CommRingCat.ofHom ρ)) : Scheme) := by
  let I := RingHom.ker ρ
  have hI : I.IsMaximal := RingHom.ker_isMaximal_of_surjective ρ hρ
  have hf : Function.Bijective (globalBaseMap f).hom :=
    (asIso (globalBaseMap f)).commRingCatIsoToRingEquiv.bijective
  have hc := connected_maximal_fibre f I ff hI hf
  let e := (Ideal.quotEquivOfEq (pow_one I)).trans (ρ.quotientKerEquivOfSurjective hρ)
  let g := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ 1)))
  let g' := Spec.map e.toCommRingCatIso.hom
  have hw : g' ≫ g = Spec.map (CommRingCat.ofHom ρ) := by
    rw [← Spec.map_comp]
    congr 1
  let iso : pullback f g ≅ pullback f (Spec.map (CommRingCat.ofHom ρ)) :=
    (asIso (pullback.fst (pullback.snd f g) g')).symm ≪≫
      pullbackLeftPullbackSndIso f g g' ≪≫ pullback.congrHom rfl hw
  exact iso.hom.homeomorph.connectedSpace_iff.mp hc

private def globalFunctionsTensor {k K : Type u} [Field k] [Field K] [Algebra k K]
    {F : Scheme.{u}} (f : F ⟶ Spec (CommRingCat.of k)) [QuasiCompact f] [QuasiSeparated f]
    [Algebra k Γ(F, ⊤)] (hA : algebraMap k Γ(F, ⊤) = (globalBaseMap f).hom) :
    K ⊗[k] Γ(F, ⊤) ≃+*
      Γ(pullback f (Spec.map (CommRingCat.ofHom (algebraMap k K))), ⊤) := by
  let φ := CommRingCat.ofHom (algebraMap k K)
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have h := globalBaseMap_isPushout (IsPullback.of_hasPullback f (Spec.map φ))
  have h' := (CommRingCat.isPushout_tensorProduct k K Γ(F, ⊤)).flip
  have he : CommRingCat.ofHom (algebraMap k Γ(F, ⊤)) = globalBaseMap f :=
    CommRingCat.hom_ext hA
  rw [he] at h'
  exact (h'.isoIsPushout _ _ h).commRingCatIsoToRingEquiv

/-- Connectedness after an arbitrary extension of a field quotient of the base. -/
private theorem connected_field_extension (ff : formalFunctionsRingType.{u})
    {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}} (f : X ⟶ Spec A)
    [IsProper f] [IsIso (globalBaseMap f)] {k : Type u} [Field k]
    (ρ : A →+* k) (hρ : Function.Surjective ρ)
    (K : Type u) [Field K] [Algebra k K] :
    ConnectedSpace (pullback (pullback.snd f (Spec.map (CommRingCat.ofHom ρ)))
      (Spec.map (CommRingCat.ofHom (algebraMap k K))) : Scheme) := by
  let g := Spec.map (CommRingCat.ofHom ρ)
  let F := pullback f g
  let p := pullback.snd f g
  let gK := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let FK := pullback p gK
  let : Algebra k Γ(F, ⊤) := (globalBaseMap p).hom.toAlgebra
  let eK := globalFunctionsTensor (K := K) p
    (RingHom.algebraMap_toAlgebra ((globalBaseMap p).hom))
  let : ConnectedSpace F := connected_fibre_of_surjection ff f ρ hρ
  have : Surjective gK :=
    ⟨fun y => ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ y⟩⟩
  have hn : Nonempty FK :=
    (pullback.fst p gK).surjective.nonempty
  change ConnectedSpace FK
  refine connectedSpace_iff_clopen.mpr ⟨hn, fun s hs => ?_⟩
  apply indicator_eq_empty_or_univ FK hs
  let z := eK.symm (indicator FK hs)
  have hz : IsIdempotentElem z := (indicator_idempotent FK hs).map eK.symm
  obtain ⟨t, w, hw⟩ := exists_tensor_lift k K Γ(F, ⊤) z
  let L := IntermediateField.adjoin k (t : Set K)
  have hW : IsIdempotentElem w := by
    apply tensorInclusion_injective k K Γ(F, ⊤) L
    rw [map_mul, hw, hz.eq]
  obtain ⟨B, hB, φ, σ, hφ, hσ, hcomp⟩ := lift_generated_field ρ hρ t
  let gB := Spec.map (CommRingCat.ofHom φ)
  let fB := pullback.snd f gB
  let gσ := Spec.map (CommRingCat.ofHom σ)
  let gL := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let : Flat gB := Flat.SpecMap_iff.mpr hφ
  let : IsIso (globalBaseMap fB) :=
    (globalBaseMap_isPushout (IsPullback.of_hasPullback f gB)).isIso_inr_of_isIso
  let iso : pullback p gL ≅ pullback fB gσ :=
    pullbackLeftPullbackSndIso f g gL ≪≫
      pullback.congrHom rfl (by
        rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
          ← CommRingCat.ofHom_comp, hcomp]) ≪≫
      (pullbackLeftPullbackSndIso f gB gσ).symm
  let : ConnectedSpace (pullback p gL : Scheme) := iso.hom.homeomorph.connectedSpace_iff.mpr
    (connected_fibre_of_surjection ff fB σ hσ)
  let eL := globalFunctionsTensor (K := L) p
    (RingHom.algebraMap_toAlgebra ((globalBaseMap p).hom))
  have htriv := eq_zero_or_one_of_preconnected (hW.map eL)
  have hrew : eK z = indicator FK hs := eK.apply_symm_apply _
  have hi₀ := congrArg eK hw
  change eK (tensorInclusion k K Γ(F, ⊤) L w) = eK z at hi₀
  rcases htriv with h | h
  · have h' : w = 0 := eL.injective (h.trans (map_zero eL).symm)
    left
    simpa only [h', map_zero, hrew] using hi₀.symm
  · have h' : w = 1 := eL.injective (h.trans (map_one eL).symm)
    right
    calc
      indicator FK hs = eK (tensorInclusion k K Γ(F, ⊤) L w) := hrew.symm.trans hi₀.symm
      _ = eK (tensorInclusion k K Γ(F, ⊤) L 1)  :=
        congrArg (fun v => eK (tensorInclusion k K Γ(F, ⊤) L v)) h'
      _ = 1 := (congrArg eK (tensorInclusion k K Γ(F, ⊤) L).map_one').trans (map_one eK)

end GeometricFibres

open Specs.SchemeFoundations.ProperGeometricConnectedness (geometricallyConnectedType)

/-- Conditional geometric connectedness, using the degree-zero ring form of formal functions. -/
theorem geometricallyConnected_conditional.{v}
    (ff : formalFunctionsRingType.{v}) : geometricallyConnectedType.{v} := by
  intro X Y p _ _ hp
  refine (GeometricallyConnected.iff_geometricallyConnected_fiber p).mpr fun y => ⟨?_⟩
  intro K _ v Z a b h
  obtain ⟨φ, rfl⟩ := Spec.map_surjective v
  let : Algebra (Y.residueField y) K := φ.hom.toAlgebra
  let g := Y.fromSpecStalk y
  let r := Spec.map (Y.residue y)
  let q := pullback.snd p g
  let : IsIso (globalBaseMap q) := isIso_globalBaseMap_stalk p hp y
  have hc := connected_field_extension ff q (Y.residue y).hom IsLocalRing.residue_surjective K
  let e : Z ≅ pullback (pullback.snd q r) (Spec.map φ) :=
    h.isoPullback ≪≫
      pullbackLeftPullbackSndIso p (Y.fromSpecResidueField y) (Spec.map φ) ≪≫
      pullback.congrHom rfl (by
        change Spec.map φ ≫ (r ≫ g) = (Spec.map φ ≫ r) ≫ g
        rw [Category.assoc]) ≪≫
      (pullbackLeftPullbackSndIso p g (Spec.map φ ≫ r)).symm ≪≫
      (pullbackLeftPullbackSndIso q r (Spec.map φ)).symm
  exact e.hom.homeomorph.connectedSpace_iff.mpr hc

end SchemeFoundations.ProperGeometricConnectedness

universe v8_closure_3a56b1d272a47d76_u0
theorem _root_.«SchemeFoundations».«ProperGeometricConnectedness».«geometricallyConnected» : _root_.«Specs».«SchemeFoundations».«ProperGeometricConnectedness».«geometricallyConnectedType».{v8_closure_3a56b1d272a47d76_u0} :=
  @_root_.«SchemeFoundations».«ProperGeometricConnectedness».«geometricallyConnected_conditional».{v8_closure_3a56b1d272a47d76_u0} (@_root_.«SchemeFoundations».«FormalFunctions».«formalFunctionsRing».{v8_closure_3a56b1d272a47d76_u0})
