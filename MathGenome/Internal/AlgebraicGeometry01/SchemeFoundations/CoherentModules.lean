import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentModules
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ClosedSubschemes
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.QuasiCoherentAffineTest
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels
import Mathlib.Algebra.Module.End
import Mathlib.CategoryTheory.Adjunction.Mates
import Mathlib.CategoryTheory.Adjunction.Restrict
import Mathlib.RingTheory.TensorProduct.Finite
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.Abelian

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.CoherentModules

noncomputable section

set_option maxHeartbeats 600000
set_option linter.style.haveILetI false

open Specs.SchemeFoundations.CoherentModules (IsCoherentType HasFiniteAffineCover
  HasFiniteAffineSections IsAnnihilated)
open Specs.SchemeFoundations.AffineModuleOperations (sectionsOn chart)
open SheafOfModules (GeneratingSections LocalGeneratorsData Presentation QuasicoherentData free)

/-- Coherence of a module sheaf, using the local finite type and kernel conditions. -/
abbrev IsCoherent : IsCoherentType.{u} := @Specs.SchemeFoundations.CoherentModules.IsCoherent

private abbrev FiniteType {X : Scheme.{u}} (M : X.Modules) :=
  SheafOfModules.IsFiniteType (R := X.ringCatSheaf) M

set_option backward.isDefEq.respectTransparency false in
private theorem restrictRightAdjoint {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctor f).IsRightAdjoint := by
  let α : X.presheaf ⟶ f.opensFunctor.op ⋙ Y.presheaf :=
    { app U := (f.appIso U.unop).inv }
  let φ : X.ringCatSheaf ⟶
      (f.opensFunctor.sheafPushforwardContinuous RingCat _ _).obj Y.ringCatSheaf :=
    ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩
  change (SheafOfModules.pushforward.{u} (F := f.opensFunctor) φ).IsRightAdjoint
  have : (PresheafOfModules.pushforward.{u} (F := f.opensFunctor) φ.hom).IsRightAdjoint :=
    inferInstance
  infer_instance

private instance restrictFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    PreservesFiniteLimits (restrictFunctor f) := by
  letI := restrictRightAdjoint f
  infer_instance

attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

private instance restrictAdditive {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    (restrictFunctor f).Additive :=
  Functor.additive_of_preservesBinaryBiproducts _


set_option backward.isDefEq.respectTransparency false in
private def generatorsAlongOpen {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M : Y.Modules} (G : M.GeneratingSections) : (M.restrict f).GeneratingSections :=
  have : PreservesColimitsOfSize.{u, u} (restrictFunctor f) := inferInstance
  G.map (restrictFunctor.{u} f) (restrictUnitIso f).symm

set_option backward.isDefEq.respectTransparency false in
private def generatorsOnOpen {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (G : (M.over U).GeneratingSections) : (M.restrict U.ι).GeneratingSections :=
  (G.map (overEquiv U).functor (U.sheafOfModulesEquivOverUnit X.ringCatSheaf).symm).ofEpi
    ((overFunctorEquiv U).app M).hom

set_option backward.isDefEq.respectTransparency false in
private def generatorsOverOpen {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (G : (M.restrict U.ι).GeneratingSections) : (M.over U).GeneratingSections :=
  let E := overEquiv U
  (G.map E.inverse (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm).ofEpi
    ((overEquiv U).inverse.mapIso ((overFunctorEquiv U).app M).symm ≪≫
      ((overEquiv U).unitIso.app (M.over U)).symm).hom

set_option backward.isDefEq.respectTransparency false in
private theorem finiteType_iff_localGenerators {X : Scheme.{u}} (M : X.Modules) :
    FiniteType M ↔ ∃ (ι : Type u) (U : ι → X.Opens), IsOpenCover U ∧
      ∃ G : ∀ i, (M.restrict (U i).ι).GeneratingSections, ∀ i, Finite (G i).I := by
  constructor
  · intro h
    obtain ⟨G, hG⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData M
    exact ⟨G.I, G.X, (Opens.coversTop_iff _ _).mp G.coversTop, fun i =>
      generatorsOnOpen (G.generators i), fun i =>
      (hG.isFiniteType i).finite⟩
  · rintro ⟨ι, U, hU, G, hG⟩
    let q : SheafOfModules.LocalGeneratorsData.{u, u, u, u} (R := X.ringCatSheaf) M := {
      I := ι
      X := U
      coversTop := (Opens.coversTop_iff _ _).mpr hU
      generators i := generatorsOverOpen (G i) }
    constructor
    refine ⟨q, ?_⟩
    constructor
    intro i
    exact ⟨hG i⟩

private def restrictWithin {X : Scheme.{u}} {M : X.Modules} {U V : X.Opens}
    (h : U ≤ V) :
    (M.restrict V.ι).restrict (X.homOfLE h) ≅ M.restrict U.ι :=
  ((restrictFunctorComp (X.homOfLE h) V.ι).app M).symm ≪≫
    (restrictFunctorCongr (Scheme.homOfLE_ι X h)).app M

set_option backward.isDefEq.respectTransparency false in
private theorem finiteTildeGenerators {R : CommRingCat.{u}} (N : ModuleCat.{u} R)
    [Module.Finite R N] : ∃ G : (tilde N).GeneratingSections, Finite G.I := by
  obtain ⟨n, l, hl⟩ := Module.Finite.exists_fin' R N
  let e : (ULift.{u} (Fin n) →₀ R) ≃ₗ[R] (Fin n → R) :=
    (Finsupp.domLCongr Equiv.ulift) |>.trans <| Finsupp.linearEquivFunOnFinite R R (Fin n)
  let g := ModuleCat.ofHom (l.comp e.toLinearMap)
  haveI : Epi g := (ModuleCat.epi_iff_surjective _).mpr (hl.comp e.surjective)
  let p := (tildeFinsupp (R := R) (ULift.{u} (Fin n))).inv ≫ (tilde.functor R).map g
  refine ⟨⟨ULift.{u} (Fin n), (tilde N).freeHomEquiv p, ?_⟩, inferInstance⟩
  rw [Equiv.symm_apply_apply]
  exact epi_comp (tildeFinsupp (R := R) (ULift.{u} (Fin n))).inv ((tilde.functor R).map g)

set_option backward.isDefEq.respectTransparency false in
private theorem finiteSpecSectionsOfGenerators {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (G : M.GeneratingSections) [Finite G.I] :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  let g := (tilde.functor R).preimage
    ((tildeFinsupp (R := R) G.I).hom ≫ G.π ≫ inv M.fromTildeΓ)
  have hg : Epi ((tilde.functor R).map g) := by
    have : Epi G.π := G.epi
    rw [Functor.map_preimage]
    exact epi_comp _ _
  have hg' : Epi g := (tilde.functor R).epi_of_epi_map hg
  letI := Fintype.ofFinite G.I
  exact Module.Finite.of_surjective g.hom ((ModuleCat.epi_iff_surjective g).mp hg')

set_option backward.isDefEq.respectTransparency false in
private def restrictOverPreimage {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    (M : Y.Modules) (U : Y.Opens) :
    (M.restrict U.ι).restrict (f ∣_ U) ≅ (M.restrict f).restrict (f ⁻¹ᵁ U).ι :=
  ((restrictFunctorComp (f ∣_ U) U.ι).app M).symm ≪≫
    (restrictFunctorCongr (morphismRestrict_ι f U)).app M ≪≫
    (restrictFunctorComp (f ⁻¹ᵁ U).ι f).app M

set_option backward.isDefEq.respectTransparency false in
private theorem finiteType_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {M : Y.Modules} (h : FiniteType M) : FiniteType (M.restrict f) := by
  obtain ⟨I, U, hU, G, hG⟩ := (finiteType_iff_localGenerators M).mp h
  refine (finiteType_iff_localGenerators _).mpr
    ⟨I, fun i => f ⁻¹ᵁ U i, f.iSup_preimage_eq_top hU.iSup_eq_top, fun i =>
      (generatorsAlongOpen (f ∣_ U i) (G i)).ofEpi (restrictOverPreimage f M (U i)).hom,
      hG⟩

set_option backward.isDefEq.respectTransparency false in
private def presentationOverOpen {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}
    (P : (M.restrict U.ι).Presentation) : (M.over U).Presentation :=
  let E := overEquiv U
  (P.map E.inverse (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).symm).ofIsIso
    ((overEquiv U).inverse.mapIso ((overFunctorEquiv U).app M).symm ≪≫
      ((overEquiv U).unitIso.app (M.over U)).symm).hom

set_option backward.isDefEq.respectTransparency false in
/-- Refine local generators by local generators for their sheaf of relations. -/
private theorem coherent_isQuasicoherent {X : Scheme.{u}} {M : X.Modules}
    (h : IsCoherent M) : M.IsQuasicoherent := by
  obtain ⟨I, U, hU, G, hG⟩ := (finiteType_iff_localGenerators M).mp h.1
  have hK (i : I) : FiniteType (kernel (C := (U i).toScheme.Modules) (G i).π) := by
    letI := hG i
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (G i).I
    let q := (SheafOfModules.freeFunctor (R := (U i).toScheme.ringCatSheaf)).mapIso
      ((Equiv.ulift.trans e.symm : ULift.{u} (Fin n) ≃ (G i).I).toIso)
    let f := q.hom ≫ (G i).π
    let k := kernel.mapIso f (G i).π q (Iso.refl _) (by simp [f])
    obtain ⟨J, V, hV, H, hH⟩ := (finiteType_iff_localGenerators _).mp (h.2 (U i) n f)
    exact (finiteType_iff_localGenerators _).mpr ⟨J, V, hV, fun j =>
      (H j).ofEpi ((restrictFunctor (V j).ι).mapIso k).hom, hH⟩
  choose J V hV H hH using fun i => (finiteType_iff_localGenerators _).mp (hK i)
  let W (j : Sigma J) : X.Opens := (U j.1).ι ''ᵁ V j.1 j.2
  have hW : IsOpenCover W := by
    rw [IsOpenCover, iSup_sigma]
    refine Eq.trans (iSup_congr fun i => ?_) hU.iSup_eq_top
    change (⨆ j, (U i).ι ''ᵁ V i j) = _
    rw [← Scheme.Hom.image_iSup, (hV i).iSup_eq_top,
      Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  let P (j : Sigma J) : (M.restrict (W j).ι).Presentation := by
    let g := (V j.1 j.2).ι
    let E := restrictFunctor g
    have : PreservesColimitsOfSize.{u, u} E := by dsimp [E, g]; infer_instance
    have : E.PreservesZeroMorphisms := by dsimp [E]; infer_instance
    have : PreservesFiniteLimits E := by dsimp [E]; infer_instance
    let A := (G j.1).map E (restrictUnitIso g).symm
    have a := SheafOfModules.GeneratingSections.map_π_eq (G j.1) E (restrictUnitIso g).symm
    let q := SheafOfModules.mapFreeIso E (G j.1).I (restrictUnitIso g).symm
    let k := PreservesKernel.iso E (G j.1).π ≪≫
      kernel.mapIso (E.map (G j.1).π) A.π q.symm (Iso.refl _) (by
        change E.map (G j.1).π ≫ 𝟙 _ = q.inv ≫ _
        rw [Category.comp_id, show A.π = q.hom ≫ E.map (G j.1).π from a]
        simp)
    let Q : ((M.restrict (U j.1).ι).restrict g).Presentation :=
      ⟨A, (H j.1 j.2).ofEpi k.hom⟩
    let v := ((U j.1).ι.isoImage (V j.1 j.2)).inv
    have he : (v ≫ g) ≫ (U j.1).ι = (W j).ι := by
      rw [Category.assoc]
      exact Scheme.Hom.isoImage_inv_ι _ _
    let e := ((restrictFunctorComp v g).app (M.restrict (U j.1).ι)).symm ≪≫
      ((restrictFunctorComp (v ≫ g) (U j.1).ι).app M).symm ≪≫
      (restrictFunctorCongr he).app M
    exact (presentationRestrict v Q).ofIsIso e.hom
  let Q : SheafOfModules.QuasicoherentData.{u, u, u, u} (R := X.ringCatSheaf) M := {
    I := Sigma J
    X := W
    coversTop := (Opens.coversTop_iff X W).mpr hW
    presentation j := presentationOverOpen (P j) }
  exact Q.isQuasicoherent

set_option backward.isDefEq.respectTransparency false in
private theorem finiteAffineSectionsOfGenerators {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (G : M.GeneratingSections) [Finite G.I]
    {U : X.Opens} (hU : IsAffineOpen U) : Module.Finite Γ(X, U) ((sectionsOn X U).obj M) := by
  let G' := generatorsAlongOpen hU.fromSpec G
  have : Finite G'.I := inferInstanceAs (Finite G.I)
  obtain ⟨e, _⟩ := SchemeFoundations.AffineModuleOperations.chart_sections hU
  letI : Module.Finite Γ(X, U) ((chart hU ⋙ moduleSpecΓFunctor).obj M) :=
    finiteSpecSectionsOfGenerators _ G'
  exact Module.Finite.of_surjective (e.app M).hom.hom
    (ConcreteCategory.bijective_of_isIso (e.app M).hom).2

set_option backward.isDefEq.respectTransparency false in
private theorem finiteSpecSections {R : CommRingCat.{u}} (M : (Spec R).Modules)
    [M.IsQuasicoherent] (h : FiniteType M) :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  obtain ⟨I, U, hU, G, hG⟩ := (finiteType_iff_localGenerators M).mp h
  let T : Set R := {r | ∃ i, PrimeSpectrum.basicOpen r ≤ U i}
  have hT : Ideal.span T = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
    rw [eq_top_iff]
    intro x _
    obtain ⟨i, hi⟩ := hU.exists_mem x
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hr, hle⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hi (U i).isOpen
    exact Opens.mem_iSup.mpr ⟨r, Opens.mem_iSup.mpr ⟨⟨i, hle⟩, hr⟩⟩
  let b (t : T) := PrimeSpectrum.basicOpen t.val
  let f (t : T) := ((modulesSpecToSheaf.obj M).obj.map (b t).leTop.op).hom
  have hloc : IsLocalizing (modulesSpecToSheaf.obj M) :=
    (isIso_fromTildeΓ_iff_isLocalizing _).mp inferInstance
  have hF (t : T) : IsLocalizedModule.Away t.val (f t) := hloc t.val
  apply Module.Finite.of_localizationSpan' T hT (Mₚ := fun t => Γ(M, b t))
    (Rₚ := fun t => Γ(Spec R, b t)) f
  intro t
  obtain ⟨i, hi⟩ := t.prop
  let G' := (generatorsAlongOpen ((Spec R).homOfLE hi) (G i)).ofEpi (restrictWithin hi).hom
  letI : Finite G'.I := hG i
  let W : (Spec R).Opens := b t
  have hW : IsAffine W.toScheme := IsAffineOpen.Spec_basicOpen t.val
  have hfin := finiteAffineSectionsOfGenerators (M.restrict W.ι) G' (isAffineOpen_top W.toScheme)
  letI : Module.Finite Γ(W.toScheme, ⊤) Γ(M.restrict W.ι, ⊤) := hfin
  let e := M.restrictAppIso W.ι ⊤
  let l : Γ(M.restrict W.ι, ⊤) →ₛₗ[(W.ι.appIso ⊤).inv.hom] Γ(M, W.ι ''ᵁ ⊤) :=
    { toFun := e.hom
      map_add' := map_add e.hom.hom
      map_smul' := smul_restrictAppIso_hom_apply W.ι M ⊤ }
  have hh := Module.Finite.of_surjective l (ConcreteCategory.bijective_of_isIso e.hom).2
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
private theorem finiteAffineSections_of_finiteType {X : Scheme.{u}} (M : X.Modules)
    [M.IsQuasicoherent] (h : FiniteType M) {U : X.Opens} (hU : IsAffineOpen U) :
    Module.Finite Γ(X, U) ((sectionsOn X U).obj M) := by
  obtain ⟨e, _⟩ := SchemeFoundations.AffineModuleOperations.chart_sections hU
  letI : Module.Finite Γ(X, U) ((chart hU ⋙ moduleSpecΓFunctor).obj M) :=
    finiteSpecSections (M.restrict hU.fromSpec) (finiteType_restrict hU.fromSpec h)
  exact Module.Finite.of_surjective (e.app M).hom.hom
    (ConcreteCategory.bijective_of_isIso (e.app M).hom).2

private theorem finiteType_of_finite_affine_cover {X : Scheme.{u}} (M : X.Modules)
    (h : HasFiniteAffineCover M) : FiniteType M := by
  obtain ⟨I, U, hU, hAff, hFin⟩ := h
  have hG (i : I) : ∃ G : (M.restrict (U i).ι).GeneratingSections, Finite G.I := by
    obtain ⟨N, hN, ⟨e⟩⟩ := hFin i
    obtain ⟨G, hG⟩ := finiteTildeGenerators N
    let v := (hAff i).isoSpec.hom
    let q := ((restrictFunctorComp v (hAff i).fromSpec).app M).symm ≪≫
      (restrictFunctorCongr (hAff i).isoSpec_hom_fromSpec).app M
    let e' : (tilde N : SheafOfModules.{u} (Spec Γ(X, U i)).ringCatSheaf) ≅
        M.restrict (hAff i).fromSpec := e
    let q' : ((M.restrict (hAff i).fromSpec).restrict v :
        SheafOfModules.{u} (U i).toScheme.ringCatSheaf) ≅ M.restrict (U i).ι := q
    exact ⟨(generatorsAlongOpen v (GeneratingSections.equivOfIso e' G)) |> GeneratingSections.equivOfIso q', hG⟩
  choose G hG using hG
  exact (finiteType_iff_localGenerators M).mpr ⟨I, U, hU, G, hG⟩

set_option backward.isDefEq.respectTransparency false in
private theorem affineSections_iff_cover {X : Scheme.{u}} (M : X.Modules) :
    HasFiniteAffineSections M ↔ HasFiniteAffineCover M := by
  constructor
  · intro h
    refine ⟨X.affineOpens, Subtype.val, iSup_affineOpens_eq_top X, Subtype.property, fun U => ?_⟩
    obtain ⟨he, hf⟩ := h U.val U.property
    let F := M.restrict U.property.fromSpec
    obtain ⟨e, _⟩ := SchemeFoundations.AffineModuleOperations.chart_sections U.property
    letI : Module.Finite Γ(X, U.val) ((sectionsOn X U.val).obj M) := hf
    refine ⟨(chart U.property ⋙ moduleSpecΓFunctor).obj M, ?_, ⟨asIso F.fromTildeΓ⟩⟩
    exact Module.Finite.of_surjective (e.app M).inv.hom
      (ConcreteCategory.bijective_of_isIso (e.app M).inv).2
  · intro h
    have hM := finiteType_of_finite_affine_cover M h
    obtain ⟨I, U, hU, hAff, hFin⟩ := h
    have hQC : M.IsQuasicoherent :=
      (SchemeFoundations.QuasiCoherentAffineTest.module_affine_test X M).1.mpr
        ⟨I, U, hU, hAff, fun i =>
          let ⟨N, _, e⟩ := hFin i
          ⟨N, e⟩⟩
    exact fun U hU => ⟨inferInstance, finiteAffineSections_of_finiteType M hM hU⟩

private theorem finiteType_of_finite_affine_sections {X : Scheme.{u}} (M : X.Modules)
    (h : HasFiniteAffineSections M) : FiniteType M :=
  finiteType_of_finite_affine_cover M ((affineSections_iff_cover M).mp h)

set_option backward.isDefEq.respectTransparency false in
private theorem finiteType_of_globalGenerators {X : Scheme.{u}} {M : X.Modules}
    (G : M.GeneratingSections) [Finite G.I] : FiniteType M := by
  let q := G.localGeneratorsData
  constructor
  refine ⟨q, ?_⟩
  constructor
  intro i
  exact ⟨inferInstanceAs (Finite G.I)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finiteSectionsFromSpec {X : Scheme.{u}} (M : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U) :
    Module.Finite Γ(X, U) ((moduleSpecΓFunctor (R := Γ(X, U))).obj (M.restrict hU.fromSpec)) ↔
      Module.Finite Γ(X, U) ((sectionsOn X U).obj M) := by
  obtain ⟨e, _⟩ := SchemeFoundations.AffineModuleOperations.chart_sections hU
  exact ⟨fun h => by
    letI : Module.Finite Γ(X, U) ((chart hU ⋙ moduleSpecΓFunctor).obj M) := h
    exact Module.Finite.of_surjective (e.app M).hom.hom
      (ConcreteCategory.bijective_of_isIso (e.app M).hom).2,
    fun h => by
      letI : Module.Finite Γ(X, U) ((sectionsOn X U).obj M) := h
      exact Module.Finite.of_surjective (e.app M).inv.hom
        (ConcreteCategory.bijective_of_isIso (e.app M).inv).2⟩

private theorem finiteOfFiniteTilde {R : CommRingCat.{u}} {N : ModuleCat.{u} R}
    {M : (Spec R).Modules} (e : tilde N ≅ M) [Module.Finite R N] :
    Module.Finite R ((moduleSpecΓFunctor (R := R)).obj M) := by
  let q := tilde.isoTop N ≪≫ moduleSpecΓFunctor.mapIso e
  exact Module.Finite.of_surjective q.hom.hom (ConcreteCategory.bijective_of_isIso q.hom).2

set_option backward.isDefEq.respectTransparency false in
private theorem affine_kernels_cokernels {X : Scheme.{u}} [IsLocallyNoetherian X]
    {M N : X.Modules} (f : M ⟶ N) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (hM : ∀ (U : X.Opens), IsAffineOpen U → Module.Finite Γ(X, U) ((sectionsOn X U).obj M))
    (hN : ∀ (U : X.Opens), IsAffineOpen U → Module.Finite Γ(X, U) ((sectionsOn X U).obj N)) :
    HasFiniteAffineSections (kernel f) ∧ HasFiniteAffineSections (cokernel f) := by
  have h (U : X.Opens) (hU : IsAffineOpen U) :
      (IsIso ((kernel f).restrict hU.fromSpec).fromTildeΓ ∧
        Module.Finite Γ(X, U) ((sectionsOn X U).obj (kernel f))) ∧
      (IsIso ((cokernel f).restrict hU.fromSpec).fromTildeΓ ∧
        Module.Finite Γ(X, U) ((sectionsOn X U).obj (cokernel f))) := by
    let R := Γ(X, U)
    let F := chart hU
    let T := tilde.functor R
    let A := moduleSpecΓFunctor.obj (F.obj M)
    let B := moduleSpecΓFunctor.obj (F.obj N)
    let g : A ⟶ B := moduleSpecΓFunctor.map (F.map f)
    let eM := asIso (F.obj M).fromTildeΓ
    let eN := asIso (F.obj N).fromTildeΓ
    have he : T.map g ≫ eN.hom = eM.hom ≫ F.map f :=
      (tilde.adjunction (R := R)).counit.naturality (F.map f)
    obtain ⟨_, _, _, _, _, _, hl, hc⟩ := SchemeFoundations.AffineModuleOperations.affine_exact R
    have : PreservesFiniteLimits T := by
      change PreservesFiniteLimits ((tildeEquiv (R := R)).functor ⋙
        Specs.SchemeFoundations.AffineModuleOperations.inclusion R)
      letI := hl
      infer_instance
    let eK : tilde (kernel g) ≅ F.obj (kernel f) :=
      PreservesKernel.iso T g ≪≫ kernel.mapIso (T.map g) (F.map f) eM eN he ≪≫
        (PreservesKernel.iso F f).symm
    let eC : tilde (cokernel g) ≅ F.obj (cokernel f) :=
      PreservesCokernel.iso T g ≪≫ cokernel.mapIso (T.map g) (F.map f) eM eN he ≪≫
        (PreservesCokernel.iso F f).symm
    letI : IsNoetherianRing R := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    letI : Module.Finite R A := (finiteSectionsFromSpec M hU).mpr (hM U hU)
    letI : Module.Finite R B := (finiteSectionsFromSpec N hU).mpr (hN U hU)
    letI : _root_.IsNoetherian R (kernel (C := ModuleCat.{u} R) g) :=
      isNoetherian_of_injective (kernel.ι g).hom
        ((ModuleCat.mono_iff_injective _).mp inferInstance)
    letI : Module.Finite R (cokernel (C := ModuleCat.{u} R) g) := Module.Finite.of_surjective (cokernel.π g).hom
      ((ModuleCat.epi_iff_surjective _).mp inferInstance)
    exact ⟨⟨isIso_fromTildeΓ_iff.mpr ⟨_, ⟨eK⟩⟩,
      (finiteSectionsFromSpec _ hU).mp (finiteOfFiniteTilde eK)⟩,
      ⟨isIso_fromTildeΓ_iff.mpr ⟨_, ⟨eC⟩⟩,
      (finiteSectionsFromSpec _ hU).mp (finiteOfFiniteTilde eC)⟩⟩
  exact ⟨fun U hU => (h U hU).1, fun U hU => (h U hU).2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem free_finiteType_quasicoherent {X : Scheme.{u}}
    (I : Type u) [Finite I] :
    let F : X.Modules := free (R := X.ringCatSheaf) I
    FiniteType F ∧ F.IsQuasicoherent := by
  let F := free (R := X.ringCatSheaf) I
  let G : F.GeneratingSections :=
    ⟨I, F.freeHomEquiv (𝟙 F), by rw [Equiv.symm_apply_apply]; infer_instance⟩
  have hF : FiniteType (F : X.Modules) := finiteType_of_globalGenerators G
  have hFQC : F.IsQuasicoherent := by
    letI : IsIso G.π := by
      change IsIso (F.freeHomEquiv.symm (F.freeHomEquiv (𝟙 F)))
      rw [Equiv.symm_apply_apply]
      infer_instance
    let H : (kernel G.π).GeneratingSections :=
      ⟨PEmpty, PEmpty.elim, (isZero_kernel_of_mono G.π).epi _⟩
    exact (show F.Presentation from ⟨G, H⟩).isQuasicoherent
  exact ⟨hF, hFQC⟩

set_option backward.isDefEq.respectTransparency false in
private theorem coherent_of_finite_affine_sections {X : Scheme.{u}} [IsLocallyNoetherian X]
    (M : X.Modules) (h : HasFiniteAffineSections M) : IsCoherent M := by
  have hM := finiteType_of_finite_affine_sections M h
  have hQC : M.IsQuasicoherent :=
    (SchemeFoundations.QuasiCoherentAffineTest.module_affine_test X M).2.mpr fun U hU => (h U hU).1
  refine ⟨hM, fun U n f => ?_⟩
  obtain ⟨hF, hFQC⟩ := free_finiteType_quasicoherent (X := U.toScheme) (ULift.{u} (Fin n))
  have hN : FiniteType (M.restrict U.ι) := finiteType_restrict U.ι hM
  have hNQC : (M.restrict U.ι).IsQuasicoherent := inferInstance
  exact finiteType_of_finite_affine_sections _
    ((affine_kernels_cokernels f (fun _ hV => finiteAffineSections_of_finiteType _ hF hV)
      (fun _ hV => finiteAffineSections_of_finiteType _ hN hV)).1)

theorem coherent_iff_finite_affine_sections :
    Specs.SchemeFoundations.CoherentModules.coherent_iff_finite_affine_sections.{u} := by
  intro X _ M
  refine ⟨fun h U hU => ?_, coherent_of_finite_affine_sections M⟩
  have := coherent_isQuasicoherent h
  exact ⟨inferInstance, finiteAffineSections_of_finiteType M h.1 hU⟩

theorem coherent_iff_finite_affine_cover :
    Specs.SchemeFoundations.CoherentModules.coherent_iff_finite_affine_cover.{u} := by
  intro X _ M
  exact (coherent_iff_finite_affine_sections X M).trans (affineSections_iff_cover M)

set_option backward.isDefEq.respectTransparency false in
theorem coherent_structure_sheaf :
    Specs.SchemeFoundations.CoherentModules.coherent_structure_sheaf.{u} := by
  intro X _
  apply (coherent_iff_finite_affine_sections X _).mpr
  intro U hU
  let e := tildeSelf (R := Γ(X, U)) ≪≫ (restrictUnitIso hU.fromSpec).symm
  exact ⟨isIso_fromTildeΓ_iff.mpr ⟨_, ⟨e⟩⟩, (finiteSectionsFromSpec _ hU).mp (finiteOfFiniteTilde e)⟩

theorem coherent_kernel_cokernel :
    Specs.SchemeFoundations.CoherentModules.coherent_kernel_cokernel.{u} := by
  intro X _ M N f hM hN
  have := coherent_isQuasicoherent hM
  have := coherent_isQuasicoherent hN
  obtain ⟨hK, hC⟩ := affine_kernels_cokernels f
    (fun U hU => ((coherent_iff_finite_affine_sections X M).mp hM U hU).2)
    (fun U hU => ((coherent_iff_finite_affine_sections X N).mp hN U hU).2)
  exact ⟨coherent_of_finite_affine_sections _ hK, coherent_of_finite_affine_sections _ hC⟩

private abbrev underlying (X : Scheme.{u}) : X.Modules ⥤ TopCat.Sheaf Ab X :=
  SheafOfModules.toSheaf.{u} X.ringCatSheaf

private instance underlyingFiniteColimits (X : Scheme.{u}) :
    PreservesFiniteColimits (underlying X) where
  preservesFiniteColimits J _ _ := by
    constructor
    intro D
    let R := X.ringCatSheaf
    let F := SheafOfModules.forget.{u} R
    let L := PresheafOfModules.sheafification.{u} (𝟙 R.obj)
    let c := (PresheafOfModules.sheafificationAdjunction.{u} (𝟙 R.obj)).counit
    have hc : IsIso c := NatIso.isIso_of_isIso_app c
    have : PreservesColimitsOfShape J (L ⋙ underlying X) := by
      change PreservesColimitsOfShape J
        (PresheafOfModules.toPresheaf R.obj ⋙ presheafToSheaf _ Ab)
      infer_instance
    have h : PreservesColimit ((D ⋙ F) ⋙ L) (underlying X) :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit (D ⋙ F)))
        (show IsColimit ((underlying X).mapCocone _) from
          isColimitOfPreserves (L ⋙ underlying X) (colimit.isColimit (D ⋙ F)))
    let e : (D ⋙ F) ⋙ L ≅ D := Functor.associator D F L ≪≫
      Functor.isoWhiskerLeft D (@asIso _ _ _ _ c hc) ≪≫ D.rightUnitor
    exact @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ (underlying X) e h

set_option backward.isDefEq.respectTransparency false in
private theorem epi_locallySurjective {X : Scheme.{u}} {M N : X.Modules}
    (g : M ⟶ N) [Epi g] :
    TopCat.Presheaf.IsLocallySurjective ((underlying X).map g).hom := by
  have := (underlying X).map_epi g
  exact (TopCat.Sheaf.isLocallySurjective_iff_epi _).mpr this

set_option backward.isDefEq.respectTransparency false in
private theorem closed_pushforward_epi {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    {M N : Z.Modules} (g : M ⟶ N) [Epi g] :
    Epi ((pushforward i).map g) := by
  let φ := (underlying X).map ((pushforward i).map g)
  have hφ : Epi φ := by
    apply (TopCat.Sheaf.isLocallySurjective_iff_epi φ).mp
    rw [TopCat.Presheaf.isLocallySurjective_iff]
    intro U s x hx
    by_cases h : x ∈ Set.range i
    · obtain ⟨z, rfl⟩ := h
      obtain ⟨V, hV, ⟨t, ht⟩, hz⟩ :=
        (TopCat.Presheaf.isLocallySurjective_iff _).mp (epi_locallySurjective g)
          (i ⁻¹ᵁ U) s z hx
      obtain ⟨W, hW, hp⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp V.isOpen
      let W' : X.Opens := ⟨W, hW⟩
      have e : i ⁻¹ᵁ (W' ⊓ U) = V := by
        ext y
        constructor
        · intro hy
          have h' : y ∈ i ⁻¹' W := hy.1
          simpa only [hp] using h'
        · intro hy
          exact ⟨show y ∈ i ⁻¹' W by simpa only [hp] using hy, hV hy⟩
      refine ⟨W' ⊓ U, inf_le_right, ⟨M.presheaf.map (eqToHom e).op t, ?_⟩,
        ⟨show z ∈ i ⁻¹' W by rw [hp]; exact hz, hx⟩⟩
      let φ' := ((underlying Z).map g).hom
      have hn := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
        (φ'.naturality (eqToHom e).op).symm) t
      change φ'.app (op (i ⁻¹ᵁ (W' ⊓ U))) (M.presheaf.map (eqToHom e).op t) =
        N.presheaf.map (homOfLE (show i ⁻¹ᵁ (W' ⊓ U) ≤ i ⁻¹ᵁ U from fun _ h => h.2)).op s
      change N.presheaf.map (eqToHom e).op (φ'.app (op V) t) =
        φ'.app (op (i ⁻¹ᵁ (W' ⊓ U))) (M.presheaf.map (eqToHom e).op t) at hn
      rw [← hn]
      change φ'.app (op V) t = N.presheaf.map (homOfLE hV).op s at ht
      rw [ht, ← N.presheaf.map_comp_apply]
      rfl
    · let W : X.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
      refine ⟨U ⊓ W, inf_le_left, ⟨0, ?_⟩, ⟨hx, h⟩⟩
      have e : i ⁻¹ᵁ (U ⊓ W) = ⊥ := by
        ext z
        exact ⟨fun hz => hz.2 ⟨z, rfl⟩, False.elim⟩
      have h₀ : Subsingleton (Γ(N, i ⁻¹ᵁ (U ⊓ W))) := by
        rw [e]
        exact AddCommGrpCat.isZero_iff_subsingleton.1
          ((isZero_zero AddCommGrpCat).of_iso
            (((underlying Z).obj N).isTerminalOfEmpty.uniqueUpToIso
              (HasZeroObject.zeroIsTerminal (C := AddCommGrpCat))))
      exact @Subsingleton.elim _ h₀ _ _
  constructor
  intro T f h hf
  have : (underlying X).Faithful :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).Faithful
  apply (underlying X).map_injective
  apply (cancel_epi φ).mp
  simpa only [φ, ← Functor.map_comp] using (underlying X).congr_map hf

theorem closed_pushforward_exact :
    Specs.SchemeFoundations.CoherentModules.closed_pushforward_exact.{u} := by
  intro Z X i _ _
  let F := pushforward i
  refine ⟨inferInstance, (F.preservesFiniteColimits_iff_forall_exact_map_and_epi).mpr ?_⟩
  intro S hS
  have := hS.epi_g
  exact ⟨(F.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp inferInstance S hS).1,
    closed_pushforward_epi i S.g⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finite_restrictScalars {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Surjective φ) (N : ModuleCat.{u} B) [Module.Finite B N] :
    Module.Finite A ((ModuleCat.restrictScalars φ.hom).obj N) := by
  letI : Algebra A B := φ.hom.toAlgebra
  letI : Module.Finite A B := RingHom.Finite.of_surjective φ.hom hφ
  let M := (ModuleCat.restrictScalars φ.hom).obj N
  letI : Module B M := inferInstanceAs (Module B N)
  letI : Module.Finite B M := inferInstanceAs (Module.Finite B N)
  letI : IsScalarTower A B M := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact Module.Finite.trans B M

set_option backward.isDefEq.respectTransparency false in
theorem closed_pushforward_coherent :
    Specs.SchemeFoundations.CoherentModules.closed_pushforward_coherent.{u} := by
  intro Z X i _ _ M hM
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  apply coherent_of_finite_affine_sections
  intro U hU
  let V := i ⁻¹ᵁ U
  let hV := hU.preimage i
  have hqc := coherent_isQuasicoherent hM
  let Q : (SheafOfModules.isQuasicoherent Z.ringCatSheaf).FullSubcategory := ⟨M, hqc⟩
  obtain ⟨p, _⟩ := (SchemeFoundations.AffineModuleOperations.affine_chart_formulas i hU).2
  let N := (ModuleCat.restrictScalars (i.app U).hom).obj ((sectionsOn Z V).obj M)
  let e : tilde N ≅ ((pushforward i).obj M).restrict hU.fromSpec := (p.app Q).symm
  letI : Module.Finite Γ(Z, V) ((sectionsOn Z V).obj M) :=
    ((coherent_iff_finite_affine_sections Z M).mp hM V hV).2
  letI : Module.Finite Γ(X, U) N :=
    finite_restrictScalars (i.app U) (i.app_surjective U hU) ((sectionsOn Z V).obj M)
  exact ⟨isIso_fromTildeΓ_iff.mpr ⟨N, ⟨e⟩⟩, (finiteSectionsFromSpec _ hU).mp (finiteOfFiniteTilde e)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem closed_pushforward_annihilated {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : Z.Modules) : IsAnnihilated i.ker ((pushforward i).obj M) := by
  intro U a ha s
  have e := (SchemeFoundations.ClosedSubschemes.structure_sheaf_quotient i).1 U
  have ha' : i.app U a = 0 := by
    rw [← e] at ha
    exact ha
  change i.app U a • (show Γ(M, i ⁻¹ᵁ U) from s) = (0 : Γ(M, i ⁻¹ᵁ U))
  rw [ha', zero_smul]

open private pullbackComparison pushforwardComparison chart_isPullback
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineModuleOperations

set_option backward.isDefEq.respectTransparency false in
private theorem full_restrictScalars {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Surjective φ) : (ModuleCat.restrictScalars.{u} φ.hom).Full where
  map_surjective := by
    intro M N f
    let g : M ⟶ N := ModuleCat.ofHom {
      toFun := f
      map_add' := map_add f.hom
      map_smul' := fun b x => by
        obtain ⟨a, rfl⟩ := hφ b
        exact f.hom.map_smul a x }
    exact ⟨g, by ext x; rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem affine_counit_isIso {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Surjective φ) (M : (Spec B).Modules) [M.IsQuasicoherent] :
    IsIso ((pullbackPushforwardAdjunction (Spec.map φ)).counit.app M) := by
  let p := pullbackComparison φ
  let q := pushforwardComparison φ
  let adj := pullbackPushforwardAdjunction (Spec.map φ)
  let a := adj.restrictFullyFaithful (Functor.FullyFaithful.ofFullyFaithful (tilde.functor A))
    (Functor.FullyFaithful.ofFullyFaithful (tilde.functor B)) p q
  have : (ModuleCat.restrictScalars.{u} φ.hom).Full := full_restrictScalars φ hφ
  let N := (moduleSpecΓFunctor (R := B)).obj M
  have : IsIso (a.counit.app N) := inferInstance
  have hh := adj.map_restrictFullyFaithful_counit_app
    (Functor.FullyFaithful.ofFullyFaithful (tilde.functor A))
    (Functor.FullyFaithful.ofFullyFaithful (tilde.functor B)) p q N
  have : IsIso _ := (tilde.functor B).map_isIso (a.counit.app N)
  have h' : IsIso (adj.counit.app (tilde N)) := by
    have he : IsIso (p.inv.app _ ≫ (Scheme.Modules.pullback (Spec.map φ)).map (q.inv.app N) ≫
        adj.counit.app (tilde N)) := hh ▸ inferInstance
    let k := p.inv.app _ ≫ (Scheme.Modules.pullback (Spec.map φ)).map (q.inv.app N)
    have : IsIso k := inferInstanceAs (IsIso (p.inv.app _ ≫
      (Scheme.Modules.pullback (Spec.map φ)).map (q.inv.app N)))
    have : IsIso (k ≫ adj.counit.app (tilde N)) := by
      simpa only [k, Category.assoc] using he
    exact IsIso.of_isIso_comp_left k _
  have hM : IsIso M.fromTildeΓ := inferInstance
  have h := adj.counit.naturality M.fromTildeΓ
  change (pushforward (Spec.map φ) ⋙ Scheme.Modules.pullback (Spec.map φ)).map
      M.fromTildeΓ ≫ adj.counit.app M = adj.counit.app (tilde N) ≫ M.fromTildeΓ at h
  exact IsIso.of_isIso_fac_left h

set_option backward.isDefEq.respectTransparency false in
private theorem affine_unit_isIso_of_image {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : Function.Surjective φ) {M : (Spec A).Modules} {N : (Spec B).Modules}
    [N.IsQuasicoherent] (e : (pushforward (Spec.map φ)).obj N ≅ M) :
    IsIso ((pullbackPushforwardAdjunction (Spec.map φ)).unit.app M) := by
  let adj := pullbackPushforwardAdjunction (Spec.map φ)
  have : IsIso (adj.counit.app N) := affine_counit_isIso φ hφ N
  have hw := adj.right_triangle_components N
  have : IsIso (adj.unit.app ((pushforward (Spec.map φ)).obj N)) :=
    IsIso.of_isIso_fac_right hw
  exact IsIso.of_isIso_fac_left (adj.unit.naturality e.hom)

section OpenBaseChange

variable {V Z S X : Scheme.{u}} {j : V ⟶ S} {v : V ⟶ Z} {p : S ⟶ X} {i : Z ⟶ X}

private def pullbackSquare (w : j ≫ p = v ≫ i) :
    Scheme.Modules.pullback p ⋙ Scheme.Modules.pullback j ≅ Scheme.Modules.pullback i ⋙ Scheme.Modules.pullback v :=
  pullbackComp j p ≪≫ pullbackCongr w ≪≫ (pullbackComp v i).symm

/-- The mate of the pullback comparison for the square. -/
private def pushforwardSquare (w : j ≫ p = v ≫ i) :
    pushforward i ⋙ Scheme.Modules.pullback p ⟶ Scheme.Modules.pullback v ⋙ pushforward j :=
  mateEquiv (pullbackPushforwardAdjunction i) (pullbackPushforwardAdjunction j) (pullbackSquare w).hom

set_option backward.isDefEq.respectTransparency false in
private theorem open_unit_app_isIso {p : S ⟶ X} [IsOpenImmersion p]
    (F : X.Modules) (W : S.Opens) :
    IsIso (((pullbackPushforwardAdjunction p).unit.app F).app (p ''ᵁ W)) := by
  let U := p ''ᵁ W
  have e : p ''ᵁ (p ⁻¹ᵁ U) = U := congrArg (p ''ᵁ ·) (p.preimage_image_eq W)
  have h : IsIso (((restrictAdjunction p).unit.app F).app U) := by
    rw [restrictAdjunction_unit_app_app]
    rw [show homOfLE (p.image_preimage_le U) = (eqToIso e).hom from Subsingleton.elim _ _]
    infer_instance
  let a := restrictAdjunction p
  let b := pullbackPushforwardAdjunction p
  have h' := congrArg (fun f => Scheme.Modules.Hom.app f U)
    (Adjunction.unit_leftAdjointUniq_hom_app a b F)
  change (a.unit.app F).app U ≫ ((pushforward p).map
    ((restrictFunctorIsoPullback p).hom.app F)).app U = _ at h'
  rw [← h']
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem pushforwardSquare_isIso [IsOpenImmersion p] [IsOpenImmersion v]
    (sq : IsPullback j v p i) (N : Z.Modules) : IsIso ((pushforwardSquare sq.w).app N) := by
  let a := pullbackPushforwardAdjunction p
  let b := pullbackPushforwardAdjunction v
  let β := pushforwardSquare sq.w
  let d := (mateEquiv b a) β
  have hd : IsIso d := by
    change IsIso ((mateEquiv b a) ((mateEquiv (pullbackPushforwardAdjunction i)
      (pullbackPushforwardAdjunction j)) (pullbackSquare sq.w).hom))
    rw [iterated_mateEquiv_conjugateEquiv]
    infer_instance
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro W
  let U := p ''ᵁ W
  let F := (pushforward i).obj N
  have h' := congrArg (fun f => Scheme.Modules.Hom.app f U) (unit_mateEquiv b a β N)
  change (b.unit.app N).app (i ⁻¹ᵁ U) ≫ (d.app ((Scheme.Modules.pullback v).obj N)).app U =
    (a.unit.app F).app U ≫ (β.app N).app (p ⁻¹ᵁ U) at h'
  have hU : v ''ᵁ (j ⁻¹ᵁ W) = i ⁻¹ᵁ U :=
    IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback sq W
  have : IsIso ((b.unit.app N).app (i ⁻¹ᵁ U)) := by
    rw [← hU]
    exact open_unit_app_isIso N _
  have : IsIso ((a.unit.app F).app U) := open_unit_app_isIso F W
  have : IsIso ((a.unit.app F).app U ≫ (β.app N).app (p ⁻¹ᵁ U)) := h' ▸ inferInstance
  have t : IsIso ((β.app N).app (p ⁻¹ᵁ U)) :=
    IsIso.of_isIso_comp_left ((a.unit.app F).app U) ((β.app N).app (p ⁻¹ᵁ U))
  exact (p.preimage_image_eq W) ▸ t

set_option backward.isDefEq.respectTransparency false in
private theorem local_counit_isIso [IsOpenImmersion p] [IsOpenImmersion v]
    (sq : IsPullback j v p i) (N : Z.Modules)
    (h : IsIso ((pullbackPushforwardAdjunction j).counit.app ((Scheme.Modules.pullback v).obj N))) :
    IsIso ((Scheme.Modules.pullback v).map ((pullbackPushforwardAdjunction i).counit.app N)) := by
  have := pushforwardSquare_isIso sq N
  have hw := mateEquiv_counit (pullbackPushforwardAdjunction i)
      (pullbackPushforwardAdjunction j) (pullbackSquare sq.w).hom N
  change (Scheme.Modules.pullback j).map ((pushforwardSquare sq.w).app N) ≫
      (pullbackPushforwardAdjunction j).counit.app ((Scheme.Modules.pullback v).obj N) =
    (pullbackSquare sq.w).hom.app _ ≫
      (Scheme.Modules.pullback v).map ((pullbackPushforwardAdjunction i).counit.app N) at hw
  have : IsIso ((pullbackSquare sq.w).hom.app _ ≫
      (Scheme.Modules.pullback v).map ((pullbackPushforwardAdjunction i).counit.app N)) := hw ▸ inferInstance
  exact IsIso.of_isIso_comp_left ((pullbackSquare sq.w).hom.app ((pushforward i).obj N))
    ((Scheme.Modules.pullback v).map ((pullbackPushforwardAdjunction i).counit.app N))

set_option backward.isDefEq.respectTransparency false in
private theorem local_unit_isIso [IsOpenImmersion p] [IsOpenImmersion v]
    (sq : IsPullback j v p i) (M : X.Modules)
    (h : IsIso ((pullbackPushforwardAdjunction j).unit.app ((Scheme.Modules.pullback p).obj M))) :
    IsIso ((Scheme.Modules.pullback p).map ((pullbackPushforwardAdjunction i).unit.app M)) := by
  have := pushforwardSquare_isIso sq ((Scheme.Modules.pullback i).obj M)
  have hw := unit_mateEquiv (pullbackPushforwardAdjunction i)
    (pullbackPushforwardAdjunction j) (pullbackSquare sq.w).hom M
  change (Scheme.Modules.pullback p).map ((pullbackPushforwardAdjunction i).unit.app M) ≫
      (pushforwardSquare sq.w).app ((Scheme.Modules.pullback i).obj M) =
    (pullbackPushforwardAdjunction j).unit.app ((Scheme.Modules.pullback p).obj M) ≫
      (pushforward j).map ((pullbackSquare sq.w).hom.app M) at hw
  have : IsIso ((Scheme.Modules.pullback p).map ((pullbackPushforwardAdjunction i).unit.app M) ≫
      (pushforwardSquare sq.w).app ((Scheme.Modules.pullback i).obj M)) := hw.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right
    ((Scheme.Modules.pullback p).map ((pullbackPushforwardAdjunction i).unit.app M))
    ((pushforwardSquare sq.w).app ((Scheme.Modules.pullback i).obj M))

end OpenBaseChange

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_of_affineRestrictions {X : Scheme.{u}} {M N : X.Modules}
    {ι : Type u} {U : ι → X.Opens} (hU : Opens.IsBasis (Set.range U)) (f : M ⟶ N)
    (h : ∀ i, ∃ (Y : Scheme.{u}) (g : Y ⟶ X) (_ : IsOpenImmersion g),
      g.opensRange = U i ∧ IsIso ((Scheme.Modules.pullback g).map f)) : IsIso f := by
  have : (underlying X).ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.toSheaf.{u} X.ringCatSheaf).ReflectsIsomorphisms
  apply (isIso_iff_of_reflects_iso f (underlying X)).mp
  refine TopCat.Sheaf.isIso_iff_isIso_basis (φ := (underlying X).map f) hU ?_
  intro i
  obtain ⟨Y, g, _, e, hg⟩ := h i
  have hr : IsIso ((restrictFunctor g).map f) :=
    IsIso.of_isIso_fac_right ((restrictFunctorIsoPullback g).hom.naturality f)
  have hg' : IsIso (f.app (g ''ᵁ ⊤)) := inferInstanceAs
    (IsIso (((restrictFunctor g).map f).app ⊤))
  rw [g.image_top_eq_opensRange, e] at hg'
  exact hg'

set_option backward.isDefEq.respectTransparency false in
private theorem closed_counit_isIso {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (M : Z.Modules) [M.IsQuasicoherent] :
    IsIso ((pullbackPushforwardAdjunction i).counit.app M) := by
  let U : X.affineOpens → Z.Opens := fun W => i ⁻¹ᵁ W.val
  have hU : Opens.IsBasis (Set.range U) := by
    convert X.isBasis_affineOpens.of_isInducing i.isClosedEmbedding.isInducing using 1
    ext W
    change (∃ j : X.affineOpens, i ⁻¹ᵁ j.val = W) ↔
      ∃ J ∈ X.affineOpens, i ⁻¹ᵁ J = W
    exact ⟨fun ⟨j, h⟩ => ⟨j, j.property, h⟩, fun ⟨J, hJ, h⟩ => ⟨⟨J, hJ⟩, h⟩⟩
  refine isIso_of_affineRestrictions (U := U) hU _ (fun W => ?_)
  let hV := W.property.preimage i
  let sq := chart_isPullback i W.property
  have : ((Scheme.Modules.pullback hV.fromSpec).obj M).IsQuasicoherent := by
    let S := Spec Γ(Z, i ⁻¹ᵁ W.val)
    exact (SheafOfModules.isQuasicoherent S.ringCatSheaf).prop_of_iso
      ((restrictFunctorIsoPullback hV.fromSpec).app M) inferInstance
  exact ⟨_, hV.fromSpec, inferInstance, hV.opensRange_fromSpec,
    local_counit_isIso sq M (affine_counit_isIso (i.app W.val)
      (i.app_surjective W.val W.property) _)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem closed_affine_image {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (F : X.Modules) [F.IsQuasicoherent] (hF : IsAnnihilated i.ker F)
    {U : X.Opens} (hU : IsAffineOpen U) :
    ∃ N : ModuleCat.{u} Γ(Z, i ⁻¹ᵁ U),
      Nonempty ((pushforward (Spec.map (i.app U))).obj (tilde N) ≅
        (Scheme.Modules.pullback hU.fromSpec).obj F) := by
  let A := Γ(X, U)
  let B := Γ(Z, i ⁻¹ᵁ U)
  let φ := i.app U
  let N := (sectionsOn X U).obj F
  let ρ := Module.toAddMonoidEnd A N
  have hker : RingHom.ker φ.hom ≤ RingHom.ker ρ := by
    intro a ha
    have e := (SchemeFoundations.ClosedSubschemes.structure_sheaf_quotient i).1 U
    have ha' : a ∈ Specs.SchemeFoundations.ClosedSubschemes.idealSections i.ker U := by
      rw [← e]
      exact ha
    change ρ a = 0
    ext s
    exact hF U a ha' s
  let ρ' := φ.hom.liftOfSurjective (i.app_surjective U hU) ⟨ρ, hker⟩
  let N' : ModuleCat.{u} B := @ModuleCat.of B _ N _ (Module.compHom N ρ')
  let K := (ModuleCat.restrictScalars φ.hom).obj N'
  let l : N ⟶ K := ModuleCat.ofHom (X := N) (Y := K) {
    toFun := fun s => s
    map_add' := by intros; rfl
    map_smul' := fun a s => by
      change (ρ a) s = (ρ' (φ a)) s
      rw [RingHom.liftOfSurjective_comp_apply] }
  have : IsIso l := (ConcreteCategory.isIso_iff_bijective l).mpr Function.bijective_id
  let h := asIso l
  obtain ⟨c, _⟩ := SchemeFoundations.AffineModuleOperations.chart_sections hU
  let M := F.restrict hU.fromSpec
  let e : tilde N ≅ M :=
    (tilde.functor A).mapIso (c.app F).symm ≪≫ asIso M.fromTildeΓ
  exact ⟨N', ⟨(pushforwardComparison φ).app N' ≪≫ (tilde.functor A).mapIso h.symm ≪≫
    e ≪≫ (restrictFunctorIsoPullback hU.fromSpec).app F⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem closed_unit_isIso {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    (F : X.Modules) [F.IsQuasicoherent] (hF : IsAnnihilated i.ker F) :
    IsIso ((pullbackPushforwardAdjunction i).unit.app F) := by
  refine isIso_of_affineRestrictions (U := fun U : X.affineOpens => U.val)
    (by simpa using X.isBasis_affineOpens) _ (fun U => ?_)
  obtain ⟨N, ⟨e⟩⟩ := closed_affine_image i F hF U.property
  exact ⟨_, U.property.fromSpec, inferInstance, U.property.opensRange_fromSpec,
    local_unit_isIso (chart_isPullback i U.property) F (affine_unit_isIso_of_image
      (i.app U.val) (i.app_surjective U.val U.property) e)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem closed_pullback_coherent {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsLocallyNoetherian X] (F : X.Modules) (hF : IsCoherent F) :
    IsCoherent ((Scheme.Modules.pullback i).obj F) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian i
  apply (coherent_iff_finite_affine_cover Z _).mpr
  let V : X.affineOpens → Z.Opens := fun U => i ⁻¹ᵁ U.val
  refine ⟨X.affineOpens, V, i.iSup_preimage_eq_top (iSup_affineOpens_eq_top X),
    fun U => U.property.preimage i, fun U => ?_⟩
  let φ := i.app U.val
  let N := (sectionsOn X U.val).obj F
  let C := ModuleCat.extendScalars φ.hom
  have hQC := coherent_isQuasicoherent hF
  let Q : (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory := ⟨F, hQC⟩
  obtain ⟨p, _⟩ := (SchemeFoundations.AffineModuleOperations.affine_chart_formulas i U.property).1
  letI : Module.Finite Γ(X, U.val) N := ((coherent_iff_finite_affine_sections X F).mp hF _ U.property).2
  letI : Algebra Γ(X, U.val) Γ(Z, V U) := φ.hom.toAlgebra
  have hN : Module.Finite Γ(Z, V U) (C.obj N) := by
    change Module.Finite Γ(Z, V U) (TensorProduct Γ(X, U.val) Γ(Z, V U) N)
    infer_instance
  exact ⟨C.obj N, hN, ⟨(p.app Q).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem closed_pushforward_image :
    Specs.SchemeFoundations.CoherentModules.closed_pushforward_image.{u} := by
  intro Z X i _ _
  let P := pushforward i
  let a := pullbackPushforwardAdjunction i
  constructor
  · intro M N hM hN
    have := coherent_isQuasicoherent hM
    have := coherent_isQuasicoherent hN
    have : IsIso (a.counit.app M) := closed_counit_isIso i M
    let e : (M ⟶ N) ≃ (P.obj M ⟶ P.obj N) :=
      (Iso.homCongr (asIso (a.counit.app M)).symm (Iso.refl N)).trans (a.homEquiv _ _)
    have he (f : M ⟶ N) : e f = P.map f := by
      change a.homEquiv _ _ (a.counit.app M ≫ f ≫ 𝟙 N) = _
      rw [Category.comp_id, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
      rw [a.right_triangle_components, Category.id_comp]
    convert e.bijective using 1
    exact funext fun f => (he f).symm
  · intro F
    constructor
    · rintro ⟨M, hM, ⟨e⟩⟩
      have hP := closed_pushforward_coherent i M hM
      obtain ⟨I, U, hU, hAff, hFin⟩ := (coherent_iff_finite_affine_cover X _).mp hP
      refine ⟨(coherent_iff_finite_affine_cover X F).mpr
          ⟨I, U, hU, hAff, fun j => ?_⟩, ?_⟩
      · obtain ⟨N, hN, ⟨q⟩⟩ := hFin j
        exact ⟨N, hN, ⟨q ≪≫ (restrictFunctor (hAff j).fromSpec).mapIso e⟩⟩
      · intro U a ha s
        obtain ⟨t, rfl⟩ := (ConcreteCategory.bijective_of_isIso (e.hom.app U)).2 s
        rw [← e.hom.app_smul, closed_pushforward_annihilated i M U a ha, map_zero]
    · rintro ⟨hF, hA⟩
      have := coherent_isQuasicoherent hF
      have : IsIso (a.unit.app F) := closed_unit_isIso i F hA
      exact ⟨(Scheme.Modules.pullback i).obj F, closed_pullback_coherent i F hF, ⟨(asIso (a.unit.app F)).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem coherent_of_iso {X : Scheme.{u}} [IsLocallyNoetherian X]
    {M N : X.Modules} (e : M ≅ N) (hM : IsCoherent M) : IsCoherent N := by
  obtain ⟨I, U, hU, hAff, hFin⟩ := (coherent_iff_finite_affine_cover X M).mp hM
  refine (coherent_iff_finite_affine_cover X N).mpr ⟨I, U, hU, hAff, fun j => ?_⟩
  obtain ⟨G, hG, ⟨q⟩⟩ := hFin j
  exact ⟨G, hG, ⟨q ≪≫ (restrictFunctor (hAff j).fromSpec).mapIso e⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem coherent_restrict {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    (f : Y ⟶ X) [IsOpenImmersion f] {M : X.Modules} (hM : IsCoherent M) :
    IsCoherent (M.restrict f) := by
  have : IsLocallyNoetherian Y := isLocallyNoetherian_of_isOpenImmersion f
  have := coherent_isQuasicoherent hM
  apply coherent_of_finite_affine_sections
  intro U hU
  exact ⟨inferInstance, finiteAffineSections_of_finiteType _
    (finiteType_restrict f hM.1) hU⟩

set_option backward.isDefEq.respectTransparency false in
private theorem finite_free_coherent {X : Scheme.{u}} [IsLocallyNoetherian X]
    (I : Type u) [Finite I] : IsCoherent (free (R := X.ringCatSheaf) I : X.Modules) := by
  obtain ⟨hF, hFQC⟩ := free_finiteType_quasicoherent (X := X) I
  apply coherent_of_finite_affine_sections
  intro U hU
  exact ⟨inferInstance, finiteAffineSections_of_finiteType _ hF hU⟩

set_option backward.isDefEq.respectTransparency false in
private theorem coherent_biprod {X : Scheme.{u}} [IsLocallyNoetherian X]
    {M N : X.Modules} (hM : IsCoherent M) (hN : IsCoherent N) : IsCoherent (M ⊞ N) := by
  apply coherent_of_finite_affine_sections
  intro U hU
  let R := Γ(X, U)
  let F := chart hU
  let T := tilde.functor R
  let A := moduleSpecΓFunctor.obj (F.obj M)
  let B := moduleSpecΓFunctor.obj (F.obj N)
  have hM' := (coherent_iff_finite_affine_sections X M).mp hM U hU
  have hN' := (coherent_iff_finite_affine_sections X N).mp hN U hU
  have : IsIso (F.obj M).fromTildeΓ := hM'.1
  have : IsIso (F.obj N).fromTildeΓ := hN'.1
  letI : Module.Finite R A := (finiteSectionsFromSpec M hU).mpr hM'.2
  letI : Module.Finite R B := (finiteSectionsFromSpec N hU).mpr hN'.2
  letI : Module.Finite R (biprod (C := ModuleCat.{u} R) A B) :=
    Module.Finite.of_surjective (ModuleCat.biprodIsoProd A B).inv.hom
      (ConcreteCategory.bijective_of_isIso (ModuleCat.biprodIsoProd A B).inv).2
  have : PreservesBinaryBiproducts F := inferInstanceAs (PreservesBinaryBiproducts (chart hU))
  let e : tilde (A ⊞ B) ≅ F.obj (M ⊞ N) :=
    T.mapBiprod A B ≪≫ biprod.mapIso (asIso (F.obj M).fromTildeΓ)
      (asIso (F.obj N).fromTildeΓ) ≪≫ (F.mapBiprod M N).symm
  exact ⟨isIso_fromTildeΓ_iff.mpr ⟨_, ⟨e⟩⟩, (finiteSectionsFromSpec _ hU).mp (finiteOfFiniteTilde e)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem coherent_of_lifted_generators {X : Scheme.{u}} [IsLocallyNoetherian X]
    (S : ShortComplex X.Modules) (hS : S.ShortExact)
    (hA : IsCoherent S.X₁) (hC : IsCoherent S.X₃) {P : X.Modules} (hP : IsCoherent P)
    (p : P ⟶ S.X₃) [Epi p] (l : P ⟶ S.X₂) (hl : l ≫ S.g = p) :
    IsCoherent S.X₂ := by
  let W := Limits.pullback S.g p
  let a : W ⟶ S.X₂ := pullback.fst S.g p
  let b : W ⟶ P := pullback.snd S.g p
  let k := kernel.map b S.g a p (IsPullback.of_hasPullback S.g p).flip.w
  have hk : IsIso k := by
    dsimp [k]
    exact isIso_kernel_map_of_isPullback (IsPullback.of_hasPullback S.g p).flip
  let ka := asIso k ≪≫ (hS.fIsKernel.conePointUniqueUpToIso (kernelIsKernel S.g)).symm
  let s : P ⟶ W := pullback.lift l (𝟙 _) (by simpa using hl)
  let T := ShortComplex.kernelSequence b
  let split := ShortComplex.Splitting.ofExactOfSection T (ShortComplex.kernelSequence_exact b) s
    (by
      change s ≫ b = 𝟙 P
      exact pullback.lift_snd _ _ _) inferInstance
  have hW : IsCoherent W :=
    coherent_of_iso (split.isoBinaryBiproduct ≪≫ biprod.mapIso ka (Iso.refl P)).symm
      (coherent_biprod hA hP)
  let e := kernel.map a p b S.g (IsPullback.of_hasPullback S.g p).w
  have he : IsIso e := by
    dsimp [e]
    exact isIso_kernel_map_of_isPullback (IsPullback.of_hasPullback S.g p)
  have hK : IsCoherent (kernel a) :=
    coherent_of_iso (asIso e).symm (coherent_kernel_cokernel p hP hC).1
  have : Epi a := inferInstanceAs (Epi (pullback.fst S.g p))
  let c := (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel a)).coconePointUniqueUpToIso
    (cokernelIsCokernel (kernel.ι a))
  exact coherent_of_iso c.symm (coherent_kernel_cokernel (kernel.ι a) hK hW).2

set_option backward.isDefEq.respectTransparency false in
private def sectionsFromTop {X : Scheme.{u}} (M : X.Modules) (s : Γ(M, ⊤)) : M.sections :=
  PresheafOfModules.sectionsMk (fun U => M.val.map U.unop.leTop.op s) (by
    intro U V f
    rw [← PresheafOfModules.map_comp_apply]
    rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem unitHom_ext_top {X : Scheme.{u}} {M : X.Modules}
    {f g : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M}
    (h : (M.unitHomEquiv f).val (op ⊤) = (M.unitHomEquiv g).val (op ⊤)) : f = g := by
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  rw [← PresheafOfModules.sections_property _ U.unop.leTop.op, h,
    PresheafOfModules.sections_property]

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedUnitGenerator_top {X : Scheme.{u}} {M : X.Modules} (W : X.Opens)
    (k : (SheafOfModules.unit X.ringCatSheaf : X.Modules) ⟶ M) :
    let t := (M.unitHomEquiv k).val (op ⊤)
    let v := W.ι ''ᵁ (⊤ : W.toScheme.Opens)
    ((M.restrict W.ι).unitHomEquiv
        ((restrictUnitIso W.ι).inv ≫ (restrictFunctor W.ι).map k)).val (op ⊤) =
      (M.restrictAppIso W.ι ⊤).inv (M.presheaf.map v.leTop.op t) := by
  dsimp only
  rw [SheafOfModules.unitHomEquiv_apply_coe]
  change Scheme.Modules.Hom.app k _ ((W.ι.appIso ⊤).inv 1) = _
  rw [map_one]
  exact (PresheafOfModules.sections_property (M.unitHomEquiv k) _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem local_free_lift {X : Scheme.{u}} {B C : X.Modules} (g : B ⟶ C) [Epi g]
    {I : Type u} [Finite I] (p : (free (R := X.ringCatSheaf) I : X.Modules) ⟶ C)
    (x : X) :
    ∃ (W : X.Opens) (_ : x ∈ W)
      (l : (restrictFunctor W.ι).obj (free I) ⟶ B.restrict W.ι),
      l ≫ (restrictFunctor W.ι).map g = (restrictFunctor W.ι).map p := by
  classical
  letI := Fintype.ofFinite I
  let k (j : I) := SheafOfModules.ιFree j ≫ p
  let s (j : I) : Γ(C, ⊤) := (C.unitHomEquiv (k j)).val (op ⊤)
  have h (j : I) : ∃ (V : X.Opens) (t : Γ(B, V)),
      g.app V t = C.presheaf.map V.leTop.op (s j) ∧ x ∈ V := by
    obtain ⟨V, hV, ⟨t, ht⟩, hx⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp
      (epi_locallySurjective g) ⊤ (s j) x (by trivial)
    exact ⟨V, t, ht, hx⟩
  choose V t ht hx using h
  let W : X.Opens := ⨅ j, V j
  have hxW : x ∈ W := by
    change x ∈ ((⨅ j, V j : X.Opens) : Set X)
    rw [Opens.coe_iInf]
    exact Set.mem_iInter.mpr hx
  let F := restrictFunctor W.ι
  let v := W.ι ''ᵁ (⊤ : W.toScheme.Opens)
  have ev : v = W := W.ι_image_top
  let u (j : I) : v ≤ V j := ev ▸ iInf_le V j
  let t' (j : I) : Γ(B.restrict W.ι, ⊤) :=
    (B.restrictAppIso W.ι ⊤).inv (B.presheaf.map (homOfLE (u j)).op (t j))
  let H (j : I) := (B.restrict W.ι).unitHomEquiv.symm (sectionsFromTop _ (t' j))
  have hH (j : I) : H j ≫ F.map g = (restrictUnitIso W.ι).inv ≫ F.map (k j) := by
    apply unitHom_ext_top
    rw [restrictedUnitGenerator_top]
    rw [SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
    change (F.map g).val.app (op ⊤) ((B.restrict W.ι).val.map
      (Opens.leTop (⊤ : W.toScheme.Opens)).op (t' j)) = _
    rw [show (Opens.leTop (⊤ : W.toScheme.Opens)).op = 𝟙 _ from Subsingleton.elim _ _,
      PresheafOfModules.map_id]
    change g.app v (B.presheaf.map (homOfLE (u j)).op (t j)) = _
    have hh := DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (g.mapPresheaf.naturality (homOfLE (u j)).op)) (t j)
    change g.app v (B.presheaf.map (homOfLE (u j)).op (t j)) =
      C.presheaf.map (homOfLE (u j)).op (g.app (V j) (t j)) at hh
    rw [hh]
    have hj : g.app (V j) (t j) = C.presheaf.map (V j).leTop.op (s j) := ht j
    rw [hj, ← C.presheaf.map_comp_apply]
    rfl
  have : PreservesColimitsOfSize.{u, u} F := inferInstanceAs
    (PreservesColimitsOfSize.{u, u} (restrictFunctor W.ι))
  let e := SheafOfModules.mapFreeIso F I (restrictUnitIso W.ι).symm
  refine ⟨W, hxW, e.inv ≫ Sigma.desc H, ?_⟩
  rw [← cancel_epi e.hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I)
  intro j
  change SheafOfModules.ιFree j ≫ Sigma.desc H ≫ F.map g =
    SheafOfModules.ιFree j ≫ e.hom ≫ F.map p
  rw [SheafOfModules.ιFree_mapFreeIso_hom_assoc]
  rw [SheafOfModules.ιFree, Sigma.ι_comp_desc_assoc, hH j]
  simp only [k, Functor.map_comp, Iso.symm_hom]

set_option backward.isDefEq.respectTransparency false in
private theorem coherent_of_locally_coherent {X : Scheme.{u}} [IsLocallyNoetherian X]
    (M : X.Modules)
    (h : ∀ x : X, ∃ W : X.Opens, x ∈ W ∧ IsCoherent (M.restrict W.ι)) :
    IsCoherent M := by
  have h' (x : X) : ∃ (U : X.affineOpens), x ∈ U.val ∧
      ∃ N : ModuleCat.{u} Γ(X, U.val), Module.Finite Γ(X, U.val) N ∧
        Nonempty (tilde N ≅ M.restrict U.property.fromSpec) := by
    obtain ⟨W, hxW, hW⟩ := h x
    obtain ⟨V, hV, hxV, le⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hxW
    let U : X.affineOpens := ⟨V, hV⟩
    let g := U.property.isoSpec.inv ≫ X.homOfLE le
    let G := (M.restrict W.ι).restrict g
    have hG : IsCoherent G := coherent_restrict g hW
    have := coherent_isQuasicoherent hG
    let e := ((restrictFunctorComp g W.ι).app M).symm ≪≫
      (restrictFunctorCongr (show g ≫ W.ι = U.property.fromSpec by
        dsimp only [g]
        rw [Category.assoc, Scheme.homOfLE_ι, U.property.isoSpec_inv_ι])).app M
    exact ⟨U, hxV, moduleSpecΓFunctor.obj G, finiteSpecSections G hG.1,
      ⟨asIso G.fromTildeΓ ≪≫ e⟩⟩
  choose U hx N hN e using h'
  refine (coherent_iff_finite_affine_cover X M).mpr
    ⟨X, fun x => (U x).val, ?_, fun x => (U x).property, fun x => ⟨N x, hN x, e x⟩⟩
  rw [IsOpenCover, eq_top_iff]
  intro x _
  exact Opens.mem_iSup.mpr ⟨x, hx x⟩

set_option backward.isDefEq.respectTransparency false in
theorem coherent_extension :
    Specs.SchemeFoundations.CoherentModules.coherent_extension.{u} := by
  intro X _ S hS hA hC
  apply coherent_of_locally_coherent
  obtain ⟨I, U, hU, G, hG⟩ := (finiteType_iff_localGenerators S.X₃).mp hC.1
  intro x
  obtain ⟨j, hx⟩ := hU.exists_mem x
  let S' := S.map (restrictFunctor (U j).ι)
  have hS' : S'.ShortExact := hS.map_of_exact _
  have hA' : IsCoherent S'.X₁ := coherent_restrict (U j).ι hA
  have hC' : IsCoherent S'.X₃ := coherent_restrict (U j).ι hC
  have : Epi S'.g := hS'.epi_g
  have : Finite (G j).I := hG j
  obtain ⟨W, hxW, l, hl⟩ := local_free_lift S'.g (G j).π ⟨x, hx⟩
  let S'' := S'.map (restrictFunctor W.ι)
  have hS'' : S''.ShortExact := hS'.map_of_exact _
  let P : (U j).toScheme.Modules := free (G j).I
  have hP' : IsCoherent (P.restrict W.ι) := coherent_restrict W.ι (finite_free_coherent _)
  have hp : Epi ((restrictFunctor W.ι).map (G j).π) := by
    have := (G j).epi
    infer_instance
  have hB : IsCoherent S''.X₂ := coherent_of_lifted_generators S'' hS''
    (coherent_restrict W.ι hA') (coherent_restrict W.ι hC') hP'
    ((restrictFunctor W.ι).map (G j).π) l hl
  let V := (U j).ι ''ᵁ W
  let v := ((U j).ι.isoImage W).inv
  have he : (v ≫ W.ι) ≫ (U j).ι = V.ι := by
    rw [Category.assoc]
    exact Scheme.Hom.isoImage_inv_ι _ _
  let e : S''.X₂.restrict v ≅ S.X₂.restrict V.ι :=
    ((restrictFunctorComp v W.ι).app (S.X₂.restrict (U j).ι)).symm ≪≫
      ((restrictFunctorComp (v ≫ W.ι) (U j).ι).app S.X₂).symm ≪≫
      (restrictFunctorCongr he).app S.X₂
  exact ⟨V, ⟨⟨x, hx⟩, hxW, rfl⟩, coherent_of_iso e (coherent_restrict v hB)⟩

end

end SchemeFoundations.CoherentModules
