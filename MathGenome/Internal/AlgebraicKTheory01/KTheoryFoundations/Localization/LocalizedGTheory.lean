import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Localization.LocalizedGTheory
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.ModuleSerreQuotient
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.PrincipalTorsionDevissage
import Mathlib.CategoryTheory.Localization.Equivalence
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.QuillenResolution
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ModuleGZero
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.RegularNoetherianModules
import Mathlib.RingTheory.LocalProperties.ProjectiveDimension
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Localization.QuillenLocalization
open CategoryTheory CategoryTheory.Limits
open scoped Topology

noncomputable section

set_option linter.style.haveILetI false

universe u

namespace KTheoryFoundations.LocalizedGTheory

open KTheoryFoundations.Specs
open D05Localized D04Serre D04Marked

attribute [local instance] Abelian.hasFiniteBiproducts

section Localization

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (S : Submonoid R)

private instance smallTorsionSerre : (torsionProperty R S).IsSerreClass := by
  change ((finiteTorsionProperty.{u,u} S).inverseImage (moduleModel R)).IsSerreClass
  infer_instance

private theorem smallTorsionModelEquivalence : (torsionModel S).IsEquivalence := by
  let P := D05Torsion.torsionPropertyValue.{u,u} R S
  let F := moduleModel R
  have : F.IsEquivalence := inferInstance
  have : (torsionModel S).Full := ⟨fun {X Y} f => by
    refine ⟨ObjectProperty.homMk (F.preimage f.hom), ?_⟩
    exact ObjectProperty.hom_ext P (F.map_preimage f.hom)⟩
  have : (torsionModel S).Faithful := ⟨fun h => by
    apply ObjectProperty.hom_ext
    apply F.map_injective
    exact congrArg (fun f => f.hom) h⟩
  have : (torsionModel S).EssSurj := ⟨fun Y => by
    obtain ⟨X, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F) Y.obj
    have hX : torsionProperty R S X := P.prop_of_iso e.symm Y.property
    exact ⟨⟨X, hX⟩, ⟨ObjectProperty.isoMk P e⟩⟩⟩
  exact {}

private theorem smallQuotientEquivalence :
    ∃ e : quotient (torsionProperty R S) ≌ D05Torsion.FiniteModules.{u,u} (Localization S),
      Nonempty (quotientFunctor (torsionProperty R S) ⋙ e.functor ≅
        moduleModel R ⋙ D05Torsion.localizationValue R S) := by
  let F := moduleModel R
  let L := FiniteModuleCategory.localization.{u,u} S
  let P := finiteTorsionProperty.{u,u} S
  let P' := torsionProperty R S
  obtain ⟨e, ⟨he⟩⟩ := ModuleSerreQuotient.exactEquivalence.{u,u} S
  let E := F.asEquivalence
  have hL : L.IsLocalization P.isoModSerre :=
    Functor.IsLocalization.of_equivalence_target (quotientFunctor P) P.isoModSerre L e he
  have hP (X) : P X ↔ P' (E.inverse.obj X) :=
    ⟨P.prop_of_iso (E.counitIso.app X).symm, P.prop_of_iso (E.counitIso.app X)⟩
  have hinv : P'.isoModSerre.IsInvertedBy (F ⋙ L) := by
    apply (P'.isoModSerre_isInvertedBy_iff _).2
    intro X hX
    apply (congrFun (FiniteTorsionModules.localization_kernel S) (F.obj X)).mp
    exact hX
  have hsmall : (F ⋙ L).IsLocalization P'.isoModSerre := by
    refine Functor.IsLocalization.of_equivalence_source L P.isoModSerre (F ⋙ L)
      P'.isoModSerre E.symm ?_ hinv ?_
    · intro X Y f hf
      obtain ⟨hk, hc⟩ := (P.isoModSerre_iff f).mp hf
      apply P'.isoModSerre.le_isoClosure
      apply (P'.isoModSerre_iff (E.inverse.map f)).2
      exact ⟨P'.prop_of_iso (PreservesKernel.iso E.inverse f) ((hP _).mp hk),
        P'.prop_of_iso (PreservesCokernel.iso E.inverse f) ((hP _).mp hc)⟩
    · exact (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight E.counitIso _ ≪≫ Functor.leftUnitor _
  exact ⟨Localization.equivalenceFromModel (F ⋙ L) P'.isoModSerre,
    ⟨Localization.qCompEquivalenceFromModelFunctorIso (F ⋙ L) P'.isoModSerre⟩⟩

private theorem moduleSequence (loc : D04.Localization.{u}) :
    ∃ b : HasFiniteBiproducts (subcategory (torsionProperty R S)),
      letI := b
      Nonempty (ModuleSequence S) := by
  obtain ⟨b, ⟨M⟩⟩ := loc (torsionProperty R S)
  obtain ⟨e, ⟨he⟩⟩ := smallQuotientEquivalence S
  have hT := smallTorsionModelEquivalence S
  exact ⟨b, ⟨M, hT, ⟨inferInstance, inferInstance⟩, e,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩, he⟩⟩

end Localization

theorem localizationSequence_conditional
    (_boundary : D04.BoundaryNatural.{u}) (loc : D04.Localization.{u})
    (_pair : D04.PairActionExists.{u}) (_natural : D04.SerreNaturality.{u}) :
    LocalizationSequence.{u} := by
  intro R _ _ S
  exact ⟨SmallFiniteModule.abelian R, smallTorsionSerre S, moduleSequence S loc⟩

section ExactMaps

open private zeroHomSubsingleton qZero loopHomotopy from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenKSpace

variable {C D : Type u} [SmallCategory C] [Preadditive C] [HasFiniteBiproducts C]
  [SmallCategory D] [Preadditive D] [HasFiniteBiproducts D]
  {A : ExactStructure C} {B : ExactStructure D} {F G : C ⥤ D}

private theorem induced_eq {hF : A.IsExactFunctor B F}
    {Q : QuillenCategory A ⥤ QuillenCategory B} (hQ : C03.IsInduced hF Q) :
    Q = QuillenCategory.map hF := by
  apply Functor.hext hQ.1
  intro X Y f
  obtain ⟨S, rfl⟩ := QuillenCategory.exists_span f
  exact hQ.2 S

private theorem spaceMaps_homotopic
    {hF : A.IsExactFunctor B F} {hG : A.IsExactFunctor B G}
    (f : C04.ExactMaps hF) (g : C04.ExactMaps hG) (e : F ≅ G) :
    f.space.map.HomotopicRel g.space.map {C04.KBasepoint A} := by
  let i := f.q.comparison.symm ≪≫ eqToIso (induced_eq f.q.underlying_induced) ≪≫
    QuillenCategory.mapNatIso hF hG e ≪≫
    eqToIso (induced_eq g.q.underlying_induced).symm ≪≫ g.q.comparison
  have hF0 : f.q.pointed.obj (qZero A) = qZero B := f.q.point_eq
  have hG0 : g.q.pointed.obj (qZero A) = qZero B := g.q.point_eq
  have := zeroHomSubsingleton (A := B) (X := qZero B) (Y := qZero B)
    B.isZero_zeroObject B.isZero_zeroObject
  have he : eqToHom hF0.symm ≫ i.hom.app (qZero A) ≫ eqToHom hG0 = 𝟙 (qZero B) :=
    Subsingleton.elim _ _
  have hi : HEq (i.hom.app (qZero A)) (𝟙 (qZero B)) :=
    ((comp_eqToHom_heq _ _).symm.trans (eqToHom_comp_heq _ _).symm).trans (heq_of_eq he)
  let H : f.bq.map.HomotopyRel g.bq.map {C04.zeroVertex A} :=
    { toHomotopy := (QuillenKSpace.classifyingIsoHomotopy i).cast f.bq_formula.symm g.bq_formula.symm
      prop' := by
        intro t x hx
        obtain rfl : x = C04.zeroVertex A := hx
        exact (QuillenKSpace.classifyingIsoHomotopy_fixed i (qZero A) (qZero B) hF0 hG0 hi t).trans
          f.bq.point.symm }
  rw [f.space_formula, g.space_formula]
  exact ⟨loopHomotopy H⟩

private theorem basedHomotopy_precomp
    {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {x : X} {y : Y} {f g : C(Y, Z)}
    (h : f.HomotopicRel g {y}) (p : TopologyModelSpec.BasedMap x y) :
    (f.comp p.map).HomotopicRel (g.comp p.map) {x} := by
  obtain ⟨H⟩ := h
  refine ⟨{ toHomotopy := H.toHomotopy.comp (ContinuousMap.Homotopy.refl p.map)
            prop' := ?_ }⟩
  intro t a ha
  have ha' : a = x := ha
  subst a
  change H (t, p.map x) = f (p.map x)
  rw [p.point]
  exact H.eq_fst t (Set.mem_singleton _)

private theorem spaceMaps_comp
    {E : Type u} [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]
    {T : ExactStructure E} {L : D ⥤ E}
    {hF : A.IsExactFunctor B F} {hL : B.IsExactFunctor T L}
    {hFL : A.IsExactFunctor T (F ⋙ L)}
    (f : C04.ExactMaps hF) (g : C04.ExactMaps hL) (c : C04.ExactMaps hFL) :
    c.space.map.HomotopicRel (g.space.map.comp f.space.map) {C04.KBasepoint A} :=
  (spaceMaps_homotopic c (QuillenKSpace.exactMaps hFL) (Iso.refl _)).trans
    ((QuillenKSpace.spaceMap_comp hF hL hFL).trans
      (((spaceMaps_homotopic (QuillenKSpace.exactMaps hF) f (Iso.refl _)).comp_continuousMap
        (QuillenKSpace.spaceMap hL).map).trans
      (basedHomotopy_precomp
        (spaceMaps_homotopic (QuillenKSpace.exactMaps hL) g (Iso.refl _)) f.space)))

private theorem usual_unique (hA : Usual A) {A' : ExactStructure C} (hA' : Usual A') :
    A = A' := by
  have h : A.IsConflation = A'.IsConflation :=
    funext fun T => propext ((hA T).trans (hA' T).symm)
  cases A
  cases A'
  cases h
  rfl

end ExactMaps

open private weakEquivalence_of_homotopyInverse from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
open private weak_comp from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Resolution.QuillenResolution

theorem principalSequence_conditional
    (_boundary : D04.BoundaryNatural.{u}) (loc : D04.Localization.{u})
    (_pair : D04.PairActionExists.{u}) (_natural : D04.SerreNaturality.{u}) :
    PrincipalSequence.{u} := by
  intro R _ _ s
  let S := Submonoid.powers s
  obtain ⟨b, ⟨M⟩⟩ := moduleSequence S loc
  let A := SmallFiniteModule.exactStructure (D05Principal.QuotientRing s)
  have hsub : M.serre.sub = PrincipalTorsion.exactStructure s :=
    usual_unique M.serre.sub_usual (fun _ => Iff.rfl)
  have hamb : M.serre.ambient = SmallFiniteModule.exactStructure R :=
    usual_unique M.serre.ambient_usual (fun _ => Iff.rfl)
  let F := PrincipalTorsion.restriction s
  have hF : A.IsExactFunctor M.serre.sub F := hsub ▸ PrincipalTorsion.restriction_isExact s
  have hFI : A.IsExactFunctor M.serre.ambient (F ⋙ (torsionProperty R S).ι) :=
    hamb ▸ PrincipalTorsion.restrictionToModules_isExact s
  let f := QuillenKSpace.exactMaps hF
  let g := QuillenKSpace.exactMaps hFI
  have hf : P202Specs.Topology.HasHomotopyInverse f.space.map := by
    change P202Specs.Topology.HasHomotopyInverse (QuillenKSpace.spaceMap hF).map
    generalize M.serre.sub = B at hsub hF ⊢
    subst B
    exact PrincipalTorsion.spaceMap_homotopyInverse s
  refine ⟨SmallFiniteModule.abelian R, smallTorsionSerre S, b, M,
    SmallFiniteModule.abelian _, A, F, fun _ => Iff.rfl, ⟨PrincipalTorsion.restrictionRealization s⟩,
    hF, hFI, f, g, hf, ?_, ?_⟩
  · exact weak_comp (weakEquivalence_of_homotopyInverse f.space.map hf)
      M.serre.data.comparison_weak
  · have hproj :
        (TopologyModelSpec.fiberProjection M.serre.proj.space.map (C04.KBasepoint M.serre.quot)).comp
            (M.serre.data.comparison.comp f.space).map =
          M.serre.incl.space.map.comp f.space.map := by
      apply ContinuousMap.ext
      intro x
      exact DFunLike.congr_fun M.serre.data.comparison_projection (f.space.map x)
    rw [hproj]
    exact spaceMaps_comp f M.serre.incl g


section Resolution

open C02SmallModels (projectiveProperty quotientModule)
open D02Def D02Short Resolution
open scoped ZeroObject

private theorem split_of_map
    {C D : Type*} [Category* C] [Preadditive C] [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Full] [F.Faithful] [F.Additive] (T : ShortComplex C)
    (s : (T.map F).Splitting) : Nonempty T.Splitting := by
  refine ⟨⟨F.preimage s.r, F.preimage s.s, ?_, ?_, ?_⟩⟩
  · apply F.map_injective
    simpa using s.f_r
  · apply F.map_injective
    simpa using s.s_g
  · apply F.map_injective
    rw [CategoryTheory.Functor.map_add, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, F.map_preimage, F.map_preimage, F.map_id T.X₂]
    exact s.id

variable (R : Type u) [Ring R] [IsNoetherianRing Rᵐᵒᵖ]

private abbrev modulesExact := SmallFiniteModule.exactStructure R
private abbrev projectivesExact := SmallFiniteProjective.exactStructure R

private theorem smallModuleShortExact_iff (T : ShortComplex (SmallFiniteModule R)) :
    T.ShortExact ↔ (T.map (D05Principal.realizeSmallModule R)).ShortExact := by
  exact (CategoryTheory.ShortExact.shortExact_map_iff (moduleModel R)).symm.trans
    (FiniteModuleCategory.shortExact_iff_map R (T.map (moduleModel R)))

omit [IsNoetherianRing Rᵐᵒᵖ] in
private theorem proj_of_realized (X : SmallFiniteModule R) :
    Module.Projective Rᵐᵒᵖ ((moduleModel R).obj X).obj ↔ projectiveProperty R X := by
  constructor
  · intro h
    change Module.Projective Rᵐᵒᵖ (ULift.{0} (quotientModule R X)) at h
    exact @Module.Projective.of_equiv' _ _ _ _ _ _ _ _ h ULift.moduleEquiv
  · intro h
    change Module.Projective Rᵐᵒᵖ (ULift.{0} (quotientModule R X))
    exact @Module.Projective.of_equiv' _ _ _ _ _ _ _ _ h ULift.moduleEquiv.symm

omit [IsNoetherianRing Rᵐᵒᵖ] in
private theorem smallProjective_mem_of_iso {X Y : SmallFiniteModule R} (e : X ≅ Y)
    (h : projectiveProperty R X) : projectiveProperty R Y := by
  exact @Module.Projective.of_equiv' _ _ _ _ _ _ _ _ h
    ((C02SmallModels.realizeModule R).mapIso e).toLinearEquiv

omit [IsNoetherianRing Rᵐᵒᵖ] in
private theorem inImage_iff_projective (X : SmallFiniteModule R) :
    InImage (projectiveInclusion R) X ↔ projectiveProperty R X := by
  constructor
  · rintro ⟨Y, ⟨e⟩⟩
    exact smallProjective_mem_of_iso R e Y.property
  · intro h
    exact ⟨⟨X, h⟩, ⟨Iso.refl _⟩⟩

private theorem projectiveInclusion_exact :
    (projectivesExact R).IsExactFunctor (modulesExact R) (projectiveInclusion R) := by
  refine ⟨inferInstance, fun {T} ⟨s⟩ => ?_⟩
  exact (s.map (projectiveInclusion R)).shortExact

private theorem projectiveInclusion_reflects :
    ReflectsConflations (projectiveInclusion_exact R) := by
  intro T h
  let I := projectiveInclusion R
  let J := D05Principal.realizeSmallModule R
  have hJ : ((T.map I).map J).ShortExact := (smallModuleShortExact_iff R _).mp h
  have hp : Module.Projective Rᵐᵒᵖ ((I ⋙ J).obj T.X₃) :=
    (proj_of_realized R _).mpr T.X₃.property
  have : Projective (((T.map I).map J).X₃) :=
    @ModuleCat.projective_of_categoryTheory_projective _ _ _ hp
  exact split_of_map (I ⋙ J) T hJ.splittingOfProjective

private theorem projectives_extensions :
    IsClosedUnderConflationExtensions (modulesExact R) (InImage (projectiveInclusion R)) := by
  intro T h h₁ h₃
  let J := D05Principal.realizeSmallModule R
  let U := T.map J
  have hu : U.ShortExact := (smallModuleShortExact_iff R _).mp h
  letI : Module.Projective Rᵐᵒᵖ U.X₁ :=
    (proj_of_realized R _).mpr ((inImage_iff_projective R _).mp h₁)
  letI : Module.Projective Rᵐᵒᵖ U.X₃ :=
    (proj_of_realized R _).mpr ((inImage_iff_projective R _).mp h₃)
  haveI : Projective U.X₁ := ModuleCat.projective_of_categoryTheory_projective _
  haveI : Projective U.X₃ := ModuleCat.projective_of_categoryTheory_projective _
  haveI : Projective U.X₂ := Projective.of_iso hu.splittingOfProjective.isoBinaryBiproduct.symm
    inferInstance
  exact (inImage_iff_projective R _).mpr ((proj_of_realized R _).mp
    (@ModuleCat.projective_of_module_projective _ _ U.X₂ _ ‹Projective U.X₂›))

private theorem projectives_kernels :
    IsClosedUnderDeflationKernels (modulesExact R) (InImage (projectiveInclusion R)) := by
  intro T h h₂ h₃
  let J := D05Principal.realizeSmallModule R
  let U := T.map J
  have hu : U.ShortExact := (smallModuleShortExact_iff R _).mp h
  letI : Module.Projective Rᵐᵒᵖ U.X₂ :=
    (proj_of_realized R _).mpr ((inImage_iff_projective R _).mp h₂)
  letI : Module.Projective Rᵐᵒᵖ U.X₃ :=
    (proj_of_realized R _).mpr ((inImage_iff_projective R _).mp h₃)
  haveI : Projective U.X₃ := ModuleCat.projective_of_categoryTheory_projective _
  let s := hu.splittingOfProjective
  have hp : Module.Projective Rᵐᵒᵖ U.X₁ :=
    Module.Projective.of_split U.f.hom s.r.hom (congrArg ModuleCat.Hom.hom s.f_r)
  exact (inImage_iff_projective R _).mpr ((proj_of_realized R _).mp hp)

private theorem resolutions_on_small_model
    (h : HasFiniteProjectiveResolutions R) (X : SmallFiniteModule R) :
    hasFiniteAdmissibleResolutionValue (modulesExact R) (InImage (projectiveInclusion R)) X := by
  let E := (moduleModel R).asEquivalence
  letI : E.functor.Additive := inferInstanceAs (moduleModel R).Additive
  letI : E.inverse.Additive := E.inverse_additive
  let B := FiniteModuleCategory.exactStructure.{u,u} R
  have hproj (M : FiniteModuleCategory.{u,u} R) (hM : IsFiniteProjective R M.obj) :
      InImage (projectiveInclusion R) (E.inverse.obj M) := by
    let j := (FiniteModuleCategory.inclusion R).mapIso (E.counitIso.app M)
    exact (inImage_iff_projective R _).mpr ((proj_of_realized R _).mp
      (@Module.Projective.of_equiv' _ _ _ _ _ _ _ _ hM.2 j.symm.toLinearEquiv))
  have transfer {n : ℕ} {M : FiniteModuleCategory.{u,u} R}
      (r : AdmissibleResolutionData B (fun Y => IsFiniteProjective R Y.obj) n M) :
      ∀ {Y : SmallFiniteModule R}, (E.inverse.obj M ≅ Y) →
        AdmissibleResolutionData (modulesExact R) (InImage (projectiveInclusion R)) n Y := by
    induction r with
    | nil hM =>
      intro Y e
      exact .nil ((inImage_iff_projective R _).mpr
        (smallProjective_mem_of_iso R e ((inImage_iff_projective R _).mp (hproj _ hM))))
    | @cons n K W M i p w hc hW tail ih =>
      intro Y e
      let U := (ShortComplex.mk i p w).map E.inverse
      have hU : U.ShortExact :=
        (show (ShortComplex.mk i p w).ShortExact from hc).map_of_exact E.inverse
      let V := ShortComplex.mk U.f (U.g ≫ e.hom) (by simp [← Category.assoc])
      let j : U ≅ V := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp [V]) (by simp [V])
      exact .cons V.f V.g V.zero (ShortComplex.shortExact_of_iso j hU) (hproj W hW)
        (ih (Iso.refl _))
  obtain ⟨n, ⟨r⟩⟩ := h B (FiniteModuleCategory.isConflation_iff R) (E.functor.obj X)
  exact ⟨n, ⟨transfer r (E.unitIso.app X).symm⟩⟩

private theorem comparison_of_resolution (h : HasFiniteProjectiveResolutions R) :
    ∃ M : Comparison R, M.projectives = projectivesExact R ∧ M.modules = modulesExact R := by
  obtain ⟨maps, _, _, _, he, hg⟩ := Resolution.quillenResolution
    (projectiveInclusion_exact R) (projectiveInclusion_reflects R)
    (projectives_extensions R) (projectives_kernels R) (resolutions_on_small_model R h)
  exact ⟨⟨projectivesExact R, modulesExact R, fun _ => Iff.rfl, fun _ => Iff.rfl,
    projectiveInclusion_exact R, projectiveInclusion_reflects R, maps, he, hg⟩, rfl, rfl⟩

end Resolution

theorem quotientComparison_conditional
    (_boundary : D04.BoundaryNatural.{u}) (_loc : D04.Localization.{u})
    (_pair : D04.PairActionExists.{u}) (_natural : D04.SerreNaturality.{u}) :
    QuotientComparison.{u} := by
  intro R _ _ s h
  obtain ⟨M, _, _⟩ := comparison_of_resolution (D05Principal.QuotientRing s) h
  exact ⟨inferInstance, inferInstance, ⟨M⟩⟩

section BaseChange

open C02SmallModels (projectiveProperty)

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (S : Submonoid R)

local instance localized_noetherian : IsNoetherianRing (Localization S) :=
  IsLocalization.isNoetherianRing S _ inferInstance

private abbrev smallLocalization :
    SmallFiniteModule R ⥤ SmallFiniteModule (Localization S) :=
  (moduleModel R ⋙ FiniteModuleCategory.localization S) ⋙ (moduleModel (Localization S)).inv

private def smallLocalization_realizes :
    smallLocalization S ⋙ moduleModel (Localization S) ≅
      moduleModel R ⋙ FiniteModuleCategory.localization S :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (moduleModel (Localization S)).asEquivalence.counitIso ≪≫
    Functor.rightUnitor _

omit [IsNoetherianRing R] in
private theorem localization_preserves_projective
    {M : FiniteModuleCategory.{u,u} R} (hM : Module.Projective Rᵐᵒᵖ M.obj) :
    Module.Projective (Localization S)ᵐᵒᵖ ((FiniteModuleCategory.localization S).obj M).obj := by
  let F := ModuleCat.restrictScalars (RingEquiv.toOpposite R).toRingHom
  let G := ModuleCat.localizedModuleFunctor S
  let H := ModuleCat.restrictScalars (RingEquiv.toOpposite (Localization S)).symm.toRingHom
  have h : Projective M.obj := @ModuleCat.projective_of_categoryTheory_projective _ _ _ hM
  have h' : Projective ((F ⋙ G ⋙ H).obj M.obj) :=
    H.projective_obj_of_projective (G.projective_obj_of_projective (F.projective_obj_of_projective h))
  exact @ModuleCat.projective_of_module_projective _ _ _ _ h'

omit [IsNoetherianRing R] in
private theorem smallLocalization_preserves_projective {X : SmallFiniteModule R}
    (hX : projectiveProperty R X) : projectiveProperty (Localization S) ((smallLocalization S).obj X) := by
  let T := Localization S
  let e := (FiniteModuleCategory.inclusion T).mapIso ((smallLocalization_realizes S).app X)
  have hp := localization_preserves_projective S ((proj_of_realized R X).mpr hX)
  exact (proj_of_realized T _).mp
    (@Module.Projective.of_equiv' _ _ _ _ _ _ _ _ hp e.symm.toLinearEquiv)

private abbrev projectiveLocalization :
    SmallFiniteProjective R ⥤ SmallFiniteProjective (Localization S) :=
  (projectiveProperty (Localization S)).lift (projectiveInclusion R ⋙ smallLocalization S)
    (fun X => smallLocalization_preserves_projective S X.property)

private instance smallLocalization_additive : (smallLocalization S).Additive := by
  let E := (moduleModel (Localization S)).asEquivalence
  have : E.functor.Additive := inferInstanceAs (moduleModel (Localization S)).Additive
  have : ((moduleModel (Localization S)).inv).Additive := E.inverse_additive
  infer_instance

private instance projectiveLocalization_additive : (projectiveLocalization S).Additive :=
  inferInstance

private def localization_square :
    projectiveInclusion R ⋙ smallLocalization S ≅
      projectiveLocalization S ⋙ projectiveInclusion (Localization S) :=
  ((projectiveProperty (Localization S)).liftCompιIso _ _).symm

private theorem smallLocalization_exact {A : ExactStructure (SmallFiniteModule R)}
    {B : ExactStructure (SmallFiniteModule (Localization S))} (hA : Usual A) (hB : Usual B) :
    A.IsExactFunctor B (smallLocalization S) := by
  refine ⟨inferInstance, fun {U} hu => (hB _).2 ?_⟩
  exact ((hA U).1 hu).map_of_exact (smallLocalization S)

omit [IsNoetherianRing R] in
private theorem projectiveLocalization_exact
    {A : ExactStructure (SmallFiniteProjective R)}
    {B : ExactStructure (SmallFiniteProjective (Localization S))}
    (hA : ∀ T : ShortComplex _, A.IsConflation T ↔ Nonempty T.Splitting)
    (hB : ∀ T : ShortComplex _, B.IsConflation T ↔ Nonempty T.Splitting) :
    A.IsExactFunctor B (projectiveLocalization S) := by
  refine ⟨inferInstance, fun {U} hu => (hB _).2 ?_⟩
  obtain ⟨s⟩ := (hA U).1 hu
  exact ⟨s.map _⟩

end BaseChange

theorem regularComparison_conditional
    (_boundary : D04.BoundaryNatural.{u}) (_loc : D04.Localization.{u})
    (_pair : D04.PairActionExists.{u}) (_natural : D04.SerreNaturality.{u}) :
    RegularComparison.{u} := by
  intro R _ _ S
  let T := Localization S
  have : IsRegularRing T := Resolution.regularLocalization R S T
  obtain ⟨M, _, _⟩ := comparison_of_resolution R (Resolution.finiteProjectiveResolution R)
  obtain ⟨N, _, _⟩ := comparison_of_resolution T (Resolution.finiteProjectiveResolution T)
  let hL := smallLocalization_exact S M.usual N.usual
  let hP := projectiveLocalization_exact S M.split N.split
  let l := QuillenKSpace.exactMaps hL
  let p := QuillenKSpace.exactMaps hP
  let c := QuillenKSpace.exactMaps (ExactStructure.IsExactFunctor.comp M.inclusion_exact hL)
  let d := QuillenKSpace.exactMaps (ExactStructure.IsExactFunctor.comp hP N.inclusion_exact)
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, M, N,
    smallLocalization S, projectiveLocalization S, ⟨smallLocalization_realizes S⟩,
    ⟨localization_square S⟩, hL, hP, l, p,
    (spaceMaps_comp M.inclusion_maps l c).symm.trans
      ((spaceMaps_homotopic c d (localization_square S)).trans
        (spaceMaps_comp p N.inclusion_maps d))⟩

section DegreeZero

open ExactKZero (ofObj)

open private splitting_iff_map from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.SmallModuleModels
open private exists_comparison from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ModuleGZero

theorem degreeZeroComparison_conditional
    (_boundary : D04.BoundaryNatural.{u}) (_loc : D04.Localization.{u})
    (_pair : D04.PairActionExists.{u}) (_natural : D04.SerreNaturality.{u}) :
    DegreeZeroComparison.{u} := by
  intro R _ _ _ _ A B hA hB h M
  obtain ⟨b, P, hP, eP, heP⟩ := FiniteProjective.exists_exactStructure_addEquiv.{0,u} R
  letI := b
  let F := (projectiveModel R).asEquivalence
  let E := (moduleModel R).asEquivalence
  have : F.functor.Additive := inferInstanceAs (projectiveModel R).Additive
  have : F.inverse.Additive := F.inverse_additive
  have : E.functor.Additive := inferInstanceAs (moduleModel R).Additive
  have : E.inverse.Additive := E.inverse_additive
  let Q := FiniteModuleCategory.exactStructure.{u,u} R
  have hF : ExactStructure.IsExactFunctor A P F.functor :=
    ⟨inferInstance, fun {S} hS => (hP _).1.mpr
      ((splitting_iff_map F.functor S).mp ((hA S).mp hS))⟩
  have hFi : P.IsExactFunctor A F.inverse :=
    ⟨inferInstance, fun {S} hS => (hA _).mpr
      ((splitting_iff_map F.inverse S).mp ((hP S).1.mp hS))⟩
  have hE : ExactStructure.IsExactFunctor B Q E.functor :=
    ⟨inferInstance, fun {S} hS => ((hB S).mp hS).map_of_exact E.functor⟩
  have hEi : Q.IsExactFunctor B E.inverse :=
    ⟨inferInstance, fun {S} hS => (hB _).mpr
      ((show S.ShortExact from hS).map_of_exact E.inverse)⟩
  letI : EssentiallySmall.{u} (SmallFiniteProjective R) := essentiallySmallSelf.{0} _
  letI : EssentiallySmall.{u} (SmallFiniteModule R) := essentiallySmallSelf.{0} _
  letI : EssentiallySmall.{u} (FiniteProjective.{u,u} R) := EssentiallySmall.mk' F.symm
  letI : EssentiallySmall.{u} (FiniteModuleCategory.{u,u} R) := EssentiallySmall.mk' E.symm
  obtain ⟨a', ha', _⟩ := ExactKZero.exists_addEquiv_of_exactEquivalence A P F hF hFi
  obtain ⟨b', hb', _⟩ := ExactKZero.exists_addEquiv_of_exactEquivalence B Q E hE hEi
  let a : ExactKZero.{u} A ≃+ KZero R := a'.trans eP
  have ha (X : SmallFiniteProjective R) :
      a (ofObj.{u} A X) = KZero.of ((projectiveModel R).obj X) :=
    calc
      _ = eP (a'.toAddMonoidHom (ofObj.{u} A X)) := rfl
      _ = _ := by rw [ha', ExactKZero.map_ofObj, heP]; rfl
  have hb (X : SmallFiniteModule R) :
      b' (ofObj.{u} B X) = A07.ofValue ((moduleModel R).obj X) :=
    calc
      _ = b'.toAddMonoidHom (ofObj.{u} B X) := rfl
      _ = _ := by rw [hb', ExactKZero.map_ofObj]; rfl
  let hExact : ExactStructure.IsExactFunctor A B (projectiveInclusion R) := h
  obtain ⟨q, qRep, qNat⟩ := QuillenKZero.comparison.{u,u}
  let k := a.symm.toMultiplicative.trans (q A)
  let g := b'.symm.toMultiplicative.trans (q B)
  refine ⟨k, g, ?_, ?_, ?_⟩
  · intro X
    change RepresentsObject A X
      (q A (Multiplicative.ofAdd (a.symm (KZero.of ((projectiveModel R).obj X)))))
    rw [← ha X, AddEquiv.symm_apply_apply]
    exact qRep A X
  · intro X
    change RepresentsObject B X
      (q B (Multiplicative.ofAdd (b'.symm (A07.ofValue ((moduleModel R).obj X)))))
    rw [← hb X, AddEquiv.symm_apply_apply]
    exact qRep B X
  · have hc : b'.toAddMonoidHom.comp (ExactKZero.map.{u,u} A B (projectiveInclusion R) hExact) =
        (A07.comparisonValue.{u,u} R).comp a.toAddMonoidHom := by
      apply ExactKZero.hom_ext A
      intro X
      change b' (ExactKZero.map.{u,u} A B (projectiveInclusion R) hExact (ofObj.{u} A X)) =
        A07.comparisonValue.{u,u} R (a (ofObj.{u} A X))
      have hmap : ExactKZero.map.{u,u} A B (projectiveInclusion R) hExact (ofObj.{u} A X) =
          ofObj.{u} B ((projectiveInclusion R).obj X) :=
        ExactKZero.map_ofObj A B _ hExact X
      have hcomparison : GZero.comparison.{u,u} R = A07.comparisonValue.{u,u} R :=
        A07.comparison_ext R (GZero.comparison_of.{u,u} R) (exists_comparison.{u,u} R).choose_spec
      have hcl : A07.comparisonValue.{u,u} R (KZero.of ((projectiveModel R).obj X)) =
          A07.ofValue ((moduleModel R).obj ((projectiveInclusion R).obj X)) := by
        rw [← hcomparison]
        exact GZero.comparison_of R ((projectiveModel R).obj X)
      exact (congrArg (fun z => b' z) hmap).trans
        ((hb _).trans (hcl.symm.trans (congrArg (A07.comparisonValue.{u,u} R) (ha X).symm)))
    intro x
    let y := a.symm x.toAdd
    have hy := DFunLike.congr_fun hc y
    change b' (ExactKZero.map.{u,u} A B (projectiveInclusion R) hExact y) =
      A07.comparisonValue.{u,u} R (a y) at hy
    have hy' : ExactKZero.map.{u,u} A B (projectiveInclusion R) hExact y =
        b'.symm (A07.comparisonValue.{u,u} R x.toAdd) := by
      apply b'.injective
      let z : ExactKZero.{u} Q := A07.comparisonValue.{u,u} R x.toAdd
      have hz : A07.comparisonValue.{u,u} R (a y) = z :=
        congrArg (A07.comparisonValue.{u,u} R) (a.apply_symm_apply x.toAdd)
      exact hy.trans (hz.trans (b'.apply_symm_apply z).symm)
    exact (qNat h M (Multiplicative.ofAdd y)).trans
      (congrArg (fun z => q B (Multiplicative.ofAdd z)) hy')

end DegreeZero

end KTheoryFoundations.LocalizedGTheory

universe v8_closure_9e7d9659682ae038_u0
theorem _root_.«KTheoryFoundations».«LocalizedGTheory».«degreeZeroComparison» : _root_.«KTheoryFoundations».«Specs».«D05Localized».«DegreeZeroComparison».{v8_closure_9e7d9659682ae038_u0} :=
  @_root_.«KTheoryFoundations».«LocalizedGTheory».«degreeZeroComparison_conditional».{v8_closure_9e7d9659682ae038_u0} (@_root_.«KTheoryFoundations».«QuillenLocalization».«boundaryNatural».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«localization».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«pairActionExists».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«serreNaturality».{v8_closure_9e7d9659682ae038_u0})
theorem _root_.«KTheoryFoundations».«LocalizedGTheory».«localizationSequence» : _root_.«KTheoryFoundations».«Specs».«D05Localized».«LocalizationSequence».{v8_closure_9e7d9659682ae038_u0} :=
  @_root_.«KTheoryFoundations».«LocalizedGTheory».«localizationSequence_conditional».{v8_closure_9e7d9659682ae038_u0} (@_root_.«KTheoryFoundations».«QuillenLocalization».«boundaryNatural».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«localization».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«pairActionExists».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«serreNaturality».{v8_closure_9e7d9659682ae038_u0})
theorem _root_.«KTheoryFoundations».«LocalizedGTheory».«principalSequence» : _root_.«KTheoryFoundations».«Specs».«D05Localized».«PrincipalSequence».{v8_closure_9e7d9659682ae038_u0} :=
  @_root_.«KTheoryFoundations».«LocalizedGTheory».«principalSequence_conditional».{v8_closure_9e7d9659682ae038_u0} (@_root_.«KTheoryFoundations».«QuillenLocalization».«boundaryNatural».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«localization».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«pairActionExists».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«serreNaturality».{v8_closure_9e7d9659682ae038_u0})
theorem _root_.«KTheoryFoundations».«LocalizedGTheory».«quotientComparison» : _root_.«KTheoryFoundations».«Specs».«D05Localized».«QuotientComparison».{v8_closure_9e7d9659682ae038_u0} :=
  @_root_.«KTheoryFoundations».«LocalizedGTheory».«quotientComparison_conditional».{v8_closure_9e7d9659682ae038_u0} (@_root_.«KTheoryFoundations».«QuillenLocalization».«boundaryNatural».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«localization».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«pairActionExists».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«serreNaturality».{v8_closure_9e7d9659682ae038_u0})
theorem _root_.«KTheoryFoundations».«LocalizedGTheory».«regularComparison» : _root_.«KTheoryFoundations».«Specs».«D05Localized».«RegularComparison».{v8_closure_9e7d9659682ae038_u0} :=
  @_root_.«KTheoryFoundations».«LocalizedGTheory».«regularComparison_conditional».{v8_closure_9e7d9659682ae038_u0} (@_root_.«KTheoryFoundations».«QuillenLocalization».«boundaryNatural».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«localization».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«pairActionExists».{v8_closure_9e7d9659682ae038_u0}) (@_root_.«KTheoryFoundations».«QuillenLocalization».«serreNaturality».{v8_closure_9e7d9659682ae038_u0})
