import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
import Mathlib.Algebra.Category.ModuleCat.AB
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.RegularTraceUnit
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.ModuleShiftGeneration
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RegularStalkDetection
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry
open SchemeFoundations.LineBundleSpecs
open Scheme.Modules
open GeoVolumeTwo.ClosedCoinduction
open Specs.SchemeFoundations.LocallyFreeDualTensorHom (tensorLeft)
universe u
noncomputable section
namespace GeoVolumeTwo.RegularEvaluation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] HasDerivedCategory.standard

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  {D : Z.Modules} {N : X.Modules} {U : X.Opens}
open DerivedCategory ClosedDerivedPullback CategoryTheory.Functor
variable [PreservesFiniteColimits (pushforward i)]
section Tests
open CategoryTheory.Pretriangulated HomologicalComplex
variable {C : Type (u+1)} [Category.{u} C] [Abelian C] {G : C}

abbrev probe (G : C) (n : ℤ) := Q.obj ((single C (.up ℤ) n).obj G)

end Tests
section Stalks
open LinearAlgebraicGroups.FlatCohomology
open private moduleStalk moduleStalkAdjunction moduleStalk_germ_smul moduleStalk_representatives
  moduleStalk_map_forget from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback

variable {Y : Scheme.{u}}
local instance stalkAdj (y : Y) : (stalk y).IsLeftAdjoint := (moduleStalkAdjunction y).isLeftAdjoint
local instance stalkAdd (y : Y) : (stalk y).Additive := by
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts (stalk y)
  exact Functor.additive_of_preservesBinaryBiproducts _
local instance stalkLim (y : Y) : PreservesFiniteLimits (stalk y) := by
  have := Functor.preservesHomology_of_preservesMonos_and_cokernels (stalk y)
  exact Functor.preservesFiniteLimits_of_preservesHomology _

abbrev fiber (y : Y) := (stalk y).mapDerivedCategory

theorem isoOfFibers {A B : DerivedCategory Y.Modules} (f : A ⟶ B)
    (h : ∀ y : Y, IsIso ((fiber y).map f)) : IsIso f := by
  let q := HomotopyCategory.quotient Y.Modules (ComplexShape.up ℤ)
  let g := Qh.mapArrow.objPreimage (Arrow.mk f)
  let a := q.mapArrow.objPreimage g
  let e : Arrow.mk (Q.map a.hom) ≅ Arrow.mk f :=
    ((Functor.mapArrowFunctor _ _).mapIso (quotientCompQhIso Y.Modules)).symm.app a ≪≫
      Qh.mapArrow.mapIso (q.mapArrow.objObjPreimageIso g) ≪≫ Qh.mapArrow.objObjPreimageIso _
  apply ((MorphismProperty.isomorphisms _).arrow_iso_iff e).mp
  apply (isIso_Q_map_iff_quasiIso _ a.hom).mpr
  apply quasiIso_of_stalk
  intro y
  have ht : IsIso ((Q ⋙ fiber y).map a.hom) :=
    ((MorphismProperty.isomorphisms _).arrow_iso_iff ((fiber y).mapArrow.mapIso e)).mpr (h y)
  rw [NatIso.isIso_map_iff (stalk y).mapDerivedCategoryFactors a.hom,
    Functor.comp_map, isIso_Q_map_iff_quasiIso] at ht
  exact ht

variable (z : Z)
abbrev restrictAt := ModuleCat.restrictScalars.{u,u,u} (i.stalkMap z).hom

def pushGerm (M : Z.Modules) :
    (stalk (i z)).obj ((pushforward i).obj M) ⟶ (restrictAt i z).obj ((stalk z).obj M) := by
  let G := (pushforward i).obj M
  let b := M.presheaf.stalkPushforward Ab i.base z
  refine ModuleCat.ofHom (X := (stalk (i z)).obj G) (Y := (restrictAt i z).obj ((stalk z).obj M))
    { toFun := fun x => b x
      map_add' := fun x y => (ConcreteCategory.hom b).map_add x y
      map_smul' := ?_ }
  intro r m
  obtain ⟨U,hU,a,x,rfl,rfl⟩ := moduleStalk_representatives (i z) G r m
  have hb (y : Γ(G,U)) : b (G.presheaf.germ U (i z) hU y) =
      M.presheaf.germ (i ⁻¹ᵁ U) z hU y :=
    ConcreteCategory.congr_hom (TopCat.Presheaf.stalkPushforward_germ Ab i.base M.presheaf U z hU) y
  let := ((stalk z).obj M).isModule
  change b (X.presheaf.germ U (i z) hU a • (show (stalk (i z)).obj G from G.presheaf.germ U (i z) hU x)) =
    i.stalkMap z (X.presheaf.germ U (i z) hU a) •
      (show (stalk z).obj M from b (G.presheaf.germ U (i z) hU x))
  rw [← moduleStalk_germ_smul,hb,hb,i.germ_stalkMap_apply]
  exact moduleStalk_germ_smul z M _ hU (i.app U a) x

instance pushGermIso (M : Z.Modules) : IsIso (pushGerm i z M) := by
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    Ab i.isClosedEmbedding.isInducing M.presheaf z
  exact ConcreteCategory.bijective_of_isIso (M.presheaf.stalkPushforward Ab i.base z)

def stalkPush : pushforward i ⋙ stalk (i z) ≅ stalk z ⋙ restrictAt i z :=
  NatIso.ofComponents (fun M => asIso (pushGerm i z M)) (by
    intro M N f
    apply (forget₂ _ Ab).map_injective
    change (TopCat.Presheaf.stalkFunctor Ab (i z)).map ((pushforward i).map f).mapPresheaf ≫
        N.presheaf.stalkPushforward Ab i.base z =
      M.presheaf.stalkPushforward Ab i.base z ≫
        (TopCat.Presheaf.stalkFunctor Ab z).map f.mapPresheaf
    apply ((pushforward i).obj M).presheaf.stalk_hom_ext
    intro V h
    have hb (L : Z.Modules) : ((pushforward i).obj L).presheaf.germ V (i z) h ≫
        L.presheaf.stalkPushforward Ab i.base z = L.presheaf.germ (i ⁻¹ᵁ V) z h :=
      TopCat.Presheaf.stalkPushforward_germ Ab i.base L.presheaf V z h
    rw [TopCat.Presheaf.stalkFunctor_map_germ_assoc, hb N, ← Category.assoc, hb M,
      TopCat.Presheaf.stalkFunctor_map_germ]
    rfl)

abbrev forgetAt := (restrictAt i z).mapDerivedCategory

def derivedStalkPush :
    (pushforward i).mapDerivedCategory ⋙ fiber (i z) ≅ fiber z ⋙ forgetAt i z := by
  let e := mapHomologicalComplexCompIso (stalkPush i z) (.up ℤ) ≪≫
    (mapHomologicalComplexCompIso (Iso.refl (stalk z ⋙ restrictAt i z)) (.up ℤ)).symm
  let b : Q ⋙ (pushforward i).mapDerivedCategory ⋙ fiber (i z) ≅
      Q ⋙ fiber z ⋙ forgetAt i z :=
    isoWhiskerRight (pushforward i).mapDerivedCategoryFactors (fiber (i z)) ≪≫
    isoWhiskerLeft ((pushforward i).mapHomologicalComplex (.up ℤ))
      (stalk (i z)).mapDerivedCategoryFactors ≪≫
    isoWhiskerRight e Q ≪≫
    isoWhiskerLeft (stalkComplex z) (restrictAt i z).mapDerivedCategoryFactors.symm ≪≫
    isoWhiskerRight (stalk z).mapDerivedCategoryFactors.symm (forgetAt i z)
  exact (Localization.whiskeringLeftFunctor' Q
    (HomologicalComplex.quasiIso Z.Modules (.up ℤ)) _).preimageIso b

variable {A : DerivedCategory Z.Modules} {B : DerivedCategory X.Modules}

lemma ringSeparator (A : Type u) [CommRing A] : IsSeparator (ModuleCat.of A A) := by
  intro M N f g h
  simp only [ObjectProperty.singleton_iff, forall_eq'] at h
  ext x
  have he := h (ModuleCat.ofHom (LinearMap.toSpanSingleton A M x))
  simpa using ConcreteCategory.congr_hom he (1 : A)

/-- It suffices to test evaluation on shifts of one copy of the local ring. -/
def isProbe (T : DerivedCategory (ModuleCat.{u} (Z.presheaf.stalk z))) : Prop :=
  let L := ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z)
  ∃ n, T = probe L n ∨ T = (probe L n)⟦(-1 : ℤ)⟧

/-- The map from cohomology over the source local ring to derived Hom over
the ambient local ring, induced by a given trace. -/
def localUniversal (t : (pushforward i).mapDerivedCategory.obj A ⟶ B) : Prop :=
  ∀ T : DerivedCategory (ModuleCat.{u} (Z.presheaf.stalk z)), isProbe z T →
    Function.Bijective (fun f : T ⟶ (fiber z).obj A =>
      (forgetAt i z).map f ≫ (derivedStalkPush i z).inv.app A ≫ (fiber (i z)).map t)

end Stalks
end GeoVolumeTwo.RegularEvaluation
namespace GeoVolumeTwo.RegularEvaluation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 500000
attribute [local instance] HasDerivedCategory.standard
open DerivedCategory ClosedDerivedPullback CategoryTheory.Functor
attribute [local instance] stalkAdj stalkAdd stalkLim
section Skyscrapers
open LinearAlgebraicGroups.FlatCohomology
open private moduleStalkAdjunction skyscraperModuleFunctor from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
variable {Y : Scheme.{u}} (y : Y)

abbrev skyModules := skyscraperModuleFunctor y
local instance skyRight : (skyModules y).IsRightAdjoint := (moduleStalkAdjunction y).isRightAdjoint
local instance skyAdd : (skyModules y).Additive := by
  let := preservesBinaryBiproducts_of_preservesBinaryProducts (skyModules y)
  exact Functor.additive_of_preservesBinaryBiproducts _
local instance skyColim : PreservesFiniteColimits (skyModules y) := by
  have : (skyModules y).PreservesEpimorphisms := by
    constructor
    intro M N p hp
    let S := SheafOfModules.forget Y.ringCatSheaf
    have : Epi (S.map ((skyModules y).map p)) :=
      PresheafOfModules.epi_of_surjective fun U => sky_surjective y p U.unop
    constructor
    intro L f g e
    apply S.map_injective
    rw [← cancel_epi (S.map ((skyModules y).map p)), ← S.map_comp, ← S.map_comp, e]
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (skyModules y)
  exact Functor.preservesFiniteColimits_of_preservesHomology _

local instance (U : Y.Opens) : Decidable (y ∈ U) := Classical.propDecidable _
open StalkSkyscraperPresheafAdjunctionAuxs

lemma skyCounit (M : ModuleCat.{u} (Y.presheaf.stalk y)) :
    IsIso ((moduleStalkAdjunction y).counit.app M) := by
  refine @isIso_of_reflects_iso _ _ _ _ _ _ _ (forget₂ _ Ab) ?_ inferInstance
  have eq : (forget₂ _ Ab).map ((moduleStalkAdjunction y).counit.app M) =
      (skyscraperPresheafStalkOfSpecializes y (AddCommGrpCat.of M) specializes_rfl).hom := by
    change fromStalk y (𝟙 (skyscraperPresheaf y (AddCommGrpCat.of M))) = _
    apply TopCat.Presheaf.stalk_hom_ext
    intro U hU
    rw [germ_fromStalk, germ_skyscraperPresheafStalkOfSpecializes_hom]
    exact Category.id_comp _
  rw [eq]
  infer_instance

abbrev skyDerived := (skyModules y).mapDerivedCategory

open Specs.DerivedFormalization.ScalarExtensionTransport (cochainAdjunction)
def fiberAdj : fiber y ⊣ skyDerived y := by
  letI : CatCommSq (stalkComplex y) Q Q (fiber y) :=
    ⟨(stalk y).mapDerivedCategoryFactors.symm⟩
  letI : CatCommSq ((skyModules y).mapHomologicalComplex (.up ℤ)) Q Q (skyDerived y) :=
    ⟨(skyModules y).mapDerivedCategoryFactors.symm⟩
  exact (cochainAdjunction (moduleStalkAdjunction y)).localization Q
    (HomologicalComplex.quasiIso _ (.up ℤ)) Q (HomologicalComplex.quasiIso _ (.up ℤ)) _ _

lemma fiberCounitQ (K : Ch (ModuleCat.{u} (Y.presheaf.stalk y))) :
    IsIso ((fiberAdj y).counit.app (Q.obj K)) := by
  unfold fiberAdj
  rw [Adjunction.localization_counit_app]
  have h (n : ℤ) : IsIso (((cochainAdjunction (moduleStalkAdjunction y)).counit.app K).f n) :=
    skyCounit y (K.X n)
  have := HomologicalComplex.Hom.isIso_of_components ((cochainAdjunction (moduleStalkAdjunction y)).counit.app K)
  infer_instance

instance fiberCounit : IsIso (fiberAdj y).counit := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro M
  let e := Q.objObjPreimageIso M
  have := fiberCounitQ y (Q.objPreimage M)
  rw [← isIso_comp_left_iff ((skyDerived y ⋙ fiber y).map e.hom), (fiberAdj y).counit.naturality]
  infer_instance
end Skyscrapers
section Local
variable {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
  {S : C ⥤ E} {U : E ⥤ C} (s : S ⊣ U) [IsIso s.counit]
  {T : D ⥤ H} {V : H ⥤ D} (t : T ⊣ V) [IsIso t.counit]
  {F : C ⥤ D} {R : D ⥤ C} (d : F ⊣ R)
  {G : E ⥤ H} (e : F ⋙ T ≅ S ⋙ G)

lemma localUnit (A : C) : IsIso (S.map (s.unit.app A)) :=
  isIso_of_comp_hom_eq_id _ (s.left_triangle_components A)

omit [IsIso s.counit] in
lemma localMaps {B : C} (h : IsIso (s.unit.app B)) (A : C) :
    Function.Bijective (fun f : A ⟶ B => S.map f) := by
  apply ((s.homEquiv A (S.obj B)).bijective.of_comp_iff' _).mp
  have eq : (s.homEquiv A (S.obj B)) ∘ (fun f : A ⟶ B => S.map f) =
      fun f => f ≫ s.unit.app B := by
    funext f
    exact (s.unit.naturality f).symm
  rw [eq]
  exact ⟨fun _ _ h => (cancel_mono _).mp h,fun f => ⟨f ≫ inv (s.unit.app B),by simp⟩⟩

omit [IsIso t.counit] in
include e t d in
lemma localRight {B : D} (h : IsIso (t.unit.app B)) :
    IsIso (s.unit.app (R.obj B)) := by
  let A := R.obj B
  let p : A ⟶ U.obj (S.obj A) := s.unit.app A
  have hp : IsIso (S.map p) := localUnit s A
  have he : IsIso (T.map (F.map p)) := by
    change IsIso ((F ⋙ T).map p)
    rw [NatIso.isIso_map_iff e p]
    exact G.map_isIso _
  obtain ⟨q,hq⟩ := (localMaps t h (F.obj (U.obj (S.obj A)))).surjective
    (inv (T.map (F.map p)) ≫ T.map (d.counit.app B))
  let r := d.homEquiv _ _ q
  have hr : p ≫ r = 𝟙 A := by
    rw [show r = d.homEquiv _ _ q from rfl, ← d.homEquiv_naturality_left (X := U.obj (S.obj A)) p q]
    apply (d.homEquiv _ _).symm.injective
    rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, F.map_id, Category.id_comp]
    apply (localMaps t h _).injective
    change T.map (F.map p ≫ q) = T.map (d.counit.app B)
    rw [T.map_comp, show T.map q = _ from hq, IsIso.hom_inv_id_assoc]
  refine ⟨⟨r,hr,?_⟩⟩
  have hl : IsIso (s.unit.app (U.obj (S.obj A))) :=
    isIso_of_comp_hom_eq_id _ (s.right_triangle_components _)
  apply (localMaps s hl _).injective
  change S.map (r ≫ p) = S.map (𝟙 _)
  rw [S.map_comp, S.map_id, ← cancel_epi (S.map p), ← Category.assoc,
    ← S.map_comp, hr, S.map_id A, Category.id_comp, Category.comp_id]

omit [IsIso t.counit] in
include s t in
lemma localCounit {B : D} (h : IsIso (t.unit.app B)) (W : E) :
    Function.Bijective (fun f : W ⟶ S.obj (R.obj B) =>
      G.map f ≫ e.inv.app _ ≫ T.map (d.counit.app B)) := by
  have hr := localRight s t d e h
  let A := U.obj W
  let j := s.counit.app W
  let l : (A ⟶ R.obj B) ≃ (W ⟶ S.obj (R.obj B)) :=
    (Equiv.ofBijective _ (localMaps s hr A)).trans
      (Iso.homCongr (asIso j) (Iso.refl _))
  let k : (F.obj A ⟶ B) ≃ (G.obj W ⟶ T.obj B) :=
    (Equiv.ofBijective _ (localMaps t h (F.obj A))).trans
      (Iso.homCongr (e.app A ≪≫ G.mapIso (asIso j)) (Iso.refl _))
  apply (Function.Bijective.of_comp_iff _ l.bijective).mp
  convert k.bijective.comp (d.homEquiv A B).symm.bijective using 1 <;> try rfl
  funext f
  change G.map (inv j ≫ S.map f ≫ 𝟙 _) ≫ e.inv.app _ ≫ T.map (d.counit.app B) =
    (G.map (inv j) ≫ e.inv.app A) ≫ T.map ((d.homEquiv A B).symm f) ≫ 𝟙 _
  have hn := e.inv.naturality f
  simp only [Functor.comp_map] at hn
  rw [Category.comp_id, G.map_comp, Category.assoc, ← Category.assoc (G.map (S.map f)),
    hn, Adjunction.homEquiv_counit, T.map_comp, Category.comp_id, Category.assoc, Category.assoc]
end Local

section Counit
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  [PreservesFiniteColimits (pushforward i)]
  {R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
  (d : (pushforward i).mapDerivedCategory ⊣ R) (z : Z)

/-- At a skyscraper target, all stalk tests of the derived counit are bijections
by the restriction-of-scalars square and the fully faithful skyscraper functor. -/
theorem skyUniversal (W : DerivedCategory (ModuleCat.{u} (X.presheaf.stalk (i z)))) :
    localUniversal i z (d.counit.app ((skyDerived (i z)).obj W)) := by
  intro T _
  have h : IsIso ((fiberAdj (i z)).unit.app ((skyDerived (i z)).obj W)) :=
    isIso_of_comp_hom_eq_id _ ((fiberAdj (i z)).right_triangle_components W)
  exact localCounit (fiberAdj z) (fiberAdj (i z)) d (derivedStalkPush i z) h T

theorem transportUniversal {A A' : DerivedCategory Z.Modules}
    {B B' : DerivedCategory X.Modules}
    {p : (pushforward i).mapDerivedCategory.obj A ⟶ B}
    {q : (pushforward i).mapDerivedCategory.obj A' ⟶ B'}
    (f : A ⟶ A') (g : B ⟶ B') (hf : IsIso ((fiber z).map f))
    (hg : IsIso ((fiber (i z)).map g))
    (sq : (pushforward i).mapDerivedCategory.map f ≫ q = p ≫ g)
    (hq : localUniversal i z q) : localUniversal i z p := by
  intro T hT
  let l := Iso.homCongr (Iso.refl T) (asIso ((fiber z).map f))
  let r := Iso.homCongr (Iso.refl ((forgetAt i z).obj T)) (asIso ((fiber (i z)).map g))
  apply (r.bijective.of_comp_iff' _).mp
  convert (hq T hT).comp l.bijective using 1
  funext x
  change 𝟙 _ ≫ (_ ≫ _ ≫ _) ≫ (fiber (i z)).map g =
    (forgetAt i z).map (𝟙 _ ≫ x ≫ (fiber z).map f) ≫
      (derivedStalkPush i z).inv.app A' ≫ (fiber (i z)).map q
  have hn := (derivedStalkPush i z).inv.naturality f
  simp only [Functor.comp_map] at hn
  rw [Category.id_comp, Category.id_comp, Functor.map_comp, Category.assoc,
    Category.assoc, Category.assoc, ← Category.assoc _ ((derivedStalkPush i z).inv.app A'),
    hn, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, sq]

theorem counitOfStalk (K : DerivedCategory X.Modules)
    (h : IsIso ((fiber z).map (R.map ((fiberAdj (i z)).unit.app K)))) :
    localUniversal i z (d.counit.app K) :=
  transportUniversal i z _ _ h (localUnit (fiberAdj (i z)) K)
    (d.counit.naturality _) (skyUniversal i d z _)
end Counit
open CategoryTheory.Pretriangulated
section Vanishing
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  [PreservesFiniteColimits (pushforward i)]
  {R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
  (d : (pushforward i).mapDerivedCategory ⊣ R) (z : Z)

def preservesVanishing : Prop :=
  ∀ K : DerivedCategory X.Modules, IsZero ((fiber (i z)).obj K) →
    IsZero ((fiber z).obj (R.obj K))

omit [IsClosedImmersion i] in
include d in
lemma rightStalkIso (h : preservesVanishing (R := R) i z)
    {K L : DerivedCategory X.Modules} (f : K ⟶ L)
    (hf : IsIso ((fiber (i z)).map f)) : IsIso ((fiber z).map (R.map f)) := by
  let := d.rightAdjointCommShift ℤ
  let := d.commShift_of_leftAdjoint ℤ
  let := d.isTriangulated_rightAdjoint
  obtain ⟨W,b,c,mem⟩ := distinguished_cocone_triangle f
  exact (Triangle.isZero₃_iff_isIso₁ _ ((fiber z).map_distinguished _
    (R.map_distinguished _ mem))).mp
    (h W ((Triangle.isZero₃_iff_isIso₁ _ ((fiber (i z)).map_distinguished _ mem)).mpr hf))

theorem counitOfVanishing (h : preservesVanishing (R := R) i z)
    (K : DerivedCategory X.Modules) :
    localUniversal i z (d.counit.app K) :=
  counitOfStalk i d z K (rightStalkIso i d z h _ (localUnit (fiberAdj (i z)) K))
end Vanishing
namespace InjectiveModel
section DerivedAdjoint
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) (G : D ⥤ C) [F.Additive] [G.Additive]
  [PreservesFiniteColimits F] [PreservesFiniteLimits F] (a : F ⊣ G)

omit [PreservesFiniteColimits F] [PreservesFiniteLimits F] in
/-- An additive adjunction acts on complexes degreewise. -/
def onComplexes :
    F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) :=
  Specs.DerivedFormalization.ScalarExtensionTransport.cochainAdjunction a

omit [PreservesFiniteColimits F] [PreservesFiniteLimits F] in
theorem transposeHomotopy {K : CochainComplex C ℤ} {I : CochainComplex D ℤ}
    (f g : K ⟶ (G.mapHomologicalComplex (.up ℤ)).obj I)
    (h : Homotopy (((onComplexes F G a).homEquiv K I).symm f)
      (((onComplexes F G a).homEquiv K I).symm g)) : Nonempty (Homotopy f g) := by
  let e := (onComplexes F G a).homEquiv K I
  have h' : Homotopy (e (e.symm f)) (e (e.symm g)) :=
    (G.mapHomotopy h).compLeft ((onComplexes F G a).unit.app K)
  simpa only [Equiv.apply_symm_apply] using (show Nonempty (Homotopy (e (e.symm f))
    (e (e.symm g))) from ⟨h'⟩)

include a in
theorem preservesK (I : CochainComplex D ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective ((G.mapHomologicalComplex (.up ℤ)).obj I) where
  nonempty_homotopy_zero {K} f hK := by
    have h : ((F.mapHomologicalComplex (.up ℤ)).obj K).Acyclic :=
      fun n => ShortComplex.Exact.map (hK n) F
    apply transposeHomotopy F G a f 0
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
    exact CochainComplex.IsKInjective.homotopyZero (L := I) _ h

variable {A : Type*} [Category* A] [Abelian A]

def localizeToInjective (L I : CochainComplex A ℤ) [I.IsKInjective] :
    ((HomotopyCategory.quotient _ _).obj L ⟶ (HomotopyCategory.quotient _ _).obj I) ≃
    (Q.obj L ⟶ Q.obj I) :=
  (Equiv.ofBijective Qh.map (CochainComplex.IsKInjective.Qh_map_bijective _ I)).trans
    (Iso.homCongr ((quotientCompQhIso A).app L) ((quotientCompQhIso A).app I))

theorem localizeToInjective_map {L I : CochainComplex A ℤ} [I.IsKInjective] (p : L ⟶ I) :
    localizeToInjective L I ((HomotopyCategory.quotient _ _).map p) = Q.map p := by
  change (quotientCompQhIso A).inv.app L ≫ Qh.map ((HomotopyCategory.quotient _ _).map p) ≫
    (quotientCompQhIso A).hom.app I = _
  rw [quotientCompQhIso_hom_naturality]
  simp

theorem ontoQ {L I : CochainComplex A ℤ} [I.IsKInjective] (u : Q.obj L ⟶ Q.obj I) :
    ∃ f : L ⟶ I, Q.map f = u := by
  obtain ⟨v, rfl⟩ := (localizeToInjective L I).surjective u
  obtain ⟨f, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective v
  exact ⟨f, (localizeToInjective_map f).symm⟩

theorem equalQ {L I : CochainComplex A ℤ} [I.IsKInjective] (p q : L ⟶ I) :
    Q.map p = Q.map q ↔ Nonempty (Homotopy p q) := by
  rw [← localizeToInjective_map p, ← localizeToInjective_map q, Equiv.apply_eq_iff_eq]
  exact ⟨fun h => ⟨HomotopyCategory.homotopyOfEq _ _ h⟩,
    fun ⟨h⟩ => HomotopyCategory.eq_of_homotopy _ _ h⟩

/-- At a K-injective target, the localized chain-level counit represents
morphisms out of the derived functor. -/
def evaluation (I : CochainComplex D ℤ) :
    F.mapDerivedCategory.obj (Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj I)) ⟶ Q.obj I :=
  F.mapDerivedCategoryFactors.hom.app _ ≫ Q.map ((onComplexes F G a).counit.app I)

theorem evaluation_bijective_complex (K : CochainComplex C ℤ)
    (I : CochainComplex D ℤ) [I.IsKInjective] :
    Function.Bijective (fun f : Q.obj K ⟶ Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj I) =>
      F.mapDerivedCategory.map f ≫ evaluation F G a I) := by
  let L : CochainComplex C ℤ := (G.mapHomologicalComplex (.up ℤ)).obj I
  have hL : L.IsKInjective := preservesK F G a I
  let e := (onComplexes F G a).homEquiv K I
  have calcEval (p : K ⟶ L) :
      F.mapDerivedCategory.map (Q.map p) ≫ evaluation F G a I =
        F.mapDerivedCategoryFactors.hom.app K ≫ Q.map (e.symm p) := by
    dsimp only [evaluation, e]
    rw [Adjunction.homEquiv_counit, Functor.map_comp,
      F.mapDerivedCategoryFactors_hom_naturality_assoc]
  constructor
  · intro f g h
    obtain ⟨p,rfl⟩ := ontoQ (I := L) f
    obtain ⟨q,rfl⟩ := ontoQ (I := L) g
    change F.mapDerivedCategory.map (Q.map p) ≫ evaluation F G a I =
      F.mapDerivedCategory.map (Q.map q) ≫ evaluation F G a I at h
    rw [calcEval, calcEval, cancel_epi] at h
    exact (equalQ p q).mpr (transposeHomotopy F G a p q
      ((equalQ (e.symm p) (e.symm q)).mp h).some)
  · intro v
    obtain ⟨p,hp⟩ := ontoQ (I := I) (F.mapDerivedCategoryFactors.inv.app K ≫ v)
    refine ⟨Q.map (e p), ?_⟩
    exact (calcEval (e p)).trans (by rw [Equiv.symm_apply_apply, hp, Iso.hom_inv_id_app_assoc])

theorem evaluation_bijective (T : DerivedCategory C) (I : CochainComplex D ℤ)
    [I.IsKInjective] :
    Function.Bijective (fun f : T ⟶ Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj I) =>
      F.mapDerivedCategory.map f ≫ evaluation F G a I) := by
  let e := Q.objObjPreimageIso T
  let l := Iso.homCongr e.symm (Iso.refl (Q.obj ((G.mapHomologicalComplex (.up ℤ)).obj I)))
  let r := Iso.homCongr (F.mapDerivedCategory.mapIso e) (Iso.refl (Q.obj I))
  convert (r.bijective.comp ((evaluation_bijective_complex F G a _ I).comp l.bijective)) using 1
  funext f
  change _ = F.mapDerivedCategory.map e.inv ≫
    (F.mapDerivedCategory.map (e.hom ≫ f ≫ 𝟙 _) ≫ evaluation F G a I) ≫ 𝟙 _
  rw [Category.comp_id, Category.comp_id, ← Functor.map_comp_assoc,
    Iso.inv_hom_id_assoc]
theorem modelIso {R : DerivedCategory D ⥤ DerivedCategory C}
    (d : F.mapDerivedCategory ⊣ R) (I : CochainComplex D ℤ) [I.IsKInjective] :
    IsIso ((d.homEquiv _ _) (evaluation F G a I)) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  convert (d.homEquiv T (Q.obj I)).bijective.comp (evaluation_bijective F G a T I) using 1
  funext f
  exact (d.homEquiv_naturality_left f (evaluation F G a I)).symm

end DerivedAdjoint
end InjectiveModel
section Reduction
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  [PreservesFiniteColimits (pushforward i)]
  {R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
  (d : (pushforward i).mapDerivedCategory ⊣ R) (z : Z)

local instance hAdd : (H i).Additive := (adj i).right_adjoint_additive

include d in
theorem vanishingOfInjectives
    (h : ∀ (I : CochainComplex X.Modules ℤ) [I.IsKInjective],
      IsZero ((fiber (i z)).obj (Q.obj I)) →
      IsZero ((fiber z).obj (Q.obj (((H i).mapHomologicalComplex (.up ℤ)).obj I)))) :
    preservesVanishing (R := R) i z := by
  intro K hK
  obtain ⟨I,f,hf,hI⟩ := SheafKInjective.existsReplacement X (Q.objPreimage K)
  have := (isIso_Q_map_iff_quasiIso _ f).mpr hf
  let e : K ≅ Q.obj I := (Q.objObjPreimageIso K).symm ≪≫ asIso (Q.map f)
  have := InjectiveModel.modelIso _ _ (adj i) d I
  let p := asIso (d.homEquiv _ _ (InjectiveModel.evaluation _ _ (adj i) I))
  exact (h I (hK.of_iso ((fiber (i z)).mapIso e.symm))).of_iso
    ((fiber z).mapIso (R.mapIso e ≪≫ p.symm))
end Reduction
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs HomologicalComplex
section Internal
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
  [PreservesFiniteColimits (pushforward i)]
  {R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
  (d : (pushforward i).mapDerivedCategory ⊣ R) (z : Z)

def coinductionHom : H i ⋙ pushforward i ≅ internalHomFunctor ((pushforward i).obj (unit Z)) :=
  let e := ((tensorAdj (unit Z)).ofNatIsoLeft (unitIso Z)).rightAdjointUniq Adjunction.id
  isoWhiskerLeft (H i) ((Functor.leftUnitor _).symm ≪≫
    isoWhiskerRight e.symm (pushforward i)) ≪≫
      descentIso i (unit Z) ≪≫ rawIso _

attribute [local instance] tensorAdditive hAdd
local instance internalAdd {Y : Scheme.{u}} (A : Y.Modules) :
    (internalHomFunctor A).Additive :=
  ((tensorAdj A).ofNatIsoRight (rawIso A)).right_adjoint_additive

def vanishesAt {Y : Scheme.{u}} (y : Y) (I : CochainComplex Y.Modules ℤ) : Prop :=
  ∀ n, IsZero ((stalk y).obj (I.homology n))

lemma fiberZero {Y : Scheme.{u}} (y : Y) (I : CochainComplex Y.Modules ℤ) :
    IsZero ((fiber y).obj (Q.obj I)) ↔ vanishesAt y I := by
  let L := (stalkComplex y).obj I
  let e : (fiber y).obj (Q.obj I) ≅ Q.obj L := (stalk y).mapDerivedCategoryFactors.app I
  let t (n : ℤ) : (DerivedCategory.homologyFunctor _ n).obj (Q.obj L) ≅
      (stalk y).obj (I.homology n) :=
    (homologyFunctorFactors _ n).app L ≪≫ (I.sc n).mapHomologyIso (stalk y)
  constructor
  · intro h n
    exact ((DerivedCategory.homologyFunctor _ n).map_isZero (h.of_iso e.symm)).of_iso (t n).symm
  · intro h
    have hq : QuasiIso (0 : L ⟶ L) := by
      rw [quasiIso_iff]
      intro n
      have hz : IsZero (L.homology n) := (h n).of_iso ((I.sc n).mapHomologyIso (stalk y))
      rw [quasiIsoAt_iff_isIso_homologyMap, hz.eq_of_src (homologyMap (0 : L ⟶ L) n) (𝟙 _)]
      infer_instance
    have hi := (isIso_Q_map_iff_quasiIso _ _).mpr hq
    rw [Functor.map_zero] at hi
    apply IsZero.of_iso _ e
    rw [IsZero.iff_id_eq_zero, ← cancel_mono (0 : Q.obj L ⟶ Q.obj L)]
    simp

include d in
theorem vanishingOfInternalHom
    (h : ∀ (I : CochainComplex X.Modules ℤ) [I.IsKInjective], vanishesAt (i z) I →
      vanishesAt (i z) (((internalHomFunctor ((pushforward i).obj (unit Z))).mapHomologicalComplex
        (.up ℤ)).obj I)) :
    preservesVanishing (R := R) i z := by
  apply vanishingOfInjectives i d z
  intro I hI h0
  rw [fiberZero] at h0 ⊢
  intro n
  let J := ((H i).mapHomologicalComplex (.up ℤ)).obj I
  let e := (mapHomologicalComplexCompIso (coinductionHom i) (.up ℤ)).app I
  have hz : IsZero ((restrictAt i z).obj ((stalk z).obj (J.homology n))) :=
    (h I h0 n).of_iso (((stalkPush i z).app (J.homology n)).symm ≪≫
      (stalk (i z)).mapIso (((J.sc n).mapHomologyIso (pushforward i)).symm ≪≫
        (HomologicalComplex.homologyFunctor _ _ n).mapIso e))
  rw [IsZero.iff_id_eq_zero]
  apply (restrictAt i z).map_injective
  exact hz.eq_of_src _ _
end Internal
namespace FreeHom
open Specs.SchemeFoundations.DerivedSheafHomResolutions
open SchemeFoundations.DerivedSheafHom.Resolutions
open private coefficient coefficientCongr hom_zero_source freeBiproduct biproductComparison
  free_coefficient_exact total singleDegreeIso translateDegree projection hom_map_zero_left
  totalSequence totalSequence_shortExact from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomResolutions
attribute [local instance] Abelian.hasFiniteBiproducts
variable {X : Scheme.{u}} (x : X) {H : InternalMaps.{u}} (S : SignedModel H)

def FreeTerm (A : X.Modules) : Prop :=
  (∃ ι : Type u, Finite ι ∧ Nonempty (A ≅ SheafOfModules.free ι)) ∨ IsZero A

theorem coefficientVanish (H : InternalMaps.{u}) (A : X.Modules) (h : FreeTerm A)
    (I : Complex X) (hi : vanishesAt x I) :
    vanishesAt x (((coefficient H A).mapHomologicalComplex (.up ℤ)).obj I) := by
  intro n
  rcases h with ⟨ι,hiι,⟨e⟩⟩ | h
  · classical
    let := Fintype.ofFinite ι
    let F := coefficient H (SheafOfModules.free (R := X.ringCatSheaf) ι)
    let : F.PreservesHomology := free_coefficient_exact H X ι
    let b := (NatIso.mapHomologicalComplex (coefficientCongr H e) (.up ℤ)).app I
    let c := coefficientCongr H (freeBiproduct X ι) ≪≫ biproductComparison H X ι
    let D := (Functor.const (Discrete ι)).obj (I.homology n)
    have hz : IsZero (limit (D ⋙ stalk x)) := by
      rw [IsZero.iff_id_eq_zero]
      apply limit.hom_ext
      intro j
      exact (hi n).eq_of_tgt _ _
    exact hz.of_iso ((stalk x).mapIso ((HomologicalComplex.homologyFunctor _ _ n).mapIso b ≪≫
      (I.sc n).mapHomologyIso F ≪≫ c.app (I.homology n)) ≪≫ preservesLimitIso (stalk x) D)
  · exact (stalk x).map_isZero (ShortComplex.isZero_homology_of_isZero_X₂
      ((((coefficient H A).mapHomologicalComplex (.up ℤ)).obj I).sc n)
      (hom_zero_source H h (I.X n)))

def singleComparison (A I : Complex X) (a : ℤ) (ha : ∀ j, j ≠ a → IsZero (A.X j)) :
    total S A I ≅ (((coefficient H (A.X a)).mapHomologicalComplex (.up ℤ)).obj I).restriction
      (translateDegree a) := by
  refine HomologicalComplex.Hom.isoOfComponents (singleDegreeIso S A I a ha) ?_
  intro r s hrs
  have hd := S.differential A I r s hrs a (a + s) rfl
  dsimp only at hd
  rw [(ha (a+1) (by omega)).eq_of_tgt (A.d a (a+1)) 0, hom_map_zero_left, comp_zero,
    smul_zero, add_zero] at hd
  exact hd.symm

lemma singleVanish (A I : Complex X) (a : ℤ) (ha : ∀ j, j ≠ a → IsZero (A.X j))
    (h : FreeTerm (A.X a)) (hi : vanishesAt x I) : vanishesAt x (total S A I) := by
  intro n
  let E := translateDegree a
  let J := ((coefficient H (A.X a)).mapHomologicalComplex (.up ℤ)).obj I
  have hr : (ComplexShape.up ℤ).Rel (n - 1) n := show n - 1 + 1 = n by omega
  have hs : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  let t := J.restrictionHomologyIso E (n - 1) n (n + 1)
    (ComplexShape.prev_eq' _ hr) (ComplexShape.next_eq' _ hs) rfl rfl rfl
    (ComplexShape.prev_eq' _ (E.rel hr)) (ComplexShape.next_eq' _ (E.rel hs))
  exact (coefficientVanish x H _ h I hi (E.f n)).of_iso ((stalk x).mapIso
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso (singleComparison S A I a ha) ≪≫ t))

open AdvancedHomologicalAlgebra.AcyclicTermComparison

lemma cutFree (A : Complex X) (h : ∀ p, FreeTerm (A.X p))
    (P : ℤ → Prop) [DecidablePred P] (j : ℤ) : FreeTerm ((brutalCut A P).X j) := by
  by_cases hj : P j
  · let e := brutalCutXIso A P j hj
    rcases h j with ⟨ι,hι,⟨b⟩⟩ | hz
    · exact Or.inl ⟨ι,hι,⟨e ≪≫ b⟩⟩
    · exact Or.inr (hz.of_iso e)
  · exact Or.inr (brutalCut_isZero_X A P j hj)

/-- A finite free complex in the first input of signed Hom detects only
the coefficient stalk, even with unbounded coefficients. -/
theorem boundedVanish (I : Complex X) (hi : vanishesAt x I)
    (n : ℕ) (a : ℤ) (A : Complex X) [A.IsStrictlyGE a] [A.IsStrictlyLE (a + n)]
    (h : ∀ p, FreeTerm (A.X p)) : vanishesAt x (total S A I) := by
  induction n generalizing a A with
  | zero =>
    refine singleVanish x S A I a ?_ (h a) hi
    intro j hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · exact A.isZero_of_isStrictlyGE a j hj
    · exact A.isZero_of_isStrictlyLE (a + (0 : ℕ)) j (by omega)
  | succ n ih =>
    let B := brutalCut A (fun p => a + 1 ≤ p)
    let C := brutalCut A (fun p => p < a + 1)
    have hb : B.IsStrictlyLE (a + 1 + n) := by
      rw [show a + 1 + (n : ℤ) = a + (n.succ : ℕ) by omega]
      unfold B
      infer_instance
    have hl : vanishesAt x (total S C I) := by
      refine singleVanish x S C I a ?_ (cutFree A h _ a) hi
      intro j hj
      by_cases ht : j < a + 1
      · exact (A.isZero_of_isStrictlyGE a j (by omega)).of_iso
          (brutalCutXIso A (fun p => p < a + 1) j ht)
      · exact brutalCut_isZero_X A _ j ht
    have hu := ih (a + 1) B (cutFree A h _)
    have he := totalSequence_shortExact S (brutalCutSequence A (a+1)) I
      (brutalCutSplitting A (a+1))
    intro j
    exact ((he.homology_exact₂ j).map (stalk x)).isZero_of_both_isZero (hl j) (hu j)
end FreeHom

namespace ChartHom
open Specs.SchemeFoundations.DerivedSheafHom
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
open SchemeFoundations.AffineRegularImmersionKoszulModel
open SchemeFoundations.DerivedSheafHom.LocalizedModels
open private chartFactor restrictEquivalence freeTildeIso smallMaps restrictTotal from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AffineRegularImmersionKoszulModel
variable {Z X : Scheme.{u}} {i : Z ⟶ X} {U : X.affineOpens}
  {H : InternalMaps.{u}} (S : SignedModel H)

theorem injOpen (V : X.Opens) (I : Complex X) [I.IsKInjective] :
    ((onOpenComplex V).obj I).IsKInjective := by
  obtain ⟨L,⟨d⟩,hl,hc⟩ := SchemeFoundations.DerivedSheafHom.extensionByZeroExact X V
  have := d.left_adjoint_additive
  exact InjectiveModel.preservesK L _ d I

theorem injChart (V : X.affineOpens) (I : Complex X) [I.IsKInjective] :
    CochainComplex.IsKInjective ((restrictComplex V).obj I) := by
  obtain ⟨L,⟨d⟩,hl,hc⟩ := SchemeFoundations.DerivedSheafHom.extensionByZeroExact X V.1
  let J := Scheme.Modules.restrictFunctor V.2.isoSpec.inv
  have : J.IsEquivalence := restrictEquivalence V.2.isoSpec.symm
  let a := (J.asEquivalence.symm.toAdjunction.comp d).ofNatIsoRight (chartFactor V).symm
  have := a.left_adjoint_additive
  exact InjectiveModel.preservesK _ _ a I

lemma replaceSource {A B : Complex X} (f : B ⟶ A) [QuasiIso f]
    (I : Complex X) [I.IsKInjective] : QuasiIso (totalMap S f (𝟙 I)) := by
  apply quasiIsoOfSections
  intro V
  have := injOpen V I
  apply (quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (S.sectionIso V A I) (S.sectionIso V B I)
      (S.section_naturality V f (𝟙 I)).symm)).mpr
  exact ordinaryMapQuasiIso ((onOpenComplex V).map f) ((onOpenComplex V).map (𝟙 I))

open AdvCommAlg.Koszul AdvCommAlg.Koszul.SelfDuality
lemma freeTerms (B : Presentation i U) (p : ℤ) : FreeHom.FreeTerm ((koszul B).X p) := by
  let L := ((tilde.functor (A U)).mapHomologicalComplex (.down ℕ)).obj (listComplex B.generators)
  by_cases h : ∃ j, ComplexShape.embeddingDownNat.f j = p
  · obtain ⟨j,hj⟩ := h
    obtain ⟨_,_,_,hf,_⟩ := SchemeFoundations.RegularKoszulResolution.finiteFreeResolution
      B.generators B.regular
    have := (hf j).1
    have := (hf j).2
    obtain ⟨n,e⟩ := freeTildeIso ((listComplex B.generators).X j)
    exact Or.inl ⟨ULift.{u} (Fin n), inferInstance, ⟨L.extendXIso _ hj ≪≫ e⟩⟩
  · exact Or.inr (HomologicalComplex.isZero_extend_X L _ p (not_exists.mp h))

abbrev smaller : Specs.SchemeFoundations.DerivedSheafHomResolutions.SignedModel (smallMaps H) :=
  ⟨S.total, S.degreeIso, S.differential, S.map_degree⟩

lemma chartZero [IsClosedImmersion i] (B : Presentation i U) (x : chart U)
    (I : Complex X) [I.IsKInjective] (hi : vanishesAt x ((restrictComplex U).obj I)) :
    vanishesAt x ((restrictComplex U).obj (totalObj S (singleZero (closedUnit i)) I)) := by
  obtain ⟨a⟩ := augmentation i U B
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := a.bounded
  let J := (restrictComplex U).obj I
  have hJ := injChart U I
  have := a.quasiIso
  let f := totalMap S a.map (𝟙 J)
  have hq : QuasiIso f := replaceSource S a.map J
  have ht := (koszul B).isStrictlyLE_of_le r (l + (r-l).toNat) (by omega)
  have h := FreeHom.boundedVanish x (smaller S) J hi (r-l).toNat l (koszul B) (freeTerms B)
  intro n
  have := (quasiIsoAt_iff_isIso_homologyMap f n).mp (inferInstance : QuasiIsoAt f n)
  exact (h n).of_iso ((stalk x).mapIso
    ((HomologicalComplex.homologyFunctor _ _ n).mapIso (restrictTotal S U _ _) ≪≫
      asIso (HomologicalComplex.homologyMap f n)))

lemma stalkForget (x : X) (M : X.Modules) :
    IsZero ((stalk x).obj M) ↔ IsZero (M.presheaf.stalk x) := by
  let F := forget₂ (ModuleCat.{u} (X.presheaf.stalk x)) Ab
  refine ⟨fun h => F.map_isZero h,fun h => ?_⟩
  rw [IsZero.iff_id_eq_zero]
  apply F.map_injective
  exact h.eq_of_src _ _

lemma chartVanish (V : X.affineOpens) (x : chart V) (I : Complex X) :
    vanishesAt x ((restrictComplex V).obj I) ↔ vanishesAt (V.2.fromSpec x) I := by
  unfold vanishesAt
  apply forall_congr'
  intro n
  rw [stalkForget, stalkForget]
  let e := (Scheme.Modules.toPresheaf (chart V) ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso
    ((I.sc n).mapHomologyIso (restrict V)) ≪≫
    (Scheme.Modules.restrictStalkNatIso V.2.fromSpec x).app (I.homology n)
  exact ⟨fun h => h.of_iso e.symm, fun h => h.of_iso e⟩

open SchemeFoundations.DerivedSheafHom.Resolutions
open private coefficient coefficientCongr translateDegree map_on_section hom_ext_sections from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.DerivedSheafHomResolutions
open SchemeFoundations.FiniteLocallyFreeDualTensorSpecs
attribute [local instance] internalAdd
def coeffIso (H : InternalMaps.{u}) (M : X.Modules) :
    coefficient (smallMaps H) M ≅ internalHomFunctor M :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro A B g
    refine (Category.comp_id ((coefficient (smallMaps H) M).map g)).trans (Eq.trans ?_ (Category.id_comp ((internalHomFunctor M).map g)).symm)
    apply hom_ext_sections
    intro V s
    exact (map_on_section (smallMaps H) (𝟙 M) g V s).trans
      (SchemeFoundations.FiniteLocallyFreeDualTensor.mapInternalHom_section (𝟙 M) g V s).symm)

include S in
lemma ofSingle (x : X) (M : X.Modules) (I : Complex X)
    (h : vanishesAt x (totalObj S (singleZero M) I)) :
    vanishesAt x (((internalHomFunctor M).mapHomologicalComplex (.up ℤ)).obj I) := by
  let E := translateDegree 0
  let J := ((coefficient (smallMaps H) ((singleZero M).X 0)).mapHomologicalComplex (.up ℤ)).obj I
  let b := FreeHom.singleComparison (smaller S) (singleZero M) I 0
    (HomologicalComplex.isZero_single_obj_X _ _ M)
  let c := (NatIso.mapHomologicalComplex (coefficientCongr (smallMaps H)
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M) ≪≫ coeffIso H M) (.up ℤ)).app I
  intro n
  have hr : (ComplexShape.up ℤ).Rel (n - 1) n := show n - 1 + 1 = n by omega
  have hs : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
  have he (j : ℤ) : E.f j = j := zero_add _
  let t := J.restrictionHomologyIso E (n - 1) n (n + 1)
    (ComplexShape.prev_eq' _ hr) (ComplexShape.next_eq' _ hs) (he _) (he _) (he _)
    (ComplexShape.prev_eq' _ hr) (ComplexShape.next_eq' _ hs)
  let F := HomologicalComplex.homologyFunctor X.Modules (.up ℤ) n
  exact (h n).of_iso ((stalk x).mapIso (F.mapIso b ≪≫ t ≪≫ F.mapIso c)).symm
end ChartHom

open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart)

theorem regularVanishing {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [PreservesFiniteColimits (pushforward i)]
    {R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
    (d : (pushforward i).mapDerivedCategory ⊣ R) (z : Z) {c : ℕ}
    (B : RegularChart i c) (hz : i z ∈ B.U.1) :
    preservesVanishing (R := R) i z := by
  apply vanishingOfInternalHom i d z
  intro I hI hi
  obtain ⟨⟨H,S,_⟩⟩ := SchemeFoundations.DerivedSheafHom.construction.{u}
  apply ChartHom.ofSingle S
  have hx : i z ∈ Set.range B.U.2.fromSpec := by rwa [B.U.2.range_fromSpec]
  obtain ⟨x,hx⟩ := hx
  rw [← hx] at hi ⊢
  exact (ChartHom.chartVanish B.U x _).mp
    (ChartHom.chartZero S (i := i) (U := B.U) ⟨B.generators,B.ideal_eq,B.regular⟩
      x I ((ChartHom.chartVanish B.U x I).mpr hi))

theorem regularCounit {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [PreservesFiniteColimits (pushforward i)]
    {R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
    (d : (pushforward i).mapDerivedCategory ⊣ R) (z : Z) {c : ℕ}
    (B : RegularChart i c) (hz : i z ∈ B.U.1) (K : DerivedCategory X.Modules) :
    localUniversal i z (d.counit.app K) := by
  exact counitOfVanishing i d z (regularVanishing i d z B hz) K

open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart)
section LeftLocal
open HomologicalComplex
open SchemeFoundations.LineBundles (tensorRestrictIso tensorUnitLeft)
open private tensorRight from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FiniteLocallyFreeDualTensor
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [PreservesFiniteColimits (pushforward i)]
    {P R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
    (a : P ⊣ (pushforward i).mapDerivedCategory)
    (d : (pushforward i).mapDerivedCategory ⊣ R) (z : Z)

lemma zeroViaMap {C : Type*} [Category* C] [HasZeroMorphisms C] (M : C)
    (h : IsIso (0 : M ⟶ M)) : IsZero M := by
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (0 : M ⟶ M)]
  simp

omit [IsClosedImmersion i] in
include a in
theorem leftVanish (K : DerivedCategory X.Modules)
    (h : IsZero ((fiber (i z)).obj K)) : IsZero ((fiber z).obj (P.obj K)) := by
  let L := Q.objPreimage K
  let J := (stalkComplex (i z)).obj (resK L)
  let e : Q.obj (resK L) ≅ K :=
    have := (isIso_Q_map_iff_quasiIso _ _).mpr (augmentation_quasiIso (generator_separates X) L)
    asIso (Q.map ((augmentation (generator X)).app L)) ≪≫ Q.objObjPreimageIso K
  have hz : IsZero (Q.obj J) := h.of_iso
    (((stalk (i z)).mapDerivedCategoryFactors.app (resK L)).symm ≪≫ (fiber (i z)).mapIso e)
  have hq : QuasiIso (0 : J ⟶ J) := by
    apply (isIso_Q_map_iff_quasiIso _ _).mp
    rw [hz.eq_of_src (Q.map _) (𝟙 _)]
    infer_instance
  have := stalk_projective (i z) L
  have he := (CochainComplex.IsKProjective.quasiIso_iff (0 : J ⟶ J)).mp hq
  let E := ModuleCat.extendScalars.{u,u,u} (i.stalkMap z).hom
  have : E.IsLeftAdjoint := (ModuleCat.extendRestrictScalarsAdj (i.stalkMap z).hom).isLeftAdjoint
  have : E.Additive := by
    let := preservesBinaryBiproducts_of_preservesBinaryCoproducts E
    exact Functor.additive_of_preservesBinaryBiproducts E
  have hi := (isIso_Q_map_iff_quasiIso _ _).mpr
    (homotopyEquivalences_le_quasiIso _ _ _ (E.homotopyEquivalences_mapHomologicalComplex_map _ he))
  rw [Functor.map_zero, Functor.map_zero] at hi
  exact (zeroViaMap _ hi).of_iso ((fiber z).mapIso
    (P.mapIso (Q.objObjPreimageIso K).symm ≪≫ (resolutionComparison i a).app L) ≪≫
    (stalk z).mapDerivedCategoryFactors.app _ ≪≫ Q.mapIso ((pullStalkIso i z).app (resK L)))

theorem lineStalk (D M : Z.Modules) (hD : IsLineBundle D)
    (h : IsZero ((stalk z).obj M)) : IsZero ((stalk z).obj ((tensorLeft D).obj M)) := by
  obtain ⟨U,hz,⟨e⟩⟩ := hD z
  let x : U.toScheme := ⟨z,hz⟩
  let N := M.restrict U.ι
  let b : (tensor D M).restrict U.ι ≅ N :=
    tensorRestrictIso U.ι D M ≪≫ (tensorRight N).mapIso e ≪≫ tensorUnitLeft N
  rw [ChartHom.stalkForget] at h ⊢
  exact h.of_iso (((restrictStalkNatIso U.ι x).app (tensor D M)).symm ≪≫
    (Scheme.Modules.toPresheaf U.toScheme ⋙ TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).mapIso b ≪≫
    (restrictStalkNatIso U.ι x).app M)

variable (D : Z.Modules) [(tensorLeft D).Additive] [PreservesFiniteLimits (tensorLeft D)]
    [PreservesFiniteColimits (tensorLeft D)] (c : ℕ)

lemma tensorVanish (hD : IsLineBundle D) (K : DerivedCategory Z.Modules)
    (h : IsZero ((fiber z).obj K)) :
    IsZero ((fiber z).obj ((tensorLeft D).mapDerivedCategory.obj K)) := by
  let L := Q.objPreimage K
  let e := Q.objObjPreimageIso K
  have hz := (fiberZero z L).mp (h.of_iso ((fiber z).mapIso e))
  apply IsZero.of_iso _ ((fiber z).mapIso
    ((tensorLeft D).mapDerivedCategory.mapIso e.symm ≪≫ (tensorLeft D).mapDerivedCategoryFactors.app L))
  apply (fiberZero z _).mpr
  intro n
  exact (lineStalk z D _ hD (hz n)).of_iso ((stalk z).mapIso ((L.sc n).mapHomologyIso (tensorLeft D)))

open CategoryTheory.Pretriangulated
omit [IsClosedImmersion i] in
include a in
lemma twistStalkIso (hD : IsLineBundle D) {K L : DerivedCategory X.Modules}
    (f : K ⟶ L) (hf : IsIso ((fiber (i z)).map f)) :
    IsIso ((fiber z).map ((twist D c P).map f)) := by
  let := a.leftAdjointCommShift ℤ
  let := a.commShift_of_rightAdjoint ℤ
  let := a.isTriangulated_leftAdjoint
  obtain ⟨W,b,g,mem⟩ := distinguished_cocone_triangle f
  have hz := leftVanish i a z W
    ((Triangle.isZero₃_iff_isIso₁ _ ((fiber (i z)).map_distinguished _ mem)).mpr hf)
  have ht := tensorVanish z D hD _ hz
  have hi : IsIso ((fiber z).map ((tensorLeft D).mapDerivedCategory.map (P.map f))) := (Triangle.isZero₃_iff_isIso₁ _ ((fiber z).map_distinguished _
    ((tensorLeft D).mapDerivedCategory.map_distinguished _ (P.map_distinguished _ mem)))).mp ht
  apply (NatIso.isIso_map_iff ((fiber z).commShiftIso (-(c : ℤ)))
    ((tensorLeft D).mapDerivedCategory.map (P.map f))).mpr
  exact (shiftFunctor _ (-(c : ℤ))).map_isIso _


omit [IsClosedImmersion i] in
include a d in
lemma testOnSky (hD : IsLineBundle D) (hR : preservesVanishing (R := R) i z)
    (η : twist D c P ⟶ R)
    (h : ∀ W, IsIso ((fiber z).map (η.app ((skyDerived (i z)).obj W))))
    (K : DerivedCategory X.Modules) : IsIso ((fiber z).map (η.app K)) := by
  let f := (fiberAdj (i z)).unit.app K
  have hf := localUnit (fiberAdj (i z)) K
  have h₁ := twistStalkIso i a z D c hD f hf
  have h₂ := rightStalkIso i d z hR f hf
  have h₃ := h ((fiber (i z)).obj K)
  have eq := congrArg (fiber z).map (η.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at eq
  simp only [Functor.id_obj, Functor.comp_obj] at eq
  rw [← (IsIso.comp_inv_eq _).mpr eq]
  infer_instance
end LeftLocal

end GeoVolumeTwo.RegularEvaluation

namespace GeoVolumeTwo.RegularEvaluation
open DerivedCategory ClosedDerivedPullback CategoryTheory.Functor
open CategoryTheory.Pretriangulated
open Specs.SchemeFoundations.RegularEmbeddingDualizingSheaf (RegularChart)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
attribute [local instance] HasDerivedCategory.standard stalkAdj stalkAdd stalkLim skyRight skyAdd skyColim
section UnitStalk
open LinearAlgebraicGroups.FlatCohomology
open private moduleStalk_germ_smul moduleStalk_representatives from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
variable {Y : Scheme.{u}} (y : Y)
def unitFiber : (stalk y).obj (unit Y) ≅ ModuleCat.of (Y.presheaf.stalk y) (Y.presheaf.stalk y) := by
  let e : (unit Y).presheaf.stalk y ≅
      (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab).obj (Y.presheaf.stalk y) :=
    colimit.isoColimitCocone
      ⟨_, isColimitOfPreserves (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab)
        (colimit.isColimit ((OpenNhds.inclusion y).op ⋙ Y.presheaf))⟩
  have hg (U : Y.Opens) (h : y ∈ U) (s : Γ(Y,U)) :
      e.hom ((unit Y).presheaf.germ U y h s) = Y.presheaf.germ U y h s := by
    have he : (unit Y).presheaf.germ U y h ≫ e.hom =
        (forget₂ CommRingCat RingCat ⋙ forget₂ RingCat Ab).map (Y.presheaf.germ U y h) :=
      colimit.isoColimitCocone_ι_hom (j := op (⟨U,h⟩ : OpenNhds y)) ..
    exact ConcreteCategory.congr_hom he s
  let l : ((stalk y).obj (unit Y)) ≃ₗ[Y.presheaf.stalk y] Y.presheaf.stalk y :=
    { e.addCommGroupIsoToAddEquiv with
      map_smul' := fun r m => by
        obtain ⟨U,h,a,b,rfl,rfl⟩ := moduleStalk_representatives y (unit Y) r m
        change e.hom (_ • (show (stalk y).obj (unit Y) from (unit Y).presheaf.germ U y h b)) =
          Y.presheaf.germ U y h a * (show Y.presheaf.stalk y from e.hom ((unit Y).presheaf.germ U y h b))
        rw [← moduleStalk_germ_smul,hg,hg]
        exact (Y.presheaf.germ U y h).hom.map_mul a b }
  exact l.toModuleIso
end UnitStalk
namespace Sums
open ModuleShiftGeneration Category
variable {A B : Type u} [CommRing A] [CommRing B] {J : Type u}

lemma model (Y : DA A) : ∃ K : ModuleShiftGeneration.Ch A, K.IsKProjective ∧ Nonempty (Q.obj K ≅ Y) := by
  let M := ModuleCat.of A A
  let K := Q.objPreimage Y
  have := (isIso_Q_map_iff_quasiIso _ _).mpr (augmentation_quasiIso (ringSeparator A) K)
  refine ⟨(resolution M).obj K, ?_, ⟨asIso (Q.map ((augmentation M).app K)) ≪≫ Q.objObjPreimageIso Y⟩⟩
  have h := resolution_projective (Adjunction.id (C := ModuleCat.{u} A)) M K
  exact (CochainComplex.isKProjective_iff_of_iso
    ((mapHomologicalComplexIdIso (ModuleCat.{u} A) (.up ℤ)).app _)).mp h

/-- For a map into a degreewise sum, some finite set of summands suffices to fix the map under every chain endomorphism fixing those summands. -/
def FiniteSupport (W : DA A) : Prop :=
  ∀ (J : Type u) (X : J → ModuleShiftGeneration.Ch A) (f : W ⟶ Q.obj (∐ X)),
    ∃ s : Finset J, ∀ p : ∐ X ⟶ ∐ X,
      (∀ j ∈ s, inc X j ≫ p = inc X j) → f ≫ Q.map p = f

/-- Choose K-projective models so the degreewise sum also computes the derived coproduct. -/
structure SumModel (Y : J → DA A) where
  c : Cofan Y
  hc : IsColimit c
  support : ∀ W, FiniteSupport W → ∀ f : W ⟶ c.pt,
    ∃ s : Finset J, ∀ p : c.pt ⟶ c.pt,
      (∀ j ∈ s, c.inj j ≫ p = c.inj j) → (∀ j, j ∉ s → c.inj j ≫ p = 0) → f ≫ p = f

def build (Y : J → DA A) : SumModel Y := by
  choose X hX e using fun j => model (Y j)
  let b (j : J) := (e j).some
  let c := Cofan.mk (Q.obj (∐ X)) (fun j => (b j).inv ≫ Q.map (inc X j))
  refine ⟨c, ?_, ?_⟩
  · refine Cofan.IsColimit.mk _ (fun t => Cofan.IsColimit.desc (qColimit X)
        (fun j => (b j).hom ≫ t.inj j)) ?_ ?_
    · intro t j
      simp only [c, cofan_mk_inj, assoc]
      erw [Cofan.IsColimit.fac (qColimit X), Iso.inv_hom_id_assoc]
    · intro t m hm
      apply Cofan.IsColimit.hom_ext (qColimit X)
      intro j
      rw [Cofan.IsColimit.fac, ← hm]
      simp [c,qSum]
  · intro W h f
    obtain ⟨s,hs⟩ := h J X f
    classical
    let q : ∐ X ⟶ ∐ X := Sigma.desc fun j => if j ∈ s then inc X j else 0
    have hq (j : J) : inc X j ≫ q = if j ∈ s then inc X j else 0 := Sigma.ι_comp_desc _ _
    refine ⟨s, fun p hp hz => ?_⟩
    have he : p = Q.map q := by
      apply qExt X
      intro j
      rw [← Q.map_comp, hq, ← cancel_epi (b j).inv, ← assoc]
      by_cases hj : j ∈ s
      · rw [ite_eq_left hj]
        exact hp j hj
      · rw [ite_eq_right hj,Q.map_zero,comp_zero]
        exact hz j hj
    rw [he]
    exact hs q fun j hj => by rw [hq,ite_eq_left hj]

section
variable {C : Type*} [Category* C] [Preadditive C] {Y : J → C} {c : Cofan Y}
  (hc : IsColimit c) [DecidableEq J]
def proj (j : J) : c.pt ⟶ Y j :=
  Cofan.IsColimit.desc hc fun k => if h : k = j then eqToHom (congrArg Y h) else 0

def partialSum {T : C} (s : Finset J) (g : ∀ j, Y j ⟶ T) : c.pt ⟶ T :=
  ∑ j ∈ s, proj hc j ≫ g j

lemma partialSum_eq {T : C} (s : Finset J) (g : ∀ j, Y j ⟶ T) (k : J) :
    c.inj k ≫ partialSum hc s g = if k ∈ s then g k else 0 := by
  rw [partialSum, Preadditive.comp_sum]
  by_cases hk : k ∈ s
  · rw [Finset.sum_eq_single_of_mem k hk, ite_eq_left hk]
    · simp [proj,Cofan.IsColimit.fac_assoc]
    · intro j _ h
      simp [proj,Cofan.IsColimit.fac_assoc,Ne.symm h]
  · rw [ite_eq_right hk]
    apply Finset.sum_eq_zero
    intro j hj
    have h : k ≠ j := by rintro rfl; exact hk hj
    simp [proj,Cofan.IsColimit.fac_assoc,h]
end

/-- Represent maps from the shifted ring into G by maps from a compact object. -/
structure Test (G : DA A ⥤ DA B) (j : ℤ) where
  W : DA A
  small : FiniteSupport W
  e : ∀ Y, (U B j ⟶ G.obj Y) ≃ (W ⟶ Y)
  nat : ∀ {Y Y'} (f : Y ⟶ Y') (g : U B j ⟶ G.obj Y),
    e Y' (g ≫ G.map f) = e Y g ≫ f

variable (G : DA A ⥤ DA B) [G.Additive] (test : ∀ j, Test G j)
    (small : ∀ j, FiniteSupport (U B j))
include test small in
/-- The comparison from the sum of the images is detected on shifted rings. Finite projections detect its kernel and lift every test map into the target. -/
lemma preserve (Y : J → DA A) : PreservesColimit (Discrete.functor Y) G := by
  classical
  let m := build Y
  let n := build fun j => G.obj (Y j)
  let q := Cofan.IsColimit.desc n.hc (fun j => G.map (m.c.inj j))
  have hq (j : J) : n.c.inj j ≫ q = G.map (m.c.inj j) := Cofan.IsColimit.fac n.hc _ _
  have iso : IsIso q := by
    apply single_iso
    · intro j f hf
      obtain ⟨s,hs⟩ := n.support _ (small j) f
      have hp (k : J) : q ≫ G.map (proj m.hc k) = proj n.hc k := by
        apply Cofan.IsColimit.hom_ext n.hc
        intro l
        rw [← assoc,hq,← G.map_comp]
        by_cases h : l = k
        · subst l; simp [proj]
        · simp [proj,h]
      rw [← hs (partialSum n.hc s n.c.inj) (fun k h => by rw [partialSum_eq,ite_eq_left h])
        (fun k h => by rw [partialSum_eq,ite_eq_right h]), partialSum, Preadditive.comp_sum]
      apply Finset.sum_eq_zero
      intro k _
      rw [← hp,← assoc,← assoc,hf,zero_comp,zero_comp]
    · intro j f
      let t := test j
      obtain ⟨s,hs⟩ := m.support _ t.small (t.e _ f)
      let p := partialSum m.hc s m.c.inj
      have he : f ≫ G.map p = f := by
        apply (t.e _).injective
        rw [t.nat]
        exact hs p (fun k h => by rw [partialSum_eq,ite_eq_left h])
          (fun k h => by rw [partialSum_eq,ite_eq_right h])
      refine ⟨f ≫ ∑ k ∈ s, G.map (proj m.hc k) ≫ n.c.inj k, ?_⟩
      rw [assoc,Preadditive.sum_comp]
      simp_rw [assoc,hq,← G.map_comp]
      rw [← G.map_sum]
      exact he.symm
  apply preservesColimit_of_preserves_colimit_cocone m.hc
  refine (Cofan.isColimitMapCoconeEquiv G Y m.c).symm ?_
  exact IsColimit.ofIsoColimit n.hc (Cocone.ext (asIso q) (fun j => hq j.as))

include test small in
lemma preserves : PreservesColimitsOfShape (Discrete J) G where
  preservesColimit {K} := by
    have := preserve G test small (fun j => K.obj ⟨j⟩)
    exact preservesColimit_of_iso_diagram (K₁ := Discrete.functor fun j : J => K.obj ⟨j⟩) G (Discrete.natIso (fun j => Iso.refl (K.obj j)))

structure GoodTerm (M : ModuleCat.{u} A) : Prop where
  projective : Projective M
  finite : ∃ s : Finset M, ∀ {N : ModuleCat.{u} A} (f g : M ⟶ N), (∀ x ∈ s, f x = g x) → f = g

lemma goodZero {M : ModuleCat.{u} A} (h : IsZero M) : GoodTerm M :=
  ⟨⟨fun _ _ _ => ⟨0,h.eq_of_src _ _⟩⟩, ∅, fun _ _ _ => h.eq_of_src _ _⟩

lemma goodRing (A : Type u) [CommRing A] : GoodTerm (ModuleCat.of A A) := by
  refine ⟨inferInstance,{(1 : A)},fun f g h => ?_⟩
  exact ModuleCat.hom_ext (LinearMap.ext_ring (h 1 (by simp)))

lemma goodIso {M N : ModuleCat.{u} A} (e : M ≅ N) (h : GoodTerm N) : GoodTerm M := by
  classical
  obtain ⟨s,hs⟩ := h.finite
  have := h.projective
  refine ⟨Projective.of_iso e.symm h.projective,s.image e.inv,fun f g he => ?_⟩
  rw [← cancel_epi e.inv]
  exact hs _ _ fun x hx => he _ (Finset.mem_image_of_mem _ hx)

lemma compactElement {M : J → ModuleCat.{u} A} {c : Cofan M} (hc : IsColimit c)
    (x : c.pt) : ∃ s : Finset J, ∀ p : c.pt ⟶ c.pt,
      (∀ j ∈ s, c.inj j ≫ p = c.inj j) → p x = x := by
  classical
  let t := ModuleCat.coproductCoconeIsColimit M
  let e := t.coconePointUniqueUpToIso hc
  obtain ⟨y,rfl⟩ := (ModuleCat.epi_iff_surjective e.hom).mp inferInstance x
  change DirectSum J (fun i => M i) at y
  let l : DirectSum J (fun i => M i) →ₗ[A] c.pt := e.hom.hom
  change ∃ s : Finset J, ∀ p : c.pt ⟶ c.pt, _ → p.hom (l y) = l y
  induction y using DirectSum.induction_on with
  | zero => exact ⟨∅, fun _ _ => by simp⟩
  | of i y =>
    refine ⟨{i},fun p hp => ?_⟩
    have eq := hp i (by simp)
    have h : (ModuleCat.coproductCocone M).inj i ≫ e.hom = c.inj i :=
      t.comp_coconePointUniqueUpToIso_hom hc ⟨i⟩
    rw [← h, assoc] at eq
    exact ConcreteCategory.congr_hom eq y
  | add x y hx hy =>
    obtain ⟨s,hs⟩ := hx
    obtain ⟨t,ht⟩ := hy
    exact ⟨s ∪ t,fun p hp => by
      rw [_root_.map_add,_root_.map_add,hs p (fun i h => hp i (Finset.mem_union_left _ h)),
        ht p (fun i h => hp i (Finset.mem_union_right _ h))]⟩

lemma finiteBounded (K : ModuleShiftGeneration.Ch A) (l r : ℤ)
    [K.IsStrictlyGE l] [K.IsStrictlyLE r] (h : ∀ i, GoodTerm (K.X i)) :
    FiniteSupport (Q.obj K) := by
  classical
  have hp (i : ℤ) := (h i).projective
  have := CochainComplex.isKProjective_of_projective K r
  intro J X f
  obtain ⟨g,rfl⟩ := ModuleShiftGeneration.represent f
  choose t ht using fun i => (h i).finite
  choose s hs using fun i (x : K.X i) => compactElement (componentColimit X i) (g.f i x)
  refine ⟨(Finset.Icc l r).biUnion fun i => (t i).biUnion (s i), fun p he => ?_⟩
  rw [← Q.map_comp]
  congr 1
  apply HomologicalComplex.hom_ext
  intro i
  by_cases hi : i ∈ Finset.Icc l r
  · apply ht i
    intro x hx
    apply hs i x (p.f i)
    intro j hj
    exact congrArg (fun a => HomologicalComplex.Hom.f a i)
      (he j (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_biUnion.mpr ⟨x,hx,hj⟩⟩))
  · rw [Finset.mem_Icc] at hi
    by_cases a : i < l
    · exact (K.isZero_of_isStrictlyGE l i a).eq_of_src _ _
    · exact (K.isZero_of_isStrictlyLE r i (by omega)).eq_of_src _ _

lemma finiteRing (A : Type u) [CommRing A] (j : ℤ) : FiniteSupport (U A j) := by
  apply finiteBounded (S A j) j j
  intro i
  by_cases h : i = j
  · subst i
    exact goodIso (HomologicalComplex.singleObjXSelf _ _ _) (goodRing A)
  · exact goodZero (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)

lemma finiteIso {V W : DA A} (e : V ≅ W) (h : FiniteSupport W) : FiniteSupport V := by
  intro J X f
  obtain ⟨s,hs⟩ := h J X (e.inv ≫ f)
  refine ⟨s,fun p hp => ?_⟩
  rw [← cancel_epi e.inv, ← assoc,hs p hp]

lemma finiteShift (K : ModuleShiftGeneration.Ch A) (l r : ℤ)
    [K.IsStrictlyGE l] [K.IsStrictlyLE r] (h : ∀ i, GoodTerm (K.X i)) (a : ℤ) :
    FiniteSupport ((Q.obj K)⟦a⟧) := by
  have := K.isStrictlyLE_shift r a (r-a) (by omega)
  have := K.isStrictlyGE_shift l a (l-a) (by omega)
  exact finiteIso ((Q.commShiftIso a).symm.app K)
    (finiteBounded (K⟦a⟧) (l-a) (r-a) (fun i => h (i+a)))

lemma goodSum [Finite J] {Y : J → ModuleCat.{u} A} {c : Cofan Y} (hc : IsColimit c)
    (h : ∀ j, GoodTerm (Y j)) : GoodTerm c.pt := by
  classical
  let := Fintype.ofFinite J
  choose s hs using fun j => (h j).finite
  refine ⟨⟨?_⟩, Finset.univ.biUnion fun j => (s j).image (c.inj j), ?_⟩
  · intro M N f p hp
    have (j : J) := (h j).projective
    refine ⟨Cofan.IsColimit.desc hc (fun j => Projective.factorThru (c.inj j ≫ f) p), ?_⟩
    apply Cofan.IsColimit.hom_ext hc
    intro j
    rw [Cofan.IsColimit.fac_assoc,Projective.factorThru_comp]
  · intro N f g he
    apply Cofan.IsColimit.hom_ext hc
    intro j
    apply hs j
    intro x hx
    exact he _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_image_of_mem _ hx⟩)
end Sums
namespace Sums
open private restrictStalkLinearMap from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open SchemeFoundations.ChowCycleGroups
open LinearAlgebraicGroups.FlatCohomology
open private moduleStalk_germ_smul moduleStalk_representatives from MathGenome.Internal.LinearAlgebraicGroups.LinearAlgebraicGroups.Cohomology.FlatPullback
/-- The two stalk module structures agree on joint germ representatives. -/
lemma actionEq {T : Scheme.{u}} (x : T) (M : T.Modules) (a : T.presheaf.stalk x)
    (m : (stalk x).obj M) :
    (show (stalk x).obj M from a • m) =
      (show ModuleStalk M x from a • (show ModuleStalk M x from m)) := by
  obtain ⟨V,h,b,s,rfl,rfl⟩ := moduleStalk_representatives x M a m
  exact (moduleStalk_germ_smul x M V h b s).symm.trans
    (PresheafOfModules.germ_smul (R := T.presheaf) M.val x V h b s)
variable {Y X : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f] (y : Y)
abbrev scalar := ModuleCat.restrictScalars.{u,u,u} (f.stalkMap y).hom
def chartFiber (M : X.Modules) : (stalk (f y)).obj M ≅
    (scalar f y).obj ((stalk y).obj (M.restrict f)) := by
  let p := restrictStalkLinearMap f M y
  let q : (stalk (f y)).obj M ⟶ (scalar f y).obj ((stalk y).obj (M.restrict f)) :=
    ModuleCat.ofHom (X := (stalk (f y)).obj M) (Y := (scalar f y).obj ((stalk y).obj (M.restrict f)))
    { toFun := p, map_add' := p.map_add,
      map_smul' := fun a m =>
        (congrArg p (actionEq (f y) M a m)).trans ((p.map_smulₛₗ a m).trans
          (actionEq y (M.restrict f) (f.stalkMap y a) (p m)).symm) }
  have : IsIso q := (ConcreteCategory.isIso_iff_bijective q).mpr
    (ConcreteCategory.bijective_of_isIso ((restrictStalkNatIso f y).inv.app M))
  exact asIso q

local instance scalarEquiv : (scalar f y).IsEquivalence :=
  ModuleCat.restrictScalars_isEquivalence_of_ringEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv

abbrev chartStalk := stalk y ⋙ scalar f y

lemma chartGood {M : Y.Modules} (h : FreeHom.FreeTerm M) : GoodTerm ((chartStalk f y).obj M) := by
  rcases h with ⟨J,hJ,⟨e⟩⟩ | h
  · apply goodIso ((chartStalk f y).mapIso e)
    let d := SheafOfModules.freeCofan (R := Y.ringCatSheaf) J
    let hc := Cofan.isColimitMapCoconeEquiv (chartStalk f y) _ d
      (isColimitOfPreserves (chartStalk f y) (SheafOfModules.isColimitFreeCofan J))
    refine goodSum hc (fun _ => ?_)
    exact goodIso ((scalar f y).mapIso (unitFiber y) ≪≫
      ModuleCat.restrictScalarsIsoOfEquiv (asIso (f.stalkMap y)).commRingCatIsoToRingEquiv)
      (goodRing _)
  · exact goodZero ((chartStalk f y).map_isZero h)
open Specs.SchemeFoundations.AffineRegularImmersionKoszulModel
open SchemeFoundations.AffineRegularImmersionKoszulModel
open HomologicalComplex
/-- Take the stalk of the augmented Koszul complex and transport scalars along the open immersion. -/
lemma chartFinite {Z : Scheme.{u}} {i : Z ⟶ X} [IsClosedImmersion i]
    {V : X.affineOpens} (B : Presentation i V) (x : chart V) (j : ℤ) :
    FiniteSupport ((DerivedCategory.singleFunctor _ j).obj
      ((stalk (V.2.fromSpec x)).obj (closedUnit i))) := by
  obtain ⟨a⟩ := SchemeFoundations.AffineRegularImmersionKoszulModel.augmentation i V B
  obtain ⟨⟨l,hl⟩,⟨r,hr⟩⟩ := a.bounded
  let F := chartStalk V.2.fromSpec x
  let C := F.mapHomologicalComplex (.up ℤ)
  let K : CochainComplex _ ℤ := C.obj (koszul B)
  have hq := (isIso_Q_map_iff_quasiIso _ _).mpr a.quasiIso
  let e : Q.obj K ≅ (DerivedCategory.singleFunctor _ 0).obj
        ((stalk (V.2.fromSpec x)).obj (closedUnit i)) :=
    (F.mapDerivedCategoryFactors.app _).symm ≪≫
    F.mapDerivedCategory.mapIso (asIso (Q.map a.map)) ≪≫
    F.mapDerivedCategory.mapIso (Q.mapIso ((singleMapHomologicalComplex (restrict V) (.up ℤ) 0).app _)) ≪≫
    (F.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (chartFiber V.2.fromSpec x _).symm
  have hl' : K.IsStrictlyGE l := (K.isStrictlyGE_iff l).mpr fun n hn =>
    F.map_isZero ((koszul B).isZero_of_isStrictlyGE l n hn)
  have hr' : K.IsStrictlyLE r := (K.isStrictlyLE_iff r).mpr fun n hn =>
    F.map_isZero ((koszul B).isZero_of_isStrictlyLE r n hn)
  exact finiteIso (((DerivedCategory.singleFunctors _).shiftIso (-j) j 0 (neg_add_cancel _)).symm.app _ ≪≫
    (shiftFunctor _ (-j)).mapIso e.symm)
    (finiteShift K l r (fun n => chartGood _ _ (ChartHom.freeTerms B n)) (-j))
end Sums
section Signed
variable (C : Type*) [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Limits.HasZeroObject C] [Pretriangulated C]

def signIso {X Y : C} (e : X ≅ Y) (n : ℤ) : X ≅ Y where
  hom := n.negOnePow • e.hom
  inv := n.negOnePow • e.inv
  hom_inv_id := by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]
  inv_hom_id := by simp [Linear.units_smul_comp, Linear.comp_units_smul, smul_smul]

def signedInterchange (n a : ℤ) : shiftFunctor C a ⋙ shiftFunctor C n ≅
    shiftFunctor C n ⋙ shiftFunctor C a :=
  NatIso.ofComponents (fun X => signIso C ((shiftFunctorComm C n a).symm.app X) (a*n))
    (by intro X Y f; simp [signIso, Linear.units_smul_comp, Linear.comp_units_smul]; exact (shiftFunctorComm C n a).inv.naturality f)

/-- Commuting shifts of degrees a and n contributes the sign (-1)^(a*n). -/
local instance signed (n : ℤ) : (shiftFunctor C n).CommShift ℤ where
  commShiftIso := signedInterchange C n
  commShiftIso_zero := by
    apply Iso.ext_inv
    ext X
    simp [signedInterchange, signIso, shiftFunctorComm_zero_hom_app]
  commShiftIso_add a b := by
    apply Iso.ext_inv
    ext X
    simp only [signedInterchange, NatIso.ofComponents_inv_app, signIso,
      Iso.symm_inv, Iso.app_inv, CommShift.isoAdd_inv_app, Functor.comp_obj,
      Functor.map_units_smul, Linear.units_smul_comp, Linear.comp_units_smul,
      smul_smul, add_mul, Int.negOnePow_add]
    rw [← Category.assoc _ _ ((shiftFunctor C n).map _),
      ← Category.assoc, ← shiftFunctorComm_hom_app_comp_shift_shiftFunctorAdd_hom_app,
      Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, mul_comm (b*n).negOnePow]
    simp

local instance signedExact (n : ℤ) : (shiftFunctor C n).IsTriangulated where
  map_distinguished T h := by
    apply isomorphic_distinguished _ (Triangle.shift_distinguished T h n)
    refine Triangle.isoMk _ _ (Iso.refl _) (signIso C (Iso.refl _) n) (Iso.refl _) ?_ ?_ ?_
    all_goals simp [Triangle.shiftFunctor_eq, signIso, Linear.comp_units_smul,
      Linear.units_smul_comp, smul_smul, commShiftIso, signedInterchange]
    rw [← shiftFunctorComm_symm C n 1]; rfl
end Signed
attribute [local instance] signed signedExact
section
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
lemma leftOfRepresentable (F : C ⥤ D)
    (h : ∀ Y, ∃ (A : C) (p : F.obj A ⟶ Y), ∀ X : C,
      Function.Bijective (fun f : X ⟶ A => F.map f ≫ p)) : F.IsLeftAdjoint := by
  choose A p hp using h
  let e (X : C) (Y : D) : (F.obj X ⟶ Y) ≃ (X ⟶ A Y) :=
    (Equiv.ofBijective _ (hp Y X)).symm
  apply (Adjunction.adjunctionOfEquivRight e _).isLeftAdjoint
  intro X' X Y f g
  rw [← Equiv.eq_symm_apply]
  change _ = F.map (f ≫ e X Y g) ≫ p Y
  rw [F.map_comp, Category.assoc]
  exact congrArg (F.map f ≫ ·) ((e X Y).symm_apply_apply g).symm

/-- A left adjoint inverting localization units remains a left adjoint on local objects. -/
lemma localLeft {S : C ⥤ E} {U : E ⥤ C} (s : S ⊣ U) [IsIso s.counit]
    (F : C ⥤ D) [F.IsLeftAdjoint] (h : ∀ A, IsIso (F.map (s.unit.app A))) :
    (U ⋙ F).IsLeftAdjoint := by
  let d := Adjunction.ofIsLeftAdjoint F
  apply leftOfRepresentable
  intro Y
  let B := F.rightAdjoint.obj Y
  let p := s.unit.app B
  let q := inv (F.map p) ≫ d.counit.app Y
  refine ⟨S.obj B, q, fun W => ?_⟩
  let l := s.homEquiv (U.obj W) (S.obj B)
  let e := Iso.homCongr (asIso (s.counit.app W)).symm (Iso.refl (S.obj B))
  have hp : IsIso p := by
    let r := d.homEquiv _ _ q
    have hr : p ≫ r = 𝟙 B := by
      unfold r
      rw [← d.homEquiv_naturality_left, show F.map p ≫ q = d.counit.app Y by simp [q]]
      exact d.right_triangle_components Y
    have hs : IsIso (S.map p) := isIso_of_comp_hom_eq_id _ (s.left_triangle_components B)
    refine ⟨⟨r,hr,(s.homEquiv _ (S.obj B)).symm.injective ?_⟩⟩
    rw [← cancel_epi (S.map p), ← s.homEquiv_naturality_left_symm, ← s.homEquiv_naturality_left_symm]
    erw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  let t := Iso.homCongr (Iso.refl (U.obj W)) (asIso p).symm
  convert! (d.homEquiv _ Y).symm.bijective.comp (t.bijective.comp (l.bijective.comp e.bijective)) using 1
  funext f
  change F.map (U.map f) ≫ q = F.map (𝟙 _ ≫ l (s.counit.app W ≫ f ≫ 𝟙 _) ≫ inv p) ≫ _
  erw [Category.id_comp, Category.comp_id, show l (s.counit.app W ≫ f) = U.map f by
    simp [l, Adjunction.homEquiv_unit, ← Category.assoc], F.map_comp, F.map_inv, Category.assoc]
end
section Detection
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [PreservesFiniteColimits (pushforward i)]
    {P R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
    (a : P ⊣ (pushforward i).mapDerivedCategory)
    (d : (pushforward i).mapDerivedCategory ⊣ R) (z : Z)
    (D : Z.Modules) [(tensorLeft D).Additive] [PreservesFiniteLimits (tensorLeft D)]
    [PreservesFiniteColimits (tensorLeft D)] (c : ℕ)

lemma tensorDerivedLeft : (tensorLeft D).mapDerivedCategory.IsLeftAdjoint := by
  have := (tensorAdj D).right_adjoint_additive
  apply leftOfRepresentable
  intro Y
  obtain ⟨I,f,hf,hI⟩ := SheafKInjective.existsReplacement Z (Q.objPreimage Y)
  have := (isIso_Q_map_iff_quasiIso _ f).mpr hf
  let e := (asIso (Q.map f)).symm ≪≫ Q.objObjPreimageIso Y
  refine ⟨_, InjectiveModel.evaluation _ _ (tensorAdj D) I ≫ e.hom, fun A => ?_⟩
  convert! (Iso.homCongr (Iso.refl ((tensorLeft D).mapDerivedCategory.obj A)) e).bijective.comp
    (InjectiveModel.evaluation_bijective _ _ (tensorAdj D) A I) using 1
  funext g
  simp [Iso.homCongr]

include a d in
theorem detectAt (hD : IsLineBundle D) (B : RegularChart i c) (hz : i z ∈ B.U.1)
    (η : twist D c P ⟶ R)
    (h : ∀ j : ℤ, IsIso (η.app ((singleFunctor X.Modules j).obj (unit X))))
    (hr : ∀ J : Type u, PreservesColimitsOfShape (Discrete J)
      (skyDerived (i z) ⋙ R ⋙ fiber z))
    (K : DerivedCategory X.Modules) : IsIso ((fiber z).map (η.app K)) := by
  let := a.leftAdjointCommShift ℤ
  let := a.commShift_of_rightAdjoint ℤ
  let := a.isTriangulated_leftAdjoint
  let := d.rightAdjointCommShift ℤ
  let := d.commShift_of_leftAdjoint ℤ
  let := d.isTriangulated_rightAdjoint
  have := a.left_adjoint_additive
  have := d.right_adjoint_additive
  have := a.isLeftAdjoint
  have := tensorDerivedLeft D
  have := (fiberAdj z).isLeftAdjoint
  have hv := regularVanishing i d z B hz
  apply testOnSky i a d z D c hD hv η _ K
  let L := skyDerived (i z) ⋙ twist D c P ⋙ fiber z
  let G := skyDerived (i z) ⋙ R ⋙ fiber z
  have hl : L.IsLeftAdjoint :=
    localLeft (fiberAdj (i z)) (twist D c P ⋙ fiber z) fun A =>
      twistStalkIso i a z D c hD _ (localUnit (fiberAdj (i z)) A)
  let t : L ⟶ G := whiskerLeft _ (whiskerRight η _)
  suffices IsIso t from fun W => NatIso.isIso_app_of_isIso t W
  apply ModuleShiftGeneration.generatorTest _ _ L G t
  intro j
  let U := (singleFunctor X.Modules j).obj (unit X)
  let e := ((stalk (i z)).mapDerivedCategorySingleFunctor j).app (unit X) ≪≫
    (singleFunctor _ j).mapIso (unitFiber (i z))
  apply ModuleShiftGeneration.transfer t e
  let f := (fiberAdj (i z)).unit.app U
  have hf := localUnit (fiberAdj (i z)) U
  have h₁ := twistStalkIso i a z D c hD f hf
  have h₂ := rightStalkIso i d z hv f hf
  have h₃ : IsIso (η.app U) := h j
  have eq := congrArg (fiber z).map (η.naturality f)
  rw [Functor.map_comp, Functor.map_comp] at eq
  change IsIso ((fiber z).map (η.app _))
  simp only [Functor.id_obj, Functor.comp_obj] at eq
  erw [(IsIso.eq_inv_comp _).mpr eq]
  infer_instance
end Detection
namespace Sums
open ModuleShiftGeneration
variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [PreservesFiniteColimits (pushforward i)]
    {R : DerivedCategory X.Modules ⥤ DerivedCategory Z.Modules}
    (d : (pushforward i).mapDerivedCategory ⊣ R) (z : Z)

omit [PreservesFiniteColimits (pushforward i)] in
lemma compactProbe {c : ℕ} (B : RegularChart i c) (hz : i z ∈ B.U.1) (j : ℤ) :
    FiniteSupport ((forgetAt i z).obj (U (Z.presheaf.stalk z) j)) := by
  let e := ((restrictAt i z).mapDerivedCategorySingleFunctor j).app
    (ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z)) ≪≫
    (singleFunctor _ j).mapIso ((restrictAt i z).mapIso (unitFiber z).symm ≪≫
      (stalkPush i z).symm.app (unit Z))
  apply finiteIso e
  change FiniteSupport ((singleFunctor _ j).obj ((stalk (i z)).obj ((pushforward i).obj (unit Z))))
  have hx : i z ∈ Set.range B.U.2.fromSpec := by rwa [B.U.2.range_fromSpec]
  obtain ⟨x,hx⟩ := hx
  rw [← hx]
  exact chartFinite (i := i) (V := B.U) ⟨B.generators,B.ideal_eq,B.regular⟩ x j

/-- On skyscrapers the counit represents the local right adjoint on probes. -/
def skyTest {c : ℕ} (B : RegularChart i c) (hz : i z ∈ B.U.1) (j : ℤ) :
    Test (skyDerived (i z) ⋙ R ⋙ fiber z) j := by
  let T := U (Z.presheaf.stalk z) j
  let H := skyDerived (i z) ⋙ R ⋙ fiber z
  let t : H ⋙ forgetAt i z ⟶ 𝟭 _ :=
    whiskerLeft (skyDerived (i z) ⋙ R) (derivedStalkPush i z).inv ≫
    whiskerLeft (skyDerived (i z)) (whiskerRight d.counit (fiber (i z))) ≫
    (fiberAdj (i z)).counit
  have he (Y) : Function.Bijective (fun f : T ⟶ H.obj Y =>
      (forgetAt i z).map f ≫ t.app Y) := by
    let b := Iso.homCongr (Iso.refl ((forgetAt i z).obj T)) (asIso ((fiberAdj (i z)).counit.app Y))
    convert! b.bijective.comp (skyUniversal i d z Y T ⟨j,Or.inl rfl⟩) using 1
    funext f
    simp [b,Iso.homCongr,t]
  refine ⟨_, compactProbe i z B hz j, fun Y => Equiv.ofBijective _ (he Y), ?_⟩
  intro Y Y' g f
  change (forgetAt i z).map (f ≫ H.map g) ≫ t.app Y' =
    ((forgetAt i z).map f ≫ t.app Y) ≫ g
  rw [Functor.map_comp,Category.assoc,Category.assoc]
  exact congrArg ((forgetAt i z).map f ≫ ·) (t.naturality g)
end Sums

/-- Invertibility on all shifts of the structure sheaf detects invertibility for this comparison. -/
theorem detection : Specs.GeoVolumeTwo.RegularStalkDetection.detection.{u} := by
  intro Z X i _ c cover _ P R a d D hD _ _ _ _ η h
  have := d.right_adjoint_additive
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  apply isoOfFibers
  intro z
  obtain ⟨B,hz⟩ := cover z
  apply detectAt i a d z D c hD B hz η h _ K
  intro J
  exact Sums.preserves _ (Sums.skyTest i d z B hz) (Sums.finiteRing _)

end GeoVolumeTwo.RegularEvaluation
