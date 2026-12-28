import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.IndCompact
open CategoryTheory Limits Opposite
namespace JointFoundations.FND08
open Specs.JointFoundations.FND08 (indRestriction indFunctors)
noncomputable section
universe w u
namespace IndExtension
variable {A : Type w} [SmallCategory A] {κ : Cardinal.{w}} [Fact κ.IsRegular]
  {E : Type u} [Category.{w} E]

theorem filtered (P : CardinalInd A κ) : IsCardinalFiltered (Elements P.obj) κ :=
  (isCardinalInd_iff κ _).mp P.property

section
variable [HasCardinalFilteredColimits E κ] (F : A ⥤ E)

local instance stages (P : CardinalInd A κ) : HasColimitsOfShape (Elements P.obj) E :=
  letI := filtered P
  HasCardinalFilteredColimits.hasColimitsOfShape E κ _

abbrev value (P : CardinalInd A κ) := colimit (elementsProjection P.obj ⋙ F)

abbrev leg (P : CardinalInd A κ) {a : A} (x : P.obj.obj (op a)) :
    F.obj a ⟶ value F P := colimit.ι (elementsProjection P.obj ⋙ F) (element _ a x)

theorem ext (P : CardinalInd A κ) {e : E} {f g : value F P ⟶ e}
    (h : ∀ (a : A) (x : P.obj.obj (op a)), leg F P x ≫ f = leg F P x ≫ g) : f = g :=
  colimit.hom_ext (fun j => h j.unop.obj.unop j.unop.val)

theorem relation (P : CardinalInd A κ) {a b : A} (f : a ⟶ b) (x : P.obj.obj (op b)) :
    F.map f ≫ leg F P x = leg F P (P.obj.map f.op x) :=
  colimit.w (elementsProjection P.obj ⋙ F) (elementHom _ f rfl)

/-- A map to the presheaf of arrows into e supplies compatible legs on all elements. -/
def descend (P : CardinalInd A κ) {e : E} (t : P.obj ⟶ F.op ⋙ yoneda.obj e) :
    value F P ⟶ e :=
  colimit.desc (elementsProjection P.obj ⋙ F) {
    pt := e
    ι.app j := t.app _ j.unop.val
    ι.naturality i j f := by
      erw [Functor.const_obj_map, Category.comp_id]
      exact (t.naturality_apply f.unop.hom j.unop.val).symm.trans
        (congrArg (t.app _) f.unop.map_val) }

theorem fac (P : CardinalInd A κ) {e : E} (t : P.obj ⟶ F.op ⋙ yoneda.obj e)
    {a : A} (x : P.obj.obj (op a)) : leg F P x ≫ descend F P t = t.app _ x := by
  unfold leg descend
  rw [colimit.ι_desc]
  rfl

def transpose (P : CardinalInd A κ) {e : E} (f : value F P ⟶ e) :
    P.obj ⟶ F.op ⋙ yoneda.obj e where
  app a := ↾fun x => leg F P x ≫ f
  naturality a b g := by
    ext x
    exact (congrArg (· ≫ f) (relation F P g.unop x)).symm.trans
      (Category.assoc _ _ _)

def action {P Q : CardinalInd A κ} (g : P ⟶ Q) : value F P ⟶ value F Q :=
  descend F P (g.hom ≫ transpose F Q (𝟙 _))

theorem action_leg {P Q : CardinalInd A κ} (g : P ⟶ Q) {a : A} (x : P.obj.obj (op a)) :
    leg F P x ≫ action F g = leg F Q (g.hom.app _ x) :=
  (fac F P _ x).trans (Category.comp_id _)

def extend (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasCardinalFilteredColimits E κ] :
    CardinalInd A κ ⥤ E where
  obj := value F
  map := action F
  map_id P := ext F P fun _ x => (action_leg F (𝟙 P) x).trans (Category.comp_id _).symm
  map_comp {P Q R} g h := by
    apply ext F P
    intro a x
    rw [action_leg, ← Category.assoc, action_leg, action_leg]
    rfl

theorem transpose_action {P Q : CardinalInd A κ} (g : P ⟶ Q) {e : E}
    (f : value F Q ⟶ e) :
    transpose F P (action F g ≫ f) = g.hom ≫ transpose F Q f := by
  ext a x
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f) (action_leg F g x))

theorem transpose_inj (P : CardinalInd A κ) {e : E} :
    Function.Injective (fun f : value F P ⟶ e => transpose F P f) :=
  fun _ _ h => ext F P fun a x => ConcreteCategory.congr_hom (NatTrans.congr_app h (op a)) x

theorem transpose_descend (P : CardinalInd A κ) {e : E} (t : P.obj ⟶ F.op ⋙ yoneda.obj e) :
    transpose F P (descend F P t) = t := by
  ext a x
  exact fac F P t x

variable {J : Type w} [SmallCategory J] {D : J ⥤ CardinalInd A κ}

/-- Transpose the stage cocones so that descent takes place inside the presheaf category. -/
def convertCone (s : Cocone (D ⋙ extend F κ)) :
    Cocone (D ⋙ (IsCardinalInd A κ).ι) where
  pt := F.op ⋙ yoneda.obj s.pt
  ι.app i := transpose F _ (s.ι.app i)
  ι.naturality i j g := by
    erw [Functor.const_obj_map, Category.comp_id]
    exact (transpose_action F (D.map g) (s.ι.app j)).symm.trans
      (congrArg (transpose F (D.obj i)) (s.w g))

def preserve {c : Cocone D} (h : IsColimit ((IsCardinalInd A κ).ι.mapCocone c)) :
    IsColimit ((extend F κ).mapCocone c) where
  desc s := descend F c.pt (h.desc (convertCone F s))
  fac s i := by
    apply transpose_inj F (D.obj i)
    change transpose F _ (action F (c.ι.app i) ≫ descend F _ _) = _
    erw [transpose_action, transpose_descend]
    exact h.fac (convertCone F s) i
  uniq s m hm := by
    apply transpose_inj F c.pt
    change transpose F _ m = transpose F _ (descend F _ _)
    erw [transpose_descend]
    refine h.uniq (convertCone F s) (transpose F c.pt m) ?_
    intro i
    exact (transpose_action F (c.ι.app i) m).symm.trans
      (congrArg (transpose F (D.obj i)) (hm i))

theorem accessible : (extend F κ).IsCardinalAccessible κ where
  preservesColimitOfShape I _ _ := by
    have := cardinalIndClosed A κ
    have := (IsCardinalInd A κ).ι.preservesColimitsOfShape_of_isCardinalAccessible κ I
    exact ⟨fun {_} => ⟨fun h => ⟨preserve F (isColimitOfPreserves _ h)⟩⟩⟩


def counitMap (a : A) : value F ((cardinalIndYoneda A κ).obj a) ⟶ F.obj a :=
  descend F ((cardinalIndYoneda A κ).obj a) ((yonedaEquiv (F := F.op ⋙ yoneda.obj (F.obj a)) (X := a)).symm (𝟙 (F.obj a)))

theorem leg_counit {a b : A} (f : b ⟶ a) :
    leg F ((cardinalIndYoneda A κ).obj a) (a := b) f ≫ counitMap F (κ := κ) a = F.map f := by
  unfold counitMap
  erw [fac]
  exact Category.comp_id (F.map f)

def counit (a : A) : value F ((cardinalIndYoneda A κ).obj a) ≅ F.obj a where
  hom := counitMap F a
  inv := leg F ((cardinalIndYoneda A κ).obj a) (a := a) (𝟙 a)
  hom_inv_id := by
    apply ext F
    intro b f
    erw [← Category.assoc, leg_counit, Category.comp_id]
    have h := relation F ((cardinalIndYoneda A κ).obj a) (show b ⟶ a from f) (𝟙 a)
    change _ = leg F ((cardinalIndYoneda A κ).obj a) (a := b) (f ≫ 𝟙 a) at h
    exact h.trans (congrArg (fun g : b ⟶ a => leg F ((cardinalIndYoneda A κ).obj a) (a := b) g) (Category.comp_id _))
  inv_hom_id := (leg_counit F (κ := κ) (𝟙 a)).trans (F.map_id a)

def restrictionIso : cardinalIndYoneda A κ ⋙ extend F κ ≅ F :=
  NatIso.ofComponents (fun a => counit F a) (by
    intro a b f
    apply ext F ((cardinalIndYoneda A κ).obj a)
    intro d x
    change leg F _ x ≫ action F ((cardinalIndYoneda A κ).map f) ≫ counitMap F b =
      leg F _ x ≫ counitMap F a ≫ F.map f
    erw [← Category.assoc, action_leg, ← Category.assoc, leg_counit, leg_counit]
    exact F.map_comp (show d ⟶ a from x) f)
end


def point (P : CardinalInd A κ) {a : A} (x : P.obj.obj (op a)) :
    (cardinalIndYoneda A κ).obj a ⟶ P := ObjectProperty.homMk (yonedaEquiv.symm x)

theorem point_comp {P Q : CardinalInd A κ} (g : P ⟶ Q) {a : A} (x : P.obj.obj (op a)) :
    point P x ≫ g = point Q (g.hom.app _ x) :=
  (IsCardinalInd A κ).ι.map_injective (yonedaEquiv_symm_naturality_right a g.hom x)

theorem point_id (a : A) : point ((cardinalIndYoneda A κ).obj a) (a := a) (𝟙 a) = 𝟙 _ := by
  apply (IsCardinalInd A κ).ι.map_injective
  change (yonedaEquiv (F := yoneda.obj a) (X := a)).symm (𝟙 a) = 𝟙 (yoneda.obj a)
  exact yonedaEquiv.symm_apply_apply (𝟙 (yoneda.obj a))

/-- The canonical presentation in the full subcategory, with ordinary Yoneda legs. -/
def presentation (P : CardinalInd A κ) :
    Cocone (elementsProjection P.obj ⋙ cardinalIndYoneda A κ) where
  pt := P
  ι.app j := point P j.unop.val
  ι.naturality i j g := by
    erw [Functor.const_obj_map, Category.comp_id]
    apply (IsCardinalInd A κ).ι.map_injective
    exact (yonedaEquiv_symm_map g.unop.hom j.unop.val).symm.trans
      (congrArg yonedaEquiv.symm g.unop.map_val)

def presentationColimit (P : CardinalInd A κ) : IsColimit (presentation P) := by
  apply isColimitOfReflects (IsCardinalInd A κ).ι
  refine {
    desc := fun s => {
      app := fun a => ↾fun x => yonedaEquiv (s.ι.app (element P.obj a.unop x))
      naturality := ?_ }
    fac := ?_
    uniq := ?_ }
  · intro a b f
    ext x
    let g := elementHom P.obj (x := P.obj.map f x) (y := x) f.unop rfl
    exact (congrArg yonedaEquiv (s.w g)).symm.trans
      (yonedaEquiv_naturality (s.ι.app (element P.obj a.unop x)) f.unop).symm
  · intro s j
    apply yonedaEquiv.injective
    erw [yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  · intro s m h
    ext a x
    have e := congrArg yonedaEquiv (h (element P.obj a.unop x))
    change yonedaEquiv (yonedaEquiv.symm x ≫ m) = _ at e
    rw [yonedaEquiv_comp, Equiv.apply_symm_apply] at e
    exact e

variable {G H : (indFunctors A κ E).FullSubcategory}

def mapped (G : (indFunctors A κ E).FullSubcategory) (P : CardinalInd A κ) :
    IsColimit (G.obj.mapCocone (presentation P)) := by
  have : G.obj.IsCardinalAccessible κ := G.property
  have := filtered P
  have := G.obj.preservesColimitsOfShape_of_isCardinalAccessible κ (Elements P.obj)
  exact isColimitOfPreserves G.obj (presentationColimit P)

theorem mapped_ext (P : CardinalInd A κ) {e : E} {f g : G.obj.obj P ⟶ e}
    (h : ∀ (a : A) (x : P.obj.obj (op a)),
      G.obj.map (point P x) ≫ f = G.obj.map (point P x) ≫ g) : f = g :=
  (mapped G P).hom_ext fun j => h j.unop.obj.unop j.unop.val

variable (t : cardinalIndYoneda A κ ⋙ G.obj ⟶ cardinalIndYoneda A κ ⋙ H.obj)

def targetCone (P : CardinalInd A κ) :
    Cocone ((elementsProjection P.obj ⋙ cardinalIndYoneda A κ) ⋙ G.obj) where
  pt := H.obj.obj P
  ι.app j := t.app _ ≫ H.obj.map ((presentation P).ι.app j)
  ι.naturality i j g := by
    erw [Functor.const_obj_map, Category.comp_id, ← Category.assoc,
      t.naturality ((elementsProjection P.obj).map g), Category.assoc,
      ← H.obj.map_comp, (presentation P).w]

/-- Extend a transformation by descent along the preserved canonical presentation. -/
def component (P : CardinalInd A κ) : G.obj.obj P ⟶ H.obj.obj P :=
  (mapped G P).desc (targetCone t P)

theorem component_fac (P : CardinalInd A κ) {a : A} (x : P.obj.obj (op a)) :
    G.obj.map (point P x) ≫ component t P = t.app a ≫ H.obj.map (point P x) :=
  (mapped G P).fac (targetCone t P) (element P.obj a x)

def lift : G.obj ⟶ H.obj where
  app := component t
  naturality P Q g := by
    apply mapped_ext (G := G) P
    intro a x
    erw [← Category.assoc, ← G.obj.map_comp, point_comp, component_fac,
      ← Category.assoc, component_fac, Category.assoc, ← H.obj.map_comp, point_comp]

theorem lift_app (a : A) : (lift t).app ((cardinalIndYoneda A κ).obj a) = t.app a := by
  have h := component_fac t ((cardinalIndYoneda A κ).obj a) (a := a) (𝟙 a)
  erw [point_id, G.obj.map_id, H.obj.map_id, Category.id_comp, Category.comp_id] at h
  exact h

theorem faithful : (indRestriction A κ E).Faithful where
  map_injective {G H} f g h := by
    apply (indFunctors A κ E).ι.map_injective
    change f.hom = g.hom
    ext P
    apply mapped_ext (G := G) P
    intro a x
    rw [f.hom.naturality, g.hom.naturality]
    exact congrArg (· ≫ H.obj.map (point P x)) (NatTrans.congr_app h a)

theorem full : (indRestriction A κ E).Full where
  map_surjective {G H} t := by
    refine ⟨ObjectProperty.homMk (lift (G := G) (H := H) t), ?_⟩
    ext a
    exact lift_app (G := G) (H := H) t a

variable [HasCardinalFilteredColimits E κ]

def bundle (F : A ⥤ E) : (indFunctors A κ E).FullSubcategory :=
  ⟨extend F κ, accessible F⟩

theorem equivalence : (indRestriction A κ E).IsEquivalence :=
  ⟨faithful, full, ⟨fun F => ⟨bundle F, ⟨restrictionIso F⟩⟩⟩⟩

end IndExtension

open IndExtension

theorem indCompletion : Specs.JointFoundations.FND08.indCompletionType.{w,u} := by
  refine ⟨@isCardinalInd_iff, @cardinalIndClosed, @cardinalIndAccessible,
    @cardinalIndPresentable_iff, @cardinalIndOfRetract, @cardinalIndRepresentable, ?_⟩
  intro A _ κ _ E _ _
  refine ⟨equivalence, fun F => ⟨bundle F, ⟨restrictionIso F⟩, fun P => ?_⟩⟩
  let : HasColimitsOfShape (Elements P.obj) E := stages P
  exact ⟨(colimit.cocone (elementsProjection P.obj ⋙ F)).ι,
    ⟨colimit.isColimit (elementsProjection P.obj ⋙ F)⟩⟩

end
end JointFoundations.FND08
