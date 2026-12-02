import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedMonadRestriction
import Mathlib.CategoryTheory.Enriched.HomCongr

/-! Transport of enriched monads and their algebras through fully faithful functors. -/

noncomputable section

namespace TopicsUA.EnrichedMonadRestriction

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory
open EnrichedMonadSpec (appHom MonadData HomData AlgebraData AlgebraOperations
  precomposeAction postcomposeAction)
open EnrichedMonadRestrictionSpec

universe w v u u' a

set_option backward.isDefEq.respectTransparency false

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
  {A : Type a} [EnrichedCategory V A]

local notation "⟪" X "⟫" => ForgetEnrichment.of V X
local notation "pt" => ForgetEnrichment.homTo V
local notation "arr" => ForgetEnrichment.homOf V

private abbrev pre {X Y : D} (f : ⟪X⟫ ⟶ ⟪Y⟫) (Z : D) :=
  eHomWhiskerRight V f ⟪Z⟫

private abbrev post (X : D) {Y Z : D} (f : ⟪Y⟫ ⟶ ⟪Z⟫) :=
  eHomWhiskerLeft V ⟪X⟫ f

open private map_precomp map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics
open private point_precomp point_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad

@[reassoc]
private theorem map_pre (F : EnrichedFunctor V C D) {X Y : C}
    (f : ⟪X⟫ ⟶ ⟪Y⟫) (Z : C) :
    pre f Z ≫ F.map X Z = F.map Y Z ≫ pre (F.forget.map f) (F.obj Z) :=
  map_precomp F (pt f) Z

@[reassoc]
private theorem map_post (F : EnrichedFunctor V C D) (X : C) {Y Z : C}
    (f : ⟪Y⟫ ⟶ ⟪Z⟫) :
    post X f ≫ F.map X Z = F.map X Y ≫ post (F.obj X) (F.forget.map f) :=
  map_postcomp F X (pt f)

@[simp]
private theorem point_pre {X Y Z : D} (f : ⟪X⟫ ⟶ ⟪Y⟫) (g : ⟪Y⟫ ⟶ ⟪Z⟫) :
    pt g ≫ pre f Z = pt (f ≫ g) :=
  point_precomp f g

@[simp]
private theorem point_post {X Y Z : D} (f : ⟪X⟫ ⟶ ⟪Y⟫) (g : ⟪Y⟫ ⟶ ⟪Z⟫) :
    pt f ≫ post X g = pt (f ≫ g) :=
  point_postcomp f g

private theorem congr_id {X Y : D} (e : ⟪X⟫ ≅ ⟪Y⟫) :
    eId V X ≫ (Iso.eHomCongr V e e).hom = eId V Y := by
  have hX : pt (𝟙 ⟪X⟫) = eId V X := ForgetEnrichment.homTo_id V ⟪X⟫
  have hY : pt (𝟙 ⟪Y⟫) = eId V Y := ForgetEnrichment.homTo_id V ⟪Y⟫
  rw [← hX, ← hY, Iso.eHomCongr_hom, ← Category.assoc]
  rw [point_pre, point_post, Category.comp_id, Iso.inv_hom_id]

@[reassoc]
private theorem congr_comp {W X Y W' X' Y' : D}
    (e : ⟪W⟫ ≅ ⟪W'⟫) (f : ⟪X⟫ ≅ ⟪X'⟫) (g : ⟪Y⟫ ≅ ⟪Y'⟫) :
    eComp V W X Y ≫ (Iso.eHomCongr V e g).hom =
      ((Iso.eHomCongr V e f).hom ⊗ₘ (Iso.eHomCongr V f g).hom) ≫ eComp V W' X' Y' := by
  change eComp V ⟪W⟫ ⟪X⟫ ⟪Y⟫ ≫ pre e.inv Y ≫ post W' g.hom =
    ((pre e.inv X ≫ post W' f.hom) ⊗ₘ (pre f.inv Y ≫ post X' g.hom)) ≫ eComp V ⟪W'⟫ ⟪X'⟫ ⟪Y'⟫
  rw [eComp_eHomWhiskerRight_assoc, eComp_eHomWhiskerLeft,
    ← tensorHom_comp_tensorHom_assoc]
  rw [tensorHom_def_assoc (pre e.inv X) (pre f.inv Y),
    tensorHom_def_assoc (post W' f.hom) (post X' g.hom),
    whisker_exchange_assoc (post W' f.hom) (pre f.inv Y),
    ← eComp_eHomWhiskerLeft V ⟪W'⟫ ⟪X'⟫ g.hom, eHom_whisker_cancel_assoc]
  rw [eComp_eHomWhiskerLeft V ⟪W'⟫ ⟪X⟫ g.hom]

@[simp]
private theorem forget_comp_map (F : EnrichedFunctor V A C) (G : EnrichedFunctor V C D)
    {X Y : A} (f : ⟪X⟫ ⟶ ⟪Y⟫) :
    (F.comp V G).forget.map f = G.forget.map (F.forget.map f) :=
  congrArg arr (Category.assoc _ _ _).symm

@[simp]
private theorem forget_id_map {X Y : C} (f : ⟪X⟫ ⟶ ⟪Y⟫) :
    (EnrichedFunctor.id V C).forget.map f = f := by
  change arr (pt f ≫ 𝟙 _) = f
  rw [Category.comp_id, ForgetEnrichment.homOf_homTo]

@[reassoc]
private theorem app_natural {F G : EnrichedFunctor V C D}
    (t : StrictNatTrans F G) {X Y : C} (f : ⟪X⟫ ⟶ ⟪Y⟫) :
    F.forget.map f ≫ appHom t Y = appHom t X ≫ G.forget.map f :=
  t.forget.naturality f

@[simp]
private theorem app_comp {F G H : EnrichedFunctor V C D}
    (p : StrictNatTrans F G) (q : StrictNatTrans G H) (X : C) :
    appHom (StrictNatTrans.comp p q) X = appHom p X ≫ appHom q X :=
  ForgetEnrichment.homOf_comp V _ _

@[simp]
private theorem app_id (F : EnrichedFunctor V C D) (X : C) :
    appHom (StrictNatTrans.id F) X = 𝟙 ⟪F.obj X⟫ :=
  ForgetEnrichment.homOf_eId V _

private theorem strict_ext {F G : EnrichedFunctor V C D}
    {p q : StrictNatTrans F G} (h : ∀ X, appHom p X = appHom q X) : p = q :=
  StrictNatTrans.ext (funext fun X ↦ congrArg pt (h X))

/-- Strict naturality of the forward components implies strict naturality of their inverses. -/
private def strictIsoOfComponents {F G : EnrichedFunctor V C D}
    (e : ∀ X, ⟪F.obj X⟫ ≅ ⟪G.obj X⟫)
    (h : ∀ X Y, F.map X Y ≫ post (F.obj X) (e Y).hom =
      G.map X Y ≫ pre (e X).hom (G.obj Y)) : StrictNatIso F G where
  hom := ⟨fun X ↦ pt (e X).hom, h⟩
  inv := ⟨fun X ↦ pt (e X).inv, fun X Y ↦ by
    change G.map X Y ≫ post (G.obj X) (e Y).inv =
      F.map X Y ≫ pre (e X).inv (F.obj Y)
    apply (cancel_mono ((Iso.eHomCongr V (e X).symm (e Y)).hom)).mp
    simp only [Iso.eHomCongr_hom, Iso.symm_inv, Category.assoc]
    rw [eHom_whisker_exchange_assoc, ← eHomWhiskerLeft_comp,
      ← eHomWhiskerRight_comp_assoc]
    simpa using (h X Y).symm⟩
  hom_inv_id := by
    apply strict_ext
    intro X
    simpa only [app_comp, app_id, appHom, ForgetEnrichment.homOf_homTo] using (e X).hom_inv_id
  inv_hom_id := by
    apply strict_ext
    intro X
    simpa only [app_comp, app_id, appHom, ForgetEnrichment.homOf_homTo] using (e X).inv_hom_id

private abbrev comparisonAt {F G : EnrichedFunctor V C D}
    (e : StrictNatIso F G) (X : C) : ⟪F.obj X⟫ ≅ ⟪G.obj X⟫ :=
  (e.forget).app ⟪X⟫

@[simp]
private theorem comparisonAt_hom {F G : EnrichedFunctor V C D}
    (e : StrictNatIso F G) (X : C) : (comparisonAt e X).hom = appHom e.hom X := rfl

@[simp]
private theorem comparisonAt_inv {F G : EnrichedFunctor V C D}
    (e : StrictNatIso F G) (X : C) : (comparisonAt e X).inv = appHom e.inv X := rfl

section Transport

variable {N : EnrichedFunctor V C D}

private def homIso (hN : EnrichedFullyFaithful N) (X Y : C) :
    (X ⟶[V] Y) ≅ (N.obj X ⟶[V] N.obj Y) :=
  letI := hN X Y
  asIso (N.map X Y)

@[simp]
private theorem homIso_hom (hN : EnrichedFullyFaithful N) (X Y : C) :
    (homIso hN X Y).hom = N.map X Y := rfl

private def preimage (hN : EnrichedFullyFaithful N) {X Y : C}
    (f : ⟪N.obj X⟫ ⟶ ⟪N.obj Y⟫) : ⟪X⟫ ⟶ ⟪Y⟫ :=
  arr (pt f ≫ (homIso hN X Y).inv)

@[simp]
private theorem map_preimage (hN : EnrichedFullyFaithful N) {X Y : C}
    (f : ⟪N.obj X⟫ ⟶ ⟪N.obj Y⟫) : N.forget.map (preimage hN f) = f := by
  change arr ((pt f ≫ (homIso hN X Y).inv) ≫ (homIso hN X Y).hom) = f
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, ForgetEnrichment.homOf_homTo]

private theorem map_injective (hN : EnrichedFullyFaithful N) {X Y : C}
    {f g : ⟪X⟫ ⟶ ⟪Y⟫} (h : N.forget.map f = N.forget.map g) : f = g := by
  let := hN X Y
  have h' : pt f ≫ N.map X Y = pt g ≫ N.map X Y := congrArg pt h
  exact congrArg arr ((cancel_mono (N.map X Y)).mp h')

/-- Lift a functor given a choice of preimage object and an isomorphism at every object. -/
private def liftFunctor (hN : EnrichedFullyFaithful N) (F : EnrichedFunctor V A D)
    (k : A → C) (e : ∀ X, ⟪N.obj (k X)⟫ ≅ ⟪F.obj X⟫) : EnrichedFunctor V A C where
  obj := k
  map X Y := F.map X Y ≫ (Iso.eHomCongr V (e X) (e Y)).inv ≫ (homIso hN (k X) (k Y)).inv
  map_id X := by
    apply (cancel_mono (homIso hN (k X) (k X)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, F.map_id_assoc]
    rw [homIso_hom, N.map_id]
    exact congr_id (e X).symm
  map_comp X Y Z := by
    apply (cancel_mono (homIso hN (k X) (k Z)).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [homIso_hom, N.map_comp, F.map_comp_assoc]
    have hc := congr_comp (e X).symm (e Y).symm (e Z).symm
    change eComp V (F.obj X) (F.obj Y) (F.obj Z) ≫ (Iso.eHomCongr V (e X) (e Z)).inv =
      ((Iso.eHomCongr V (e X) (e Y)).inv ⊗ₘ (Iso.eHomCongr V (e Y) (e Z)).inv) ≫ _ at hc
    rw [hc, tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc]
    simp only [Category.assoc, ← homIso_hom hN, Iso.inv_hom_id, Category.comp_id]

private def liftFunctorIso (hN : EnrichedFullyFaithful N) (F : EnrichedFunctor V A D)
    (k : A → C) (e : ∀ X, ⟪N.obj (k X)⟫ ≅ ⟪F.obj X⟫) :
    StrictNatIso ((liftFunctor hN F k e).comp V N) F :=
  strictIsoOfComponents e fun X Y ↦ by
    simp only [EnrichedFunctor.comp_map, liftFunctor,
      ← homIso_hom hN]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.eHomCongr_inv]
    change F.map X Y ≫ pre (e X).hom (F.obj Y) ≫ post (N.obj (k X)) (e Y).inv ≫
      post (N.obj (k X)) (e Y).hom = _
    rw [← eHomWhiskerLeft_comp, Iso.inv_hom_id, eHomWhiskerLeft_id, Category.comp_id]

/-- Lift a strict transformation through the full hom-object isomorphisms. -/
private def liftNat (hN : EnrichedFullyFaithful N) {F G : EnrichedFunctor V A C}
    (t : StrictNatTrans (F.comp V N) (G.comp V N)) : StrictNatTrans F G where
  app X := pt (preimage hN (appHom t X))
  naturality X Y := by
    change F.map X Y ≫ post (F.obj X) (preimage hN (appHom t Y)) =
      G.map X Y ≫ pre (preimage hN (appHom t X)) (G.obj Y)
    let := hN (F.obj X) (G.obj Y)
    apply (cancel_mono (N.map (F.obj X) (G.obj Y))).mp
    simp only [Category.assoc, map_post, map_pre, map_preimage]
    have ht := t.naturality X Y
    change (F.map X Y ≫ N.map (F.obj X) (F.obj Y)) ≫ post (N.obj (F.obj X)) (appHom t Y) =
      (G.map X Y ≫ N.map (G.obj X) (G.obj Y)) ≫ pre (appHom t X) (N.obj (G.obj Y)) at ht
    simpa only [Category.assoc] using ht

@[simp, reassoc]
private theorem app_liftNat (hN : EnrichedFullyFaithful N) {F G : EnrichedFunctor V A C}
    (t : StrictNatTrans (F.comp V N) (G.comp V N)) (X : A) :
    N.forget.map (appHom (liftNat hN t) X) = appHom t X :=
  map_preimage hN (appHom t X)

end Transport

private abbrev monadComparisonAt {N : EnrichedFunctor V C D}
    {P : EnrichedFunctor V C C} {S : EnrichedFunctor V D D}
    (e : StrictNatIso (P.comp V N) (N.comp V S)) (X : C) :
    ⟪N.obj (P.obj X)⟫ ≅ ⟪S.obj (N.obj X)⟫ := comparisonAt e X

section MonadTransport

variable {N : EnrichedFunctor V C D}
  (hN : EnrichedFullyFaithful N) (S : EnrichedMonad V D)
  (P : EnrichedFunctor V C C) (e : StrictNatIso (P.comp V N) (N.comp V S.functor))

local notation "κ" => monadComparisonAt e

@[reassoc]
private theorem comparison_natural {X Y : C} (f : ⟪X⟫ ⟶ ⟪Y⟫) :
    N.forget.map (P.forget.map f) ≫ (κ Y).hom =
      (κ X).hom ≫ S.functor.forget.map (N.forget.map f) := by
  simpa only [forget_comp_map, comparisonAt_hom] using app_natural e.hom f

private def transportedUnit : StrictNatTrans (EnrichedFunctor.id V C) P :=
  liftNat hN
    { app := (StrictNatTrans.comp (StrictNatTrans.whiskerLeft N S.η) e.inv).app
      naturality := fun X Y ↦ by
        simpa only [EnrichedFunctor.comp_map, EnrichedFunctor.comp_obj, EnrichedFunctor.id_obj,
          EnrichedFunctor.id_map, Category.id_comp,
          Category.comp_id, Category.assoc] using!
          (StrictNatTrans.comp (StrictNatTrans.whiskerLeft N S.η) e.inv).naturality X Y }

private def transportedMul : StrictNatTrans (P.comp V P) P :=
  let t₁ : StrictNatTrans ((P.comp V P).comp V N) ((P.comp V N).comp V S.functor) :=
    { app := (StrictNatTrans.whiskerLeft P e.hom).app
      naturality := fun X Y ↦ by
        simpa only [EnrichedFunctor.comp_map, EnrichedFunctor.comp_obj, Category.assoc] using!
          (StrictNatTrans.whiskerLeft P e.hom).naturality X Y }
  let t₂ := StrictNatTrans.whiskerRight e.hom S.functor
  let t₃ : StrictNatTrans ((N.comp V S.functor).comp V S.functor) (N.comp V S.functor) :=
    { app := (StrictNatTrans.whiskerLeft N S.μ).app
      naturality := fun X Y ↦ by
        simpa only [EnrichedFunctor.comp_map, EnrichedFunctor.comp_obj, Category.assoc] using!
          (StrictNatTrans.whiskerLeft N S.μ).naturality X Y }
  liftNat hN (StrictNatTrans.comp t₁
    (StrictNatTrans.comp t₂ (StrictNatTrans.comp t₃ e.inv)))

local notation "η₀" => transportedUnit hN S P e
local notation "μ₀" => transportedMul hN S P e

@[reassoc]
private theorem transportedUnit_image (X : C) :
    N.forget.map (appHom η₀ X) ≫ (κ X).hom = appHom S.η (N.obj X) := by
  unfold transportedUnit
  rw [app_liftNat]
  change appHom (StrictNatTrans.comp (StrictNatTrans.whiskerLeft N S.η) e.inv) X ≫
    (κ X).hom = _
  rw [app_comp]
  change (appHom S.η (N.obj X) ≫ (κ X).inv) ≫ (κ X).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

@[reassoc]
private theorem transportedMul_image (X : C) :
    N.forget.map (appHom μ₀ X) ≫ (κ X).hom =
      (κ (P.obj X)).hom ≫ S.functor.forget.map (κ X).hom ≫ appHom S.μ (N.obj X) := by
  unfold transportedMul
  rw [app_liftNat]
  simp only [app_comp]
  change ((κ (P.obj X)).hom ≫ S.functor.forget.map (κ X).hom ≫ appHom S.μ (N.obj X) ≫
    (κ X).inv) ≫ (κ X).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private def liftMonad : Lift N S where
  monad :=
    { functor := P
      η := η₀
      μ := μ₀
      left_unit X := by
        apply map_injective hN
        apply (cancel_mono (κ X).hom).mp
        rw [Functor.map_comp, Category.assoc, transportedMul_image, transportedUnit_image_assoc]
        change appHom S.η (N.obj (P.obj X)) ≫ S.functor.forget.map (κ X).hom ≫
          appHom S.μ (N.obj X) = N.forget.map (𝟙 ⟪P.obj X⟫) ≫ (κ X).hom
        rw [N.forget.map_id, Category.id_comp]
        have h := app_natural_assoc S.η (X := N.obj (P.obj X))
          (Y := S.functor.obj (N.obj X)) (κ X).hom (appHom S.μ (N.obj X))
        simp only [forget_id_map] at h
        rw [← h, S.left_unit]
        exact Category.comp_id (κ X).hom
      right_unit X := by
        apply map_injective hN
        apply (cancel_mono (κ X).hom).mp
        rw [Functor.map_comp, Category.assoc, transportedMul_image, comparison_natural_assoc,
          ← Functor.map_comp_assoc, transportedUnit_image]
        change (κ X).hom ≫ S.functor.forget.map (appHom S.η (N.obj X)) ≫
          appHom S.μ (N.obj X) = N.forget.map (𝟙 ⟪P.obj X⟫) ≫ (κ X).hom
        rw [S.right_unit, Category.comp_id, N.forget.map_id, Category.id_comp]
      assoc X := by
        apply map_injective hN
        apply (cancel_mono (κ X).hom).mp
        simp only [Functor.map_comp, Category.assoc, transportedMul_image,
          comparison_natural_assoc, transportedMul_image_assoc]
        rw [← Functor.map_comp_assoc, transportedMul_image]
        simp only [Functor.map_comp, Category.assoc]
        have h := app_natural_assoc S.μ (X := N.obj (P.obj X))
          (Y := S.functor.obj (N.obj X)) (κ X).hom (appHom S.μ (N.obj X))
        simp only [forget_comp_map] at h
        rw [← h, S.assoc]
        rfl }
  comparison := e
  unit := transportedUnit_image hN S P e
  mul := transportedMul_image hN S P e

end MonadTransport

/-- Every object in the specified image belongs to its replete essential image. -/
theorem inImage_obj (N : EnrichedFunctor V C D) (X : C) : InImage N (N.obj X) :=
  ⟨X, ⟨Iso.refl _⟩⟩

/-- Construct the restricted monad by choosing representatives of the images of
the original endofunctor at objects of the full enriched subcategory. -/
def ofStable {N : EnrichedFunctor V C D} (hN : EnrichedFullyFaithful N)
    {S : EnrichedMonad V D} (h : Stable N S) : Lift N S :=
  let k := fun X ↦ (h (N.obj X) (inImage_obj N X)).choose
  let e := fun X ↦ Classical.choice (h (N.obj X) (inImage_obj N X)).choose_spec
  liftMonad hN S (liftFunctor hN (N.comp V S.functor) k e)
    (liftFunctorIso hN (N.comp V S.functor) k e)

/-- The monad restriction with its strict enriched comparison. -/
theorem restriction : Restriction := by
  intro V _ _ C _ D _ N S hN h
  exact ⟨ofStable hN h⟩

section MonadMaps

variable {N : EnrichedFunctor V C D} {S T : EnrichedMonad V D}
  (hN : EnrichedFullyFaithful N) (L : Lift N S) (M : Lift N T) (p : EnrichedMonadHom S T)

local notation "κ" => monadComparisonAt L.comparison
local notation "δ" => monadComparisonAt M.comparison
local notation "φ" => p.toStrictNatTrans

private def inducedTrans : StrictNatTrans L.monad.functor M.monad.functor :=
  liftNat hN (StrictNatTrans.comp L.comparison.hom
    (StrictNatTrans.comp (StrictNatTrans.whiskerLeft N φ) M.comparison.inv))

@[reassoc]
private theorem inducedTrans_image (X : C) :
    N.forget.map (appHom (inducedTrans hN L M p) X) ≫ (δ X).hom =
      (κ X).hom ≫ appHom φ (N.obj X) := by
  unfold inducedTrans
  rw [app_liftNat]
  simp only [app_comp]
  change ((κ X).hom ≫ appHom φ (N.obj X) ≫ (δ X).inv) ≫ (δ X).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The unique map of restrictions obtained by conjugating a map of ambient monads
by the chosen strict comparisons. -/
def map : EnrichedMonadHom L.monad M.monad where
  toStrictNatTrans := inducedTrans hN L M p
  unit X := by
    apply map_injective hN
    apply (cancel_mono (δ X).hom).mp
    rw [Functor.map_comp, Category.assoc, inducedTrans_image, ← Category.assoc]
    change (N.forget.map (appHom L.monad.η X) ≫ appHom L.comparison.hom X) ≫
      appHom φ (N.obj X) = N.forget.map (appHom M.monad.η X) ≫ appHom M.comparison.hom X
    rw [L.unit, M.unit, p.unit]
  mul X := by
    apply map_injective hN
    apply (cancel_mono (δ X).hom).mp
    simp only [Functor.map_comp, Category.assoc, inducedTrans_image]
    have mulL : N.forget.map (appHom L.monad.μ X) ≫ (κ X).hom =
        (κ (L.monad.functor.obj X)).hom ≫ S.functor.forget.map (κ X).hom ≫
          appHom S.μ (N.obj X) := L.mul X
    have mulM : N.forget.map (appHom M.monad.μ X) ≫ (δ X).hom =
        (δ (M.monad.functor.obj X)).hom ≫ T.functor.forget.map (δ X).hom ≫
          appHom T.μ (N.obj X) := M.mul X
    rw [← Category.assoc (N.forget.map (appHom L.monad.μ X)), mulL, mulM]
    simp only [Category.assoc]
    rw [inducedTrans_image_assoc, comparison_natural_assoc S L.monad.functor L.comparison]
    have h := app_natural_assoc φ (X := N.obj (M.monad.functor.obj X))
      (Y := T.functor.obj (N.obj X)) (δ X).hom (appHom T.μ (N.obj X))
    rw [← h, ← Functor.map_comp_assoc, inducedTrans_image, Functor.map_comp, Category.assoc, p.mul]

theorem map_isInduced : IsInduced L M p (map hN L M p) :=
  inducedTrans_image hN L M p

theorem map_unique {q : EnrichedMonadHom L.monad M.monad} (hq : IsInduced L M p q) :
    q = map hN L M p := by
  apply EnrichedMonadSpec.HomData.ext
  apply strict_ext
  intro X
  apply map_injective hN
  apply (cancel_mono (δ X).hom).mp
  exact (hq X).trans ((map_isInduced hN L M p) X).symm

end MonadMaps

/-- Maps of invariant enriched monads descend uniquely through any chosen restrictions. -/
theorem inducedMap : InducedMap := by
  intro V _ _ C _ D _ N S T L M p hN
  exact ⟨map hN L M p, map_isInduced hN L M p, fun _ hq ↦ map_unique hN L M p hq⟩

section AlgebraActions

variable {N : EnrichedFunctor V C D} {S : EnrichedMonad V D} (L : Lift N S)
  (hN : EnrichedFullyFaithful N)

local notation "κ" => monadComparisonAt L.comparison

private theorem action_unit_image {X : C}
    {x : ⟪L.monad.functor.obj X⟫ ⟶ ⟪X⟫}
    {y : ⟪S.functor.obj (N.obj X)⟫ ⟶ ⟪N.obj X⟫}
    (h : (κ X).hom ≫ y = N.forget.map x) :
    N.forget.map (appHom L.monad.η X ≫ x) = appHom S.η (N.obj X) ≫ y := by
  rw [Functor.map_comp, ← h, ← Category.assoc]
  exact congrArg (· ≫ y) (L.unit X)

@[reassoc]
private theorem action_mul_image {X : C}
    {x : ⟪L.monad.functor.obj X⟫ ⟶ ⟪X⟫}
    {y : ⟪S.functor.obj (N.obj X)⟫ ⟶ ⟪N.obj X⟫}
    (h : (κ X).hom ≫ y = N.forget.map x) :
    N.forget.map (appHom L.monad.μ X ≫ x) =
      (κ (L.monad.functor.obj X)).hom ≫ S.functor.forget.map (κ X).hom ≫
        appHom S.μ (N.obj X) ≫ y := by
  rw [Functor.map_comp, ← h, ← Category.assoc]
  exact congrArg (· ≫ y) (L.mul X) |>.trans (by simp only [Category.assoc]; rfl)

private theorem action_assoc_image {X : C}
    {x : ⟪L.monad.functor.obj X⟫ ⟶ ⟪X⟫}
    {y : ⟪S.functor.obj (N.obj X)⟫ ⟶ ⟪N.obj X⟫}
    (h : (κ X).hom ≫ y = N.forget.map x) :
    N.forget.map (L.monad.functor.forget.map x ≫ x) =
      (κ (L.monad.functor.obj X)).hom ≫ S.functor.forget.map (κ X).hom ≫
        S.functor.forget.map y ≫ y := by
  rw [Functor.map_comp, ← h, comparison_natural_assoc S L.monad.functor L.comparison,
    ← Functor.map_comp_assoc, ← h, Functor.map_comp, Category.assoc]

/-- Send an algebra to the algebra with carrier N(X) and conjugated action. -/
def compareObj (X : AlgebraData L.monad) : AlgebraData S := by
  let y := (κ X.carrier).inv ≫ N.forget.map X.action
  have h : (κ X.carrier).hom ≫ y = N.forget.map X.action := (κ X.carrier).hom_inv_id_assoc _
  refine ⟨N.obj X.carrier, y, ?_, ?_⟩
  · rw [← action_unit_image L h, X.unit]
    exact N.forget.map_id _
  · apply (cancel_epi ((κ (L.monad.functor.obj X.carrier)).hom ≫
      S.functor.forget.map (κ X.carrier).hom)).mp
    simp only [Category.assoc, ← action_mul_image L h, ← action_assoc_image L h, X.assoc]

@[reassoc]
private theorem compareObj_action (X : AlgebraData L.monad) :
    (κ X.carrier).hom ≫ (compareObj L X).action = N.forget.map X.action :=
  (κ X.carrier).hom_inv_id_assoc _

/-- Lift an algebra whose carrier is a specified object in the image of N. -/
def liftAlgebra {X : C} (y : ⟪S.functor.obj (N.obj X)⟫ ⟶ ⟪N.obj X⟫)
    (hu : appHom S.η (N.obj X) ≫ y = 𝟙 ⟪N.obj X⟫)
    (ha : appHom S.μ (N.obj X) ≫ y = S.functor.forget.map y ≫ y) :
    AlgebraData L.monad := by
  let x := preimage hN ((κ X).hom ≫ y)
  have h : (κ X).hom ≫ y = N.forget.map x := (map_preimage hN _).symm
  refine ⟨X, x, ?_, ?_⟩
  · apply map_injective hN
    rw [action_unit_image L h, hu]
    exact (N.forget.map_id _).symm
  · apply map_injective hN
    rw [action_mul_image L h, action_assoc_image L h, ha]

@[simp]
theorem compareObj_liftAlgebra_action {X : C} (y : ⟪S.functor.obj (N.obj X)⟫ ⟶ ⟪N.obj X⟫)
    (hu : appHom S.η (N.obj X) ≫ y = 𝟙 ⟪N.obj X⟫)
    (ha : appHom S.μ (N.obj X) ≫ y = S.functor.forget.map y ≫ y) :
    (compareObj L (liftAlgebra L hN y hu ha)).action = y := by
  change (κ X).inv ≫ N.forget.map (preimage hN ((κ X).hom ≫ y)) = y
  rw [map_preimage, Iso.inv_hom_id_assoc]

private theorem compare_pre (X Y : AlgebraData L.monad) :
    N.map X.carrier Y.carrier ≫ precomposeAction (compareObj L X) (compareObj L Y) ≫
      pre (κ X.carrier).hom (N.obj Y.carrier) =
    precomposeAction X Y ≫ N.map (L.monad.functor.obj X.carrier) Y.carrier := by
  change N.map X.carrier Y.carrier ≫ pre (compareObj L X).action (N.obj Y.carrier) ≫
    pre (κ X.carrier).hom (N.obj Y.carrier) =
    pre X.action Y.carrier ≫ N.map (L.monad.functor.obj X.carrier) Y.carrier
  rw [← eHomWhiskerRight_comp, compareObj_action, map_pre]

private theorem compare_post (X Y : AlgebraData L.monad) :
    N.map X.carrier Y.carrier ≫ postcomposeAction (compareObj L X) (compareObj L Y) ≫
      pre (κ X.carrier).hom (N.obj Y.carrier) =
    postcomposeAction X Y ≫ N.map (L.monad.functor.obj X.carrier) Y.carrier := by
  let b : ⟪S.functor.obj (N.obj Y.carrier)⟫ ⟶ ⟪N.obj Y.carrier⟫ := (compareObj L Y).action
  simp only [postcomposeAction, Category.assoc]
  change N.map X.carrier Y.carrier ≫ S.functor.map (N.obj X.carrier) (N.obj Y.carrier) ≫
    post (S.functor.obj (N.obj X.carrier)) b ≫
      pre (κ X.carrier).hom (N.obj Y.carrier) =
    L.monad.functor.map X.carrier Y.carrier ≫ post (L.monad.functor.obj X.carrier) Y.action ≫
      N.map (L.monad.functor.obj X.carrier) Y.carrier
  have hn := L.comparison.hom.naturality X.carrier Y.carrier
  change (L.monad.functor.map X.carrier Y.carrier ≫
    N.map (L.monad.functor.obj X.carrier) (L.monad.functor.obj Y.carrier)) ≫
    post (N.obj (L.monad.functor.obj X.carrier)) (κ Y.carrier).hom =
    (N.map X.carrier Y.carrier ≫ S.functor.map (N.obj X.carrier) (N.obj Y.carrier)) ≫
    pre (κ X.carrier).hom (S.functor.obj (N.obj Y.carrier)) at hn
  rw [eHom_whisker_exchange V (κ X.carrier).hom b]
  have hn' := congrArg (· ≫ post (N.obj (L.monad.functor.obj X.carrier)) b) hn
  simp only [Category.assoc] at hn'
  rw [← hn', map_post, ← eHomWhiskerLeft_comp]
  have hb : (κ Y.carrier).hom ≫ b = N.forget.map Y.action := compareObj_action L Y
  rw [hb]

private theorem compare_condition (hN : EnrichedFullyFaithful N) {Z : V}
    (X Y : AlgebraData L.monad) (f : Z ⟶ X.carrier ⟶[V] Y.carrier) :
    f ≫ precomposeAction X Y = f ≫ postcomposeAction X Y ↔
      (f ≫ N.map X.carrier Y.carrier) ≫ precomposeAction (compareObj L X) (compareObj L Y) =
        (f ≫ N.map X.carrier Y.carrier) ≫ postcomposeAction (compareObj L X) (compareObj L Y) := by
  let E := (Iso.eHomCongr V (κ X.carrier).symm (Iso.refl ⟪N.obj Y.carrier⟫))
  have he : E.hom = pre (κ X.carrier).hom (N.obj Y.carrier) := by
    simp [E, Iso.eHomCongr_hom]
  constructor
  · intro h
    apply (cancel_mono E.hom).mp
    rw [he]
    simpa only [Category.assoc, compare_pre L X Y, compare_post L X Y] using!
      congrArg (· ≫ N.map (L.monad.functor.obj X.carrier) Y.carrier) h
  · intro h
    apply (cancel_mono (homIso hN (L.monad.functor.obj X.carrier) Y.carrier).hom).mp
    have hh := congrArg (· ≫ E.hom) h
    rw [he] at hh
    simpa only [Category.assoc, homIso_hom, compare_pre L X Y, compare_post L X Y] using! hh

end AlgebraActions

section Equivalence

private def liftIso {N : EnrichedFunctor V C D} (hN : EnrichedFullyFaithful N)
    {F G : EnrichedFunctor V A C} (t : StrictNatIso (F.comp V N) (G.comp V N)) :
    StrictNatIso F G where
  hom := liftNat hN t.hom
  inv := liftNat hN t.inv
  hom_inv_id := by
    apply strict_ext
    intro X
    apply map_injective hN
    rw [app_comp, app_id, Functor.map_comp, app_liftNat, app_liftNat]
    exact (comparisonAt t X).hom_inv_id.trans (N.forget.map_id ⟪F.obj X⟫).symm
  inv_hom_id := by
    apply strict_ext
    intro X
    apply map_injective hN
    rw [app_comp, app_id, Functor.map_comp, app_liftNat, app_liftNat]
    exact (comparisonAt t X).inv_hom_id.trans (N.forget.map_id ⟪G.obj X⟫).symm

/-- Construct the enriched inverse using chosen representatives and isomorphisms. -/
private def equivalenceOfFullyFaithful (F : EnrichedFunctor V C D)
    (hF : EnrichedFullyFaithful F) (k : D → C) (i : ∀ Y, ⟪F.obj (k Y)⟫ ≅ ⟪Y⟫) :
    EnrichedEquivalence V C D :=
  let G := liftFunctor hF (EnrichedFunctor.id V D) k i
  let ε := liftFunctorIso hF (EnrichedFunctor.id V D) k i
  let η : StrictNatIso ((EnrichedFunctor.id V C).comp V F) ((F.comp V G).comp V F) :=
    strictIsoOfComponents (fun X ↦ (comparisonAt ε (F.obj X)).symm) fun X Y ↦ by
      have h := (StrictNatTrans.whiskerLeft F ε.inv).naturality X Y
      simpa only [StrictNaturality, EnrichedFunctor.comp_map, EnrichedFunctor.id_map,
        Category.id_comp, Category.comp_id, Category.assoc] using! h
  ⟨F, G, liftIso hF η, ε⟩

end Equivalence

section AlgebraComparisonProof

variable [HasEqualizers V]
  {N : EnrichedFunctor V C D} {S : EnrichedMonad V D} (L : Lift N S)
  (hN : EnrichedFullyFaithful N)

open EnrichedAlgebra (π lift lift_π hom_ext condition)

private def compareMap (X Y : AlgebraData L.monad) :
    EnrichedAlgebra.homObj X Y ⟶ EnrichedAlgebra.homObj (compareObj L X) (compareObj L Y) :=
  lift (π X Y ≫ N.map X.carrier Y.carrier) ((compare_condition L hN X Y _).mp (condition X Y))

@[reassoc (attr := simp)]
private theorem compareMap_proj (X Y : AlgebraData L.monad) :
    compareMap L hN X Y ≫ π (compareObj L X) (compareObj L Y) =
      π X Y ≫ N.map X.carrier Y.carrier :=
  lift_π _ _

private def compareMapInv (X Y : AlgebraData L.monad) :
    EnrichedAlgebra.homObj (compareObj L X) (compareObj L Y) ⟶ EnrichedAlgebra.homObj X Y :=
  lift (π (compareObj L X) (compareObj L Y) ≫ (homIso hN X.carrier Y.carrier).inv) <| by
    apply (compare_condition L hN X Y _).mpr
    simpa only [Category.assoc, ← homIso_hom hN, Iso.inv_hom_id_assoc] using
      condition (compareObj L X) (compareObj L Y)

@[reassoc (attr := simp)]
private theorem compareMapInv_proj (X Y : AlgebraData L.monad) :
    compareMapInv L hN X Y ≫ π X Y =
      π (compareObj L X) (compareObj L Y) ≫ (homIso hN X.carrier Y.carrier).inv :=
  lift_π _ _

private def compareHomIso (X Y : AlgebraData L.monad) :
    EnrichedAlgebra.homObj X Y ≅ EnrichedAlgebra.homObj (compareObj L X) (compareObj L Y) where
  hom := compareMap L hN X Y
  inv := compareMapInv L hN X Y
  hom_inv_id := by
    apply hom_ext
    simp only [Category.assoc, compareMapInv_proj, compareMap_proj_assoc,
      ← homIso_hom hN, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply hom_ext
    simp only [Category.assoc, compareMap_proj, compareMapInv_proj_assoc,
      ← homIso_hom hN, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

variable (opsP : AlgebraOperations L.monad) (opsS : AlgebraOperations S)

private abbrev imageEnrichment (ops : AlgebraOperations S) :
    EnrichedCategory V (AlgebraImage N S) :=
  letI := ops.enrichment
  fullSubtypeEnrichment (fun Y : AlgebraData S ↦ InImage N Y.carrier)

/-- The enriched comparison functor into the full subcategory of algebras
whose carriers lie in the replete essential image. -/
def compare :
    @EnrichedFunctor V _ _ (AlgebraData L.monad) opsP.enrichment
      (AlgebraImage N S) (imageEnrichment (N := N) opsS) := by
  letI := opsP.enrichment
  letI := imageEnrichment (N := N) opsS
  refine
    { obj := fun X ↦ ⟨compareObj L X, inImage_obj N X.carrier⟩
      map := compareMap L hN
      map_id := ?_
      map_comp := ?_ }
  · intro X
    apply hom_ext
    change (opsP.identity X ≫ compareMap L hN X X) ≫ π (compareObj L X) (compareObj L X) =
      opsS.identity (compareObj L X) ≫ π (compareObj L X) (compareObj L X)
    rw [Category.assoc, compareMap_proj, ← Category.assoc, opsP.identity_proj, N.map_id,
      opsS.identity_proj]
    rfl
  · intro X Y Z
    apply hom_ext
    change (opsP.compose X Y Z ≫ compareMap L hN X Z) ≫ π (compareObj L X) (compareObj L Z) =
      ((compareMap L hN X Y ⊗ₘ compareMap L hN Y Z) ≫
        opsS.compose (compareObj L X) (compareObj L Y) (compareObj L Z)) ≫
        π (compareObj L X) (compareObj L Z)
    simp only [Category.assoc, compareMap_proj, AlgebraOperations.compose_proj,
      tensorHom_comp_tensorHom_assoc]
    rw [← tensorHom_comp_tensorHom_assoc]
    change _ = (π X Y ⊗ₘ π Y Z) ≫ (N.map X.carrier Y.carrier ⊗ₘ N.map Y.carrier Z.carrier) ≫
      eComp V (N.obj X.carrier) (N.obj Y.carrier) (N.obj Z.carrier)
    rw [← N.map_comp, ← Category.assoc, opsP.compose_proj, Category.assoc]

theorem compare_fullyFaithful :
    letI := opsP.enrichment
    letI := imageEnrichment (N := N) opsS
    EnrichedFullyFaithful (compare L hN opsP opsS) := by
  intro X Y
  change IsIso (compareHomIso L hN X Y).hom
  infer_instance

private def conjugateAlgebra (Y : AlgebraData S) {B : D} (i : ⟪B⟫ ≅ ⟪Y.carrier⟫) :
    AlgebraData S where
  carrier := B
  action := S.functor.forget.map i.hom ≫ Y.action ≫ i.inv
  unit := by
    have h := app_natural_assoc S.η (X := B) (Y := Y.carrier) i.hom (Y.action ≫ i.inv)
    rw [forget_id_map] at h
    rw [← h, ← Category.assoc (appHom S.η Y.carrier), Y.unit]
    exact (congrArg (i.hom ≫ ·) (Category.id_comp i.inv)).trans i.hom_inv_id
  assoc := by
    simp only [Functor.map_comp, Category.assoc]
    have h := app_natural_assoc S.μ (X := B) (Y := Y.carrier) i.hom (Y.action ≫ i.inv)
    rw [forget_comp_map] at h
    rw [← h, ← Category.assoc (appHom S.μ Y.carrier), Y.assoc]
    simp only [Category.assoc]
    have hc : S.functor.forget.map i.inv ≫ S.functor.forget.map i.hom ≫ Y.action ≫ i.inv =
        Y.action ≫ i.inv := by
      rw [← S.functor.forget.map_comp_assoc i.inv i.hom, i.inv_hom_id,
        S.functor.forget.map_id, Category.id_comp]
    rw [hc]

open private isAlgebraHom_iff from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedMonad

private def algebraIso {X Y : AlgebraData S}
    (i : ⟪X.carrier⟫ ≅ ⟪Y.carrier⟫)
    (h : X.action ≫ i.hom = S.functor.forget.map i.hom ≫ Y.action) :
    letI := opsS.enrichment
    ⟪X⟫ ≅ ⟪Y⟫ := by
  letI := opsS.enrichment
  let U := (EnrichedAlgebra.forgetWith opsS).forget
  have map_inj {A B : AlgebraData S} {f g : ⟪A⟫ ⟶ ⟪B⟫}
      (e : U.map f = U.map g) : f = g :=
    congrArg arr (hom_ext (congrArg pt e))
  have hi : Y.action ≫ i.inv = S.functor.forget.map i.inv ≫ X.action := by
    apply (cancel_mono i.hom).mp
    rw [Category.assoc, i.inv_hom_id, Category.comp_id, Category.assoc, h,
      ← Functor.map_comp_assoc, i.inv_hom_id]
    exact ((congrArg (· ≫ Y.action) (S.functor.forget.map_id ⟪Y.carrier⟫)).trans
      (Category.id_comp _)).symm
  let f : ⟪X⟫ ⟶ ⟪Y⟫ := arr (lift (pt i.hom) ((isAlgebraHom_iff i.hom).mp h))
  let g : ⟪Y⟫ ⟶ ⟪X⟫ := arr (lift (pt i.inv) ((isAlgebraHom_iff i.inv).mp hi))
  have hf : U.map f = i.hom := by
    change arr (lift (pt i.hom) _ ≫ π X Y) = i.hom
    rw [lift_π, ForgetEnrichment.homOf_homTo]
  have hg : U.map g = i.inv := by
    change arr (lift (pt i.inv) _ ≫ π Y X) = i.inv
    rw [lift_π, ForgetEnrichment.homOf_homTo]
  exact
    { hom := f
      inv := g
      hom_inv_id := map_inj (by rw [U.map_comp, hf, hg, i.hom_inv_id, U.map_id]; rfl)
      inv_hom_id := map_inj (by rw [U.map_comp, hf, hg, i.inv_hom_id, U.map_id]; rfl) }

private def imageIso {X Y : AlgebraImage N S}
    (i : letI := opsS.enrichment; ⟪X.val⟫ ≅ ⟪Y.val⟫) :
    letI := imageEnrichment (N := N) opsS
    ⟪X⟫ ≅ ⟪Y⟫ := by
  letI := opsS.enrichment
  letI := imageEnrichment (N := N) opsS
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact arr (pt i.hom)
  · exact arr (pt i.inv)
  · exact i.hom_inv_id
  · exact i.inv_hom_id

private def preimageAlgebra (Y : AlgebraImage N S) : AlgebraData L.monad :=
  let k := Y.property.choose
  let i := Classical.choice Y.property.choose_spec
  let B := conjugateAlgebra Y.val i
  liftAlgebra L hN (X := k) B.action B.unit B.assoc

private def preimageAlgebraIso (Y : AlgebraImage N S) :
    letI := opsP.enrichment
    letI := imageEnrichment (N := N) opsS
    ⟪(compare L hN opsP opsS).obj (preimageAlgebra L hN Y)⟫ ≅ ⟪Y⟫ := by
  letI := imageEnrichment (N := N) opsS
  let k := Y.property.choose
  let i : ⟪N.obj k⟫ ≅ ⟪Y.val.carrier⟫ := Classical.choice Y.property.choose_spec
  let B := conjugateAlgebra Y.val i
  apply imageIso opsS
  apply algebraIso opsS i
  change (compareObj L (liftAlgebra L hN (X := k) B.action B.unit B.assoc)).action ≫ i.hom =
    S.functor.forget.map i.hom ≫ Y.val.action
  rw [compareObj_liftAlgebra_action]
  change (S.functor.forget.map i.hom ≫ Y.val.action ≫ i.inv) ≫ i.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Equivalence over the original fully faithful functor with the full enriched
subcategory of algebras whose carriers are in its essential image. -/
def equivalence :
    @EnrichedEquivalence V _ _ (AlgebraData L.monad) opsP.enrichment
      (AlgebraImage N S) (imageEnrichment (N := N) opsS) := by
  letI := opsP.enrichment
  letI := imageEnrichment (N := N) opsS
  exact equivalenceOfFullyFaithful (compare L hN opsP opsS) (compare_fullyFaithful L hN opsP opsS)
    (preimageAlgebra L hN) (preimageAlgebraIso L hN opsP opsS)

end AlgebraComparisonProof

/-- The algebra comparison has the stated action on objects and all hom-objects. -/
theorem algebraComparison : AlgebraComparison := by
  intro V _ _ _ C _ D _ N S L hN opsP opsS
  refine ⟨equivalence L hN opsP opsS, fun _ ↦ rfl, fun _ ↦ HEq.rfl, ?_⟩
  intro X Y
  change compareMap L hN X Y ≫ EnrichedAlgebra.π (compareObj L X) (compareObj L Y) ≫
    𝟙 _ = _
  rw [Category.comp_id, compareMap_proj]

end TopicsUA.EnrichedMonadRestriction
