import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedMonad
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
Enriched monads and their Eilenberg–Moore categories.

The algebra enrichment requires only equalizers in the monoidal base.
`EnrichedNaturalHomSpec.baseHasEqualizers` supplies them under the chapter's base assumptions.
-/

noncomputable section

namespace TopicsUA

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory
open EnrichedMonadSpec (appHom AlgebraOperations precomposeAction postcomposeAction IsAlgebraHom)

universe w v u u'

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]

/-- A monad with strict enriched unit and multiplication. -/
abbrev EnrichedMonad := @EnrichedMonadSpec.MonadData

/-- A map of enriched monads. -/
abbrev EnrichedMonadHom := @EnrichedMonadSpec.HomData

/-- An algebra for an enriched monad. -/
abbrev EnrichedAlgebra := @EnrichedMonadSpec.AlgebraData

local notation "U" => ForgetEnrichment V C
local notation "⟪" X "⟫₀" => ForgetEnrichment.of V X

namespace EnrichedMonad

/-- The monad on the category of unit-shaped arrows. -/
def toMonad (P : EnrichedMonad V C) : Monad U where
  toFunctor := P.functor.forget
  η :=
    { app := fun X ↦ appHom P.η (ForgetEnrichment.to V X)
      naturality := fun X Y f ↦ by
        simpa [appHom, StrictNatTrans.forget, EnrichedFunctor.forget, EnrichedFunctor.id] using
          P.η.forget.naturality f }
  μ :=
    { app := fun X ↦ appHom P.μ (ForgetEnrichment.to V X)
      naturality := fun X Y f ↦ by
        simpa [appHom, StrictNatTrans.forget, EnrichedFunctor.forget, EnrichedFunctor.comp] using
          P.μ.forget.naturality f }
  left_unit X := P.left_unit (ForgetEnrichment.to V X)
  right_unit X := P.right_unit (ForgetEnrichment.to V X)
  assoc X := P.assoc (ForgetEnrichment.to V X)

variable {P Q R : EnrichedMonad V C}

/-- Forget the enriched naturality of a monad map. -/
def toMonadHom (p : EnrichedMonadHom P Q) : toMonad P ⟶ toMonad Q where
  toNatTrans := p.toStrictNatTrans.forget
  app_η X := p.unit (ForgetEnrichment.to V X)
  app_μ X := by
    rw [Category.assoc]
    exact p.mul (ForgetEnrichment.to V X)

private theorem appHom_id (P : EnrichedMonad V C) (X : C) :
    appHom (StrictNatTrans.id P.functor) X = 𝟙 ⟪P.functor.obj X⟫₀ := by
  exact ForgetEnrichment.homOf_eId V _

private theorem appHom_comp {S T L : EnrichedFunctor V C C}
    (f : StrictNatTrans S T) (g : StrictNatTrans T L) (X : C) :
    appHom (StrictNatTrans.comp f g) X = appHom f X ≫ appHom g X :=
  ForgetEnrichment.homOf_comp V _ _

/-- The identity monad map. -/
def idHom (P : EnrichedMonad V C) : EnrichedMonadHom P P where
  toStrictNatTrans := StrictNatTrans.id P.functor
  unit X := by rw [appHom_id, Category.comp_id]
  mul X := by
    simp only [appHom_id, Category.comp_id]
    rw [P.functor.forget.map_id ⟪P.functor.obj X⟫₀]
    change appHom P.μ X = 𝟙 ⟪P.functor.obj (P.functor.obj X)⟫₀ ≫
      𝟙 ⟪P.functor.obj (P.functor.obj X)⟫₀ ≫ appHom P.μ X
    rw [Category.id_comp, Category.id_comp]

/-- Compose monad maps by vertical composition on their strict transformations. -/
def compHom (p : EnrichedMonadHom P Q) (q : EnrichedMonadHom Q R) :
    EnrichedMonadHom P R where
  toStrictNatTrans := StrictNatTrans.comp p.toStrictNatTrans q.toStrictNatTrans
  unit X := by
    rw [appHom_comp]
    exact (toMonadHom p ≫ toMonadHom q).app_η ⟪X⟫₀
  mul X := by
    rw [appHom_comp, appHom_comp]
    rw [← Category.assoc (P.functor.forget.map _)]
    exact (toMonadHom p ≫ toMonadHom q).app_μ ⟪X⟫₀

instance : Category (EnrichedMonad V C) where
  Hom := EnrichedMonadHom
  id := idHom
  comp := compHom
  id_comp p := EnrichedMonadSpec.HomData.ext
    (Category.id_comp (obj := StrictEnrichedFunctor V C C) p.toStrictNatTrans)
  comp_id p := EnrichedMonadSpec.HomData.ext
    (Category.comp_id (obj := StrictEnrichedFunctor V C C) p.toStrictNatTrans)
  assoc p q r := EnrichedMonadSpec.HomData.ext
    (Category.assoc (obj := StrictEnrichedFunctor V C C)
      p.toStrictNatTrans q.toStrictNatTrans r.toStrictNatTrans)

theorem monadCategory : EnrichedMonadSpec.MonadCategory := by
  intro V _ _ C _
  exact ⟨inferInstance, fun _ _ ↦ Equiv.refl _, fun _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩

end EnrichedMonad

namespace EnrichedAlgebra

variable {P Q : EnrichedMonad V C}

/-- Compare the algebra data with Mathlib's algebras on the underlying category. -/
def ordinaryObjEquiv (P : EnrichedMonad V C) :
    EnrichedAlgebra P ≃ Monad.Algebra P.toMonad where
  toFun X := ⟨⟪X.carrier⟫₀, X.action, X.unit, X.assoc⟩
  invFun X := ⟨ForgetEnrichment.to V X.A, X.a, X.unit, X.assoc⟩
  left_inv X := by cases X; rfl
  right_inv X := by cases X; rfl

private theorem point_precomp {X Y Z : C} (f : ⟪X⟫₀ ⟶ ⟪Y⟫₀) (g : ⟪Y⟫₀ ⟶ ⟪Z⟫₀) :
    ForgetEnrichment.homTo V g ≫ enrichedPrecomp (ForgetEnrichment.homTo V f) Z =
      ForgetEnrichment.homTo V (f ≫ g) := by
  change ForgetEnrichment.homTo V g ≫ (λ_ _).inv ≫
    ForgetEnrichment.homTo V f ▷ _ ≫ eComp V X Y Z = _
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    ← tensorHom_def_assoc, ForgetEnrichment.homTo_comp, Category.assoc]
  rfl

private theorem point_postcomp {X Y Z : C} (f : ⟪X⟫₀ ⟶ ⟪Y⟫₀) (g : ⟪Y⟫₀ ⟶ ⟪Z⟫₀) :
    ForgetEnrichment.homTo V f ≫ enrichedPostcomp X (ForgetEnrichment.homTo V g) =
      ForgetEnrichment.homTo V (f ≫ g) := by
  change ForgetEnrichment.homTo V f ≫ (ρ_ _).inv ≫
    _ ◁ ForgetEnrichment.homTo V g ≫ eComp V X Y Z = _
  rw [rightUnitor_inv_naturality_assoc, ← unitors_inv_equal,
    ← tensorHom_def_assoc, ForgetEnrichment.homTo_comp, Category.assoc]
  rfl

private theorem isAlgebraHom_iff {X Y : EnrichedAlgebra P} (f : ⟪X.carrier⟫₀ ⟶ ⟪Y.carrier⟫₀) :
    IsAlgebraHom X Y f ↔
      ForgetEnrichment.homTo V f ≫ precomposeAction X Y =
        ForgetEnrichment.homTo V f ≫ postcomposeAction X Y := by
  unfold postcomposeAction
  rw [← Category.assoc, point_precomp]
  change IsAlgebraHom X Y f ↔ ForgetEnrichment.homTo V (X.action ≫ f) =
    ForgetEnrichment.homTo V (P.functor.forget.map f) ≫
      enrichedPostcomp (P.functor.obj X.carrier) (ForgetEnrichment.homTo V Y.action)
  rw [point_postcomp (X := P.functor.obj X.carrier)
    (Y := P.functor.obj Y.carrier) (Z := Y.carrier) (P.functor.forget.map f) Y.action]
  exact Iff.rfl

section Equalizers

variable [HasEqualizers V]

/-- The equalizer of the two algebra action maps. -/
abbrev homObj := @EnrichedMonadSpec.homObj

/-- Inclusion of the hom-object of algebras into the hom-object of their carriers. -/
abbrev π := @EnrichedMonadSpec.proj

@[reassoc]
theorem condition (X Y : EnrichedAlgebra P) :
    π X Y ≫ precomposeAction X Y = π X Y ≫ postcomposeAction X Y :=
  equalizer.condition _ _

theorem hom_ext {X Y : EnrichedAlgebra P} {Z : V} {f g : Z ⟶ homObj X Y}
    (h : f ≫ π X Y = g ≫ π X Y) : f = g :=
  equalizer.hom_ext h

/-- Lift a compatible map with any parameter to the hom-object of algebras. -/
def lift {X Y : EnrichedAlgebra P} {Z : V} (f : Z ⟶ X.carrier ⟶[V] Y.carrier)
    (h : f ≫ precomposeAction X Y = f ≫ postcomposeAction X Y) : Z ⟶ homObj X Y :=
  equalizer.lift f h

@[reassoc (attr := simp)]
theorem lift_π {X Y : EnrichedAlgebra P} {Z : V} (f : Z ⟶ X.carrier ⟶[V] Y.carrier)
    (h : f ≫ precomposeAction X Y = f ≫ postcomposeAction X Y) :
    lift f h ≫ π X Y = f :=
  equalizer.lift_ι f h

theorem homRepresentation : EnrichedMonadSpec.HomRepresentation := by
  intro V _ _ _ C _ P X Y Z f
  constructor
  · intro h
    exact ⟨lift f h, lift_π f h, fun g hg ↦ hom_ext (hg.trans (lift_π f h).symm)⟩
  · rintro ⟨g, rfl, _⟩
    simpa only [Category.assoc] using congrArg (g ≫ ·) (condition X Y)

theorem underlyingArrows : EnrichedMonadSpec.UnderlyingArrows := by
  intro V _ _ _ C _ P X Y f
  exact (isAlgebraHom_iff f).trans (homRepresentation X Y _ _)

open private whisker_middle comp_precomp from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedAdjunction
open private comp_three from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom

omit [HasEqualizers V] in
private theorem identity_condition (X : EnrichedAlgebra P) :
    eId V X.carrier ≫ precomposeAction X X = eId V X.carrier ≫ postcomposeAction X X := by
  simpa only [ForgetEnrichment.homTo_id, ForgetEnrichment.to_of] using
    (isAlgebraHom_iff (𝟙 ⟪X.carrier⟫₀)).mp (by simp [IsAlgebraHom])

private theorem composition_condition (X Y Z : EnrichedAlgebra P) :
    ((π X Y ⊗ₘ π Y Z) ≫ eComp V X.carrier Y.carrier Z.carrier) ≫ precomposeAction X Z =
      ((π X Y ⊗ₘ π Y Z) ≫ eComp V X.carrier Y.carrier Z.carrier) ≫ postcomposeAction X Z := by
  let x : 𝟙_ V ⟶ P.functor.obj X.carrier ⟶[V] X.carrier := ForgetEnrichment.homTo V X.action
  let y : 𝟙_ V ⟶ P.functor.obj Y.carrier ⟶[V] Y.carrier := ForgetEnrichment.homTo V Y.action
  let z : 𝟙_ V ⟶ P.functor.obj Z.carrier ⟶[V] Z.carrier := ForgetEnrichment.homTo V Z.action
  let F := P.functor
  have h₁ : π X Y ≫ enrichedPrecomp x Y.carrier =
      (π X Y ≫ F.map X.carrier Y.carrier) ≫ enrichedPostcomp (F.obj X.carrier) y := by
    simpa only [postcomposeAction, Category.assoc] using condition X Y
  have h₂ : π Y Z ≫ enrichedPrecomp y Z.carrier =
      (π Y Z ≫ F.map Y.carrier Z.carrier) ≫ enrichedPostcomp (F.obj Y.carrier) z := by
    simpa only [postcomposeAction, Category.assoc] using condition Y Z
  rw [Category.assoc, Category.assoc]
  change _ ≫ eComp V X.carrier Y.carrier Z.carrier ≫ enrichedPrecomp x Z.carrier =
    _ ≫ eComp V X.carrier Y.carrier Z.carrier ≫ F.map X.carrier Z.carrier ≫
      enrichedPostcomp (F.obj X.carrier) z
  have post : eComp V (F.obj X.carrier) (F.obj Y.carrier) (F.obj Z.carrier) ≫
      enrichedPostcomp (F.obj X.carrier) z =
        _ ◁ enrichedPostcomp (F.obj Y.carrier) z ≫ eComp V _ _ _ :=
    eComp_eHomWhiskerLeft V ⟪F.obj X.carrier⟫₀ ⟪F.obj Y.carrier⟫₀ (ForgetEnrichment.homOf V z)
  rw [comp_precomp, EnrichedFunctor.map_comp_assoc, post,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_whiskerRight_assoc, h₁,
    ← tensorHom_comp_whiskerRight_assoc, whisker_middle, tensorHom_comp_whiskerLeft_assoc,
    h₂, tensorHom_comp_whiskerLeft_assoc]

/-- The enriched category operations on algebra equalizers. -/
def operations (P : EnrichedMonad V C) : AlgebraOperations P where
  identity X := lift (eId V X.carrier) (identity_condition X)
  compose X Y Z := lift ((π X Y ⊗ₘ π Y Z) ≫ eComp V _ _ _) (composition_condition X Y Z)
  identity_proj X := lift_π _ _
  compose_proj X Y Z := lift_π _ _
  id_comp X Y := by
    apply hom_ext
    simp only [Category.assoc, lift_π, Category.id_comp, whiskerRight_comp_tensorHom_assoc,
      leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]
  comp_id X Y := by
    apply hom_ext
    simp only [Category.assoc, lift_π, Category.id_comp, whiskerLeft_comp_tensorHom_assoc,
      rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]
  assoc W X Y Z := by
    apply hom_ext
    simp only [Category.assoc, lift_π,
      whiskerRight_comp_tensorHom_assoc, whiskerLeft_comp_tensorHom_assoc]
    rw [← comp_three, Iso.inv_hom_id_assoc]

instance enrichedCategory (P : EnrichedMonad V C) : EnrichedCategory V (EnrichedAlgebra P) :=
  (operations P).enrichment

theorem algebraEnrichment : EnrichedMonadSpec.AlgebraEnrichment := by
  intro V _ _ _ C _ P
  exact ⟨operations P⟩

/-- The equalizer projections give the enriched forgetful functor. -/
def forgetWith (ops : AlgebraOperations P) :
    @EnrichedFunctor V _ _ (EnrichedAlgebra P) ops.enrichment C _ := by
  letI := ops.enrichment
  exact
    { obj := fun X ↦ X.carrier
      map := π
      map_id := ops.identity_proj
      map_comp := ops.compose_proj }

/-- Forget the algebra action. -/
def forget (P : EnrichedMonad V C) : EnrichedFunctor V (EnrichedAlgebra P) C :=
  forgetWith (operations P)

theorem forgetful : EnrichedMonadSpec.Forgetful := by
  intro V _ _ _ C _ P ops
  exact ⟨forgetWith ops, rfl, fun X Y ↦ Category.comp_id (π X Y)⟩

/-- The carrier of an algebra restricted along an enriched monad map. -/
def restrictObj (p : EnrichedMonadHom P Q) (X : EnrichedAlgebra Q) : EnrichedAlgebra P where
  carrier := X.carrier
  action := appHom p.toStrictNatTrans X.carrier ≫ X.action
  unit := by rw [← Category.assoc, p.unit, X.unit]
  assoc := by
    have h := p.toStrictNatTrans.forget.naturality X.action
    change P.functor.forget.map X.action ≫ appHom p.toStrictNatTrans X.carrier =
      appHom p.toStrictNatTrans (Q.functor.obj X.carrier) ≫ Q.functor.forget.map X.action at h
    rw [← Category.assoc, p.mul, Category.assoc, Category.assoc, X.assoc,
      ← Category.assoc (appHom p.toStrictNatTrans (Q.functor.obj X.carrier)), ← h,
      Functor.map_comp]
    simp only [Category.assoc]

private theorem restriction_condition (p : EnrichedMonadHom P Q) (X Y : EnrichedAlgebra Q) :
    π X Y ≫ precomposeAction (restrictObj p X) (restrictObj p Y) =
      π X Y ≫ postcomposeAction (restrictObj p X) (restrictObj p Y) := by
  let pX := appHom p.toStrictNatTrans X.carrier
  let pY := appHom p.toStrictNatTrans Y.carrier
  change π X Y ≫ eHomWhiskerRight V (pX ≫ X.action) ⟪Y.carrier⟫₀ =
    π X Y ≫ P.functor.map X.carrier Y.carrier ≫
      eHomWhiskerLeft V ⟪P.functor.obj X.carrier⟫₀ (pY ≫ Y.action)
  rw [eHomWhiskerRight_comp]
  have h : π X Y ≫ eHomWhiskerRight V X.action ⟪Y.carrier⟫₀ =
      π X Y ≫ Q.functor.map X.carrier Y.carrier ≫
        eHomWhiskerLeft V ⟪Q.functor.obj X.carrier⟫₀ Y.action := condition X Y
  have hw := congrArg (fun f ↦ f ≫ eHomWhiskerRight V pX ⟪Y.carrier⟫₀) h
  simp only [Category.assoc] at hw
  rw [hw, eHom_whisker_exchange V pX Y.action, eHomWhiskerLeft_comp]
  have hn := p.toStrictNatTrans.naturality_hom_assoc X.carrier Y.carrier
    (eHomWhiskerLeft V ⟪P.functor.obj X.carrier⟫₀ Y.action)
  exact congrArg (π X Y ≫ ·) hn.symm

/-- The enriched restriction functor for specified algebra equalizer operations. -/
def restrictWith (p : EnrichedMonadHom P Q) (opsP : AlgebraOperations P)
    (opsQ : AlgebraOperations Q) :
    @EnrichedFunctor V _ _ (EnrichedAlgebra Q) opsQ.enrichment
      (EnrichedAlgebra P) opsP.enrichment := by
  letI := opsP.enrichment
  letI := opsQ.enrichment
  refine
    { obj := restrictObj p
      map := fun X Y ↦ lift (π X Y) (restriction_condition p X Y)
      map_id := ?_
      map_comp := ?_ }
  · intro X
    apply hom_ext
    change (opsQ.identity X ≫ lift (X := restrictObj p X) (Y := restrictObj p X) (π X X) _) ≫
      π (restrictObj p X) (restrictObj p X) = _
    rw [Category.assoc, lift_π, opsQ.identity_proj]
    exact (opsP.identity_proj (restrictObj p X)).symm
  · intro X Y Z
    apply hom_ext
    change (opsQ.compose X Y Z ≫ lift (X := restrictObj p X) (Y := restrictObj p Z) (π X Z) _) ≫
      π (restrictObj p X) (restrictObj p Z) =
      ((lift (X := restrictObj p X) (Y := restrictObj p Y) (π X Y) _ ⊗ₘ
        lift (X := restrictObj p Y) (Y := restrictObj p Z) (π Y Z) _) ≫
          opsP.compose _ _ _) ≫ π (restrictObj p X) (restrictObj p Z)
    simp only [Category.assoc, lift_π, opsQ.compose_proj, opsP.compose_proj,
      tensorHom_comp_tensorHom_assoc]
    rfl

/-- Restrict algebras along a morphism of enriched monads. -/
def restrict (p : EnrichedMonadHom P Q) :
    EnrichedFunctor V (EnrichedAlgebra Q) (EnrichedAlgebra P) :=
  restrictWith p (operations P) (operations Q)

theorem restriction : EnrichedMonadSpec.Restriction := by
  intro V _ _ _ C _ P Q p opsP opsQ
  refine ⟨restrictWith p opsP opsQ, fun _ ↦ rfl, fun _ ↦ HEq.rfl, ?_⟩
  intro X Y
  change lift (X := restrictObj p X) (Y := restrictObj p Y) (π X Y) _ ≫
    π (restrictObj p X) (restrictObj p Y) ≫ 𝟙 _ = π X Y
  simp only [Category.comp_id, lift_π]

/-- The ordinary algebra homomorphism associated to a map out of the tensor unit. -/
def ordinaryHomEquiv {X Y : EnrichedAlgebra P} :
    (𝟙_ V ⟶ homObj X Y) ≃ (ordinaryObjEquiv P X ⟶ ordinaryObjEquiv P Y) where
  toFun h :=
    { f := ForgetEnrichment.homOf V (h ≫ π X Y)
      h := ((isAlgebraHom_iff (ForgetEnrichment.homOf V (h ≫ π X Y))).mpr
        (by simpa only [ForgetEnrichment.homTo_homOf, Category.assoc] using
          congrArg (h ≫ ·) (condition X Y))).symm }
  invFun f := lift (ForgetEnrichment.homTo V f.f) ((isAlgebraHom_iff f.f).mp f.h.symm)
  left_inv h := hom_ext (lift_π _ _)
  right_inv f := Monad.Algebra.Hom.ext (by simp only [lift_π, ForgetEnrichment.homOf_homTo])

@[reassoc (attr := simp)]
theorem identity_π (X : EnrichedAlgebra P) : eId V X ≫ π X X = eId V X.carrier :=
  (operations P).identity_proj X

@[reassoc (attr := simp)]
theorem compose_π (X Y Z : EnrichedAlgebra P) :
    eComp V X Y Z ≫ π X Z = (π X Y ⊗ₘ π Y Z) ≫ eComp V X.carrier Y.carrier Z.carrier :=
  (operations P).compose_proj X Y Z

@[reassoc (attr := simp)]
theorem restrict_map_π (p : EnrichedMonadHom P Q) (X Y : EnrichedAlgebra Q) :
    (restrict p).map X Y ≫ π (restrictObj p X) (restrictObj p Y) = π X Y :=
  lift_π _ _

/-- The underlying category of the enrichment maps to the ordinary Eilenberg–Moore category. -/
def ordinaryComparison (P : EnrichedMonad V C) :
    ForgetEnrichment V (EnrichedAlgebra P) ⥤ Monad.Algebra P.toMonad where
  obj X := ordinaryObjEquiv P (ForgetEnrichment.to V X)
  map f := ordinaryHomEquiv (ForgetEnrichment.homTo V f)
  map_id X := by
    apply Monad.Algebra.Hom.ext
    let X' := ForgetEnrichment.to V X
    change ForgetEnrichment.homOf V (ForgetEnrichment.homTo V (𝟙 X) ≫ π X' X') =
      𝟙 ⟪X'.carrier⟫₀
    rw [ForgetEnrichment.homTo_id, identity_π, ForgetEnrichment.homOf_eId]
  map_comp {X Y Z} f g := by
    apply Monad.Algebra.Hom.ext
    let X' := ForgetEnrichment.to V X
    let Y' := ForgetEnrichment.to V Y
    let Z' := ForgetEnrichment.to V Z
    change ForgetEnrichment.homOf V (ForgetEnrichment.homTo V (f ≫ g) ≫ π X' Z') =
      ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫ π X' Y') ≫
        ForgetEnrichment.homOf V (ForgetEnrichment.homTo V g ≫ π Y' Z')
    rw [ForgetEnrichment.homTo_comp, ← ForgetEnrichment.homOf_comp]
    simp only [Category.assoc]
    change ForgetEnrichment.homOf V (_ ≫ _ ≫ eComp V X' Y' Z' ≫ π X' Z') = _
    rw [compose_π X' Y' Z', ← tensorHom_comp_tensorHom_assoc]

instance (P : EnrichedMonad V C) : (ordinaryComparison P).IsEquivalence where
  full.map_surjective f := (ordinaryHomEquiv (V := V)).surjective f
  faithful.map_injective h := (ordinaryHomEquiv (V := V)).injective h
  essSurj.mem_essImage X :=
    ⟨ForgetEnrichment.of V ((ordinaryObjEquiv P).symm X),
      ⟨eqToIso ((ordinaryObjEquiv P).apply_symm_apply X)⟩⟩

/-- The equalizer enrichment has the usual Eilenberg–Moore category as its underlying category. -/
def ordinaryEquivalence (P : EnrichedMonad V C) :
    ForgetEnrichment V (EnrichedAlgebra P) ≌ Monad.Algebra P.toMonad :=
  (ordinaryComparison P).asEquivalence

theorem underlyingCategory : EnrichedMonadSpec.UnderlyingCategory := by
  intro V _ _ _ C _ P
  exact ⟨operations P, EnrichedMonad.toMonad P, ordinaryEquivalence P, rfl,
    fun _ ↦ HEq.rfl, fun _ ↦ HEq.rfl, fun _ ↦ rfl, fun _ ↦ HEq.rfl, fun _ _ _ ↦ HEq.rfl⟩

end Equalizers

end EnrichedAlgebra

namespace EnrichedAdjunctionUnitCounit

variable {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}

/-- The underlying adjunction on categories of unit-shaped arrows. -/
def forgetAdjunction (a : EnrichedAdjunctionUnitCounit F G) : F.forget ⊣ G.forget :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app := fun X ↦ appHom a.unit (ForgetEnrichment.to V X)
          naturality := fun X Y f ↦ by
            simpa [appHom, StrictNatTrans.forget, EnrichedFunctor.forget, EnrichedFunctor.id,
              EnrichedFunctor.comp] using a.unit.forget.naturality f }
      counit :=
        { app := fun Y ↦ appHom a.counit (ForgetEnrichment.to V Y)
          naturality := fun X Y f ↦ by
            simpa [appHom, StrictNatTrans.forget, EnrichedFunctor.forget, EnrichedFunctor.id,
              EnrichedFunctor.comp] using a.counit.forget.naturality f }
      left_triangle := by
        ext X
        have h := congrArg (ForgetEnrichment.homOf V) (a.left_triangle (ForgetEnrichment.to V X))
        simpa [appHom, EnrichedFunctor.forget] using h
      right_triangle := by
        ext Y
        have h := congrArg (ForgetEnrichment.homOf V) (a.right_triangle (ForgetEnrichment.to V Y))
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
          Functor.associator_inv_app, Category.id_comp]
        let Y' := ForgetEnrichment.to V Y
        change ForgetEnrichment.homOf V (a.unit.app (G.obj Y')) ≫
          ForgetEnrichment.homOf V (a.counit.app Y' ≫ G.map (F.obj (G.obj Y')) Y') =
            𝟙 ⟪G.obj Y'⟫₀
        exact (ForgetEnrichment.homOf_comp V _ _).symm.trans
          (h.trans (ForgetEnrichment.homOf_eId V _)) }

private def multiplication (a : EnrichedAdjunctionUnitCounit F G) :
    StrictNatTrans ((F.comp V G).comp V (F.comp V G)) (F.comp V G) where
  app X := a.counit.app (F.obj X) ≫ G.map _ _
  naturality X Y := by
    let T := F.comp V G
    let m (Z : C) : 𝟙_ V ⟶ T.obj (T.obj Z) ⟶[V] T.obj Z :=
      a.counit.app (F.obj Z) ≫ G.map _ _
    have h := (StrictNatTrans.whiskerRight (StrictNatTrans.whiskerLeft F a.counit) G).naturality_hom X Y
    change ((F.map X Y ≫ (G.map (F.obj X) (F.obj Y) ≫ F.map (T.obj X) (T.obj Y))) ≫
        G.map (F.obj (T.obj X)) (F.obj (T.obj Y))) ≫ enrichedPostcomp (T.obj (T.obj X)) (m Y) =
      ((F.map X Y ≫ 𝟙 _) ≫ G.map (F.obj X) (F.obj Y)) ≫ enrichedPrecomp (m X) (T.obj Y) at h
    change ((F.map X Y ≫ G.map (F.obj X) (F.obj Y)) ≫
      (F.map (T.obj X) (T.obj Y) ≫ G.map (F.obj (T.obj X)) (F.obj (T.obj Y)))) ≫
        enrichedPostcomp (T.obj (T.obj X)) (m Y) =
      (F.map X Y ≫ G.map (F.obj X) (F.obj Y)) ≫ enrichedPrecomp (m X) (T.obj Y)
    simpa only [Category.assoc, Category.comp_id] using h

private theorem forget_comp_map {X Y : U} (f : X ⟶ Y) :
    (F.comp V G).forget.map f = G.forget.map (F.forget.map f) := by
  simp only [EnrichedFunctor.forget_map, EnrichedFunctor.forget_obj, EnrichedFunctor.comp_map,
    ForgetEnrichment.homTo_homOf, ForgetEnrichment.to_of, Category.assoc]

/-- The enriched monad induced by a strict enriched adjunction. -/
def toEnrichedMonad (a : EnrichedAdjunctionUnitCounit F G) : EnrichedMonad V C where
  functor := F.comp V G
  η := a.unit
  μ := multiplication a
  left_unit X := a.forgetAdjunction.toMonad.left_unit ⟪X⟫₀
  right_unit X := by
    rw [forget_comp_map]
    exact a.forgetAdjunction.toMonad.right_unit ⟪X⟫₀
  assoc X := by
    rw [forget_comp_map]
    exact a.forgetAdjunction.toMonad.assoc ⟪X⟫₀

end EnrichedAdjunctionUnitCounit

namespace EnrichedAdjunction

/-- The monad of an enriched adjunction given by hom-object isomorphisms. -/
def toEnrichedMonad {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    (a : EnrichedAdjunction F G) : EnrichedMonad V C :=
  a.toUnitCounit.toEnrichedMonad

theorem fromAdjunction : EnrichedMonadSpec.FromAdjunction := by
  intro V _ _ C _ D _ F G a
  exact ⟨EnrichedAdjunction.toUnitCounit a, toEnrichedMonad a, fun _ ↦ rfl, fun _ ↦ rfl,
    rfl, HEq.rfl, fun _ ↦ HEq.rfl⟩

end EnrichedAdjunction

namespace EnrichedMonad

section TypeSpecialization

attribute [local instance] categoryOfEnrichedCategoryType

/-- An enriched monad over Type yields the ordinary monad with the same endofunctor
and with unit and multiplication evaluated at the point of the tensor unit. -/
def toTypeMonad {C : Type u} [EnrichedCategory (Type v) C] (P : EnrichedMonad (Type v) C) :
    Monad C where
  toFunctor := enrichedFunctorTypeEquivFunctor P.functor
  η := (strictNatTransTypeEquiv _ _ P.η)
  μ := (strictNatTransTypeEquiv _ _ P.μ)
  left_unit X := congrArg (fun f : ForgetEnrichment.of (Type v) (P.functor.obj X) ⟶
    ForgetEnrichment.of (Type v) (P.functor.obj X) ↦
      ForgetEnrichment.homTo (Type v) f PUnit.unit) (P.left_unit X)
  right_unit X := congrArg (fun f : ForgetEnrichment.of (Type v) (P.functor.obj X) ⟶
    ForgetEnrichment.of (Type v) (P.functor.obj X) ↦
      ForgetEnrichment.homTo (Type v) f PUnit.unit) (P.right_unit X)
  assoc X := congrArg (fun f : ForgetEnrichment.of (Type v) (P.functor.obj (P.functor.obj (P.functor.obj X))) ⟶
    ForgetEnrichment.of (Type v) (P.functor.obj X) ↦
      ForgetEnrichment.homTo (Type v) f PUnit.unit) (P.assoc X)

theorem typeSpecialization : EnrichedMonadSpec.TypeSpecialization := by
  intro C _ P
  exact ⟨toTypeMonad P, rfl, fun _ ↦ HEq.rfl, fun _ ↦ HEq.rfl⟩

end TypeSpecialization

end EnrichedMonad

end TopicsUA
