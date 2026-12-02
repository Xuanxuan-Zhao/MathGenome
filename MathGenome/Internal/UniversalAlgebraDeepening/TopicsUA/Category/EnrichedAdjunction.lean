import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedAdjunction

/-! The hom-object and unit–counit descriptions of enriched adjunctions. -/

noncomputable section

namespace TopicsUA

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed

set_option backward.isDefEq.respectTransparency false

universe w v u u' i

/-- An enriched adjunction specified by its natural hom-object isomorphisms. -/
abbrev EnrichedAdjunction : EnrichedAdjunctionSpec.AdjunctionType := @EnrichedAdjunctionSpec.HomIsoData

/-- An enriched adjunction specified by a strict unit and counit with both triangle identities. -/
abbrev EnrichedAdjunctionUnitCounit : EnrichedAdjunctionSpec.AdjunctionType :=
  @EnrichedAdjunctionSpec.UnitCounitData

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {C : Type u} [EnrichedCategory V C] {D : Type u'} [EnrichedCategory V D]
  {F : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}

private theorem whisker_eId_left {X Y : C} (f : 𝟙_ V ⟶ X ⟶[V] Y) :
    eId V X ≫ enrichedPostcomp X f = f := by
  change eId V X ≫ (ρ_ _).inv ≫ _ ◁ f ≫ eComp V X X Y = f
  rw [← rightUnitor_inv_comp_tensorHom_assoc, ← unitors_inv_equal,
    leftUnitor_inv_comp_tensorHom_assoc, e_id_comp, Category.comp_id]

private theorem whisker_eId_right {X Y : C} (f : 𝟙_ V ⟶ X ⟶[V] Y) :
    eId V Y ≫ enrichedPrecomp f Y = f := by
  change eId V Y ≫ (λ_ _).inv ≫ f ▷ _ ≫ eComp V X Y Y = f
  rw [← leftUnitor_inv_comp_tensorHom_assoc, unitors_inv_equal,
    rightUnitor_inv_comp_tensorHom_assoc, e_comp_id, Category.comp_id]

namespace EnrichedAdjunction

attribute [reassoc] EnrichedAdjunctionSpec.HomIsoData.naturality_left
  EnrichedAdjunctionSpec.HomIsoData.naturality_right

@[reassoc]
theorem inv_naturality_left (a : EnrichedAdjunction F G) (x x' : C) (y : D) :
    eComp V x x' (G.obj y) ≫ (a.homIso x y).inv =
      (F.map x x' ⊗ₘ (a.homIso x' y).inv) ≫ eComp V (F.obj x) (F.obj x') y := by
  apply (cancel_mono (a.homIso x y).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, tensorHom_def'_assoc,
    a.naturality_left, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id, Category.id_comp]

@[reassoc]
theorem inv_naturality_right (a : EnrichedAdjunction F G) (x : C) (y y' : D) :
    ((x ⟶[V] G.obj y) ◁ G.map y y') ≫ eComp V x (G.obj y) (G.obj y') ≫ (a.homIso x y').inv =
      ((a.homIso x y).inv ▷ (y ⟶[V] y')) ≫ eComp V (F.obj x) y y' := by
  apply (cancel_mono (a.homIso x y').hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    a.naturality_right, tensorHom_def_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id, id_whiskerRight, Category.id_comp]

/-- The unit component is the transpose of the enriched identity. -/
def unitApp (a : EnrichedAdjunction F G) (x : C) : 𝟙_ V ⟶ x ⟶[V] G.obj (F.obj x) :=
  eId V (F.obj x) ≫ (a.homIso x (F.obj x)).hom

/-- The counit component is the inverse transpose of the enriched identity. -/
def counitApp (a : EnrichedAdjunction F G) (y : D) : 𝟙_ V ⟶ F.obj (G.obj y) ⟶[V] y :=
  eId V (G.obj y) ≫ (a.homIso (G.obj y) y).inv

theorem hom_eq (a : EnrichedAdjunction F G) (x : C) (y : D) :
    (a.homIso x y).hom = G.map (F.obj x) y ≫ enrichedPrecomp (a.unitApp x) (G.obj y) := by
  change _ = G.map _ _ ≫ (λ_ _).inv ≫ a.unitApp x ▷ _ ≫ eComp V _ _ _
  rw [leftUnitor_inv_naturality_assoc, unitApp, ← tensorHom_def'_assoc,
    ← whiskerRight_comp_tensorHom_assoc, ← a.naturality_right, e_id_comp_assoc]

theorem inv_eq (a : EnrichedAdjunction F G) (x : C) (y : D) :
    (a.homIso x y).inv = F.map x (G.obj y) ≫ enrichedPostcomp (F.obj x) (a.counitApp y) := by
  change _ = F.map _ _ ≫ (ρ_ _).inv ≫ _ ◁ a.counitApp y ≫ eComp V _ _ _
  rw [rightUnitor_inv_naturality_assoc, counitApp, ← tensorHom_def_assoc,
    ← whiskerLeft_comp_tensorHom_assoc, ← a.inv_naturality_left, e_comp_id_assoc]

/-- The unit is strictly enriched natural. -/
def unit (a : EnrichedAdjunction F G) :
    StrictNatTrans (EnrichedFunctor.id V C) (F.comp V G) where
  app := a.unitApp
  naturality := by
    intro x x'
    change 𝟙 _ ≫ enrichedPostcomp x (a.unitApp x') =
      (F.map x x' ≫ G.map (F.obj x) (F.obj x')) ≫ enrichedPrecomp (a.unitApp x) (G.obj (F.obj x'))
    rw [Category.id_comp, Category.assoc, ← a.hom_eq, unitApp]
    change (ρ_ (x ⟶[V] x')).inv ≫ (x ⟶[V] x') ◁
      (eId V (F.obj x') ≫ (a.homIso x' (F.obj x')).hom) ≫ eComp V x x' (G.obj (F.obj x')) = _
    rw [whiskerLeft_comp_assoc, ← a.naturality_left, whisker_exchange_assoc,
      ← rightUnitor_inv_naturality_assoc, e_comp_id_assoc]

/-- The counit is strictly enriched natural. -/
def counit (a : EnrichedAdjunction F G) :
    StrictNatTrans (G.comp V F) (EnrichedFunctor.id V D) where
  app := a.counitApp
  naturality := by
    intro y y'
    change (G.map y y' ≫ F.map (G.obj y) (G.obj y')) ≫ enrichedPostcomp (F.obj (G.obj y)) (a.counitApp y') =
      𝟙 _ ≫ enrichedPrecomp (a.counitApp y) y'
    rw [Category.id_comp, Category.assoc, ← a.inv_eq, counitApp]
    change _ = (λ_ _).inv ≫ (eId V (G.obj y) ≫ (a.homIso (G.obj y) y).inv) ▷ _ ≫ eComp V _ _ _
    rw [comp_whiskerRight_assoc, ← a.inv_naturality_right, ← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, e_id_comp_assoc]

/-- Pass from hom-object isomorphisms to strict unit and counit data. -/
def toUnitCounit (a : EnrichedAdjunction F G) : EnrichedAdjunctionUnitCounit F G where
  unit := a.unit
  counit := a.counit
  left_triangle x := by
    have h : a.unitApp x ≫ (a.homIso x (F.obj x)).inv = eId V (F.obj x) := by
      simp [unitApp]
    rw [a.inv_eq] at h
    rw [← h]
    change _ = a.unitApp x ≫ F.map x (G.obj (F.obj x)) ≫ (ρ_ _).inv ≫ _ ◁ _ ≫ eComp V _ _ _
    rw [← Category.assoc (a.unitApp x), rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc,
      ← unitors_inv_equal]
    rfl
  right_triangle y := by
    have h : a.counitApp y ≫ (a.homIso (G.obj y) y).hom = eId V (G.obj y) := by
      simp [counitApp]
    rw [a.hom_eq] at h
    rw [← h]
    change _ = a.counitApp y ≫ G.map (F.obj (G.obj y)) y ≫ (λ_ _).inv ≫ _ ▷ _ ≫ eComp V _ _ _
    rw [← Category.assoc (a.counitApp y), leftUnitor_inv_naturality_assoc, ← tensorHom_def'_assoc]
    rfl

end EnrichedAdjunction


open private map_precomp map_postcomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics

@[reassoc]
private theorem whisker_middle {W X Y Z : C} (f : 𝟙_ V ⟶ X ⟶[V] Y) :
    enrichedPostcomp W f ▷ (Y ⟶[V] Z) ≫ eComp V W Y Z =
      (W ⟶[V] X) ◁ enrichedPrecomp f Z ≫ eComp V W X Z := by
  change ((ρ_ _).inv ≫ _ ◁ f ≫ eComp V W X Y) ▷ _ ≫ eComp V W Y Z =
    _ ◁ ((λ_ _).inv ≫ f ▷ _ ≫ eComp V X Y Z) ≫ eComp V W X Z
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← e_assoc',
    whisker_assoc_assoc, Iso.inv_hom_id_assoc, triangle_assoc_comp_right_inv_assoc,
    whiskerLeft_comp_assoc, whiskerLeft_comp_assoc]

@[reassoc]
private theorem comp_precomp {X Y : C} (f : 𝟙_ V ⟶ X ⟶[V] Y) (Z T : C) :
    eComp V Y Z T ≫ enrichedPrecomp f T = enrichedPrecomp f Z ▷ _ ≫ eComp V X Z T :=
  eComp_eHomWhiskerRight V (ForgetEnrichment.homOf V f)
    (ForgetEnrichment.of V Z) (ForgetEnrichment.of V T)

@[reassoc]
private theorem precomp_postcomp {X Y Z T : C} (f : 𝟙_ V ⟶ X ⟶[V] Y) (g : 𝟙_ V ⟶ Z ⟶[V] T) :
    enrichedPrecomp f Z ≫ enrichedPostcomp X g =
      enrichedPostcomp Y g ≫ enrichedPrecomp f T :=
  (eHom_whisker_exchange V (ForgetEnrichment.homOf V f) (ForgetEnrichment.homOf V g)).symm

namespace EnrichedAdjunctionUnitCounit

variable (a : EnrichedAdjunctionUnitCounit F G)

private abbrev eta (x : C) : 𝟙_ V ⟶ x ⟶[V] G.obj (F.obj x) := a.unit.app x

private abbrev epsilon (y : D) : 𝟙_ V ⟶ F.obj (G.obj y) ⟶[V] y := a.counit.app y

/-- Transpose a hom-object by applying the right adjoint and precomposing with the unit. -/
def transpose (x : C) (y : D) : (F.obj x ⟶[V] y) ⟶ (x ⟶[V] G.obj y) :=
  G.map (F.obj x) y ≫ enrichedPrecomp (a.eta x) (G.obj y)

/-- Inverse transpose by applying the left adjoint and postcomposing with the counit. -/
def untranspose (x : C) (y : D) : (x ⟶[V] G.obj y) ⟶ (F.obj x ⟶[V] y) :=
  F.map x (G.obj y) ≫ enrichedPostcomp (F.obj x) (a.epsilon y)

@[reassoc]
private theorem unit_naturality (x x' : C) :
    F.map x x' ≫ G.map (F.obj x) (F.obj x') ≫
      enrichedPrecomp (a.eta x) (G.obj (F.obj x')) =
        enrichedPostcomp x (a.eta x') := by
  have h := a.unit.naturality_hom x x'
  change 𝟙 _ ≫ enrichedPostcomp x (a.eta x') = (F.map x x' ≫ G.map _ _) ≫
    enrichedPrecomp (a.eta x) (G.obj (F.obj x')) at h
  simpa only [Category.assoc, Category.id_comp] using h.symm

@[reassoc]
private theorem counit_naturality (y y' : D) :
    G.map y y' ≫ F.map (G.obj y) (G.obj y') ≫
      enrichedPostcomp (F.obj (G.obj y)) (a.epsilon y') =
        enrichedPrecomp (a.epsilon y) y' := by
  have h := a.counit.naturality_hom y y'
  change (G.map y y' ≫ F.map _ _) ≫ enrichedPostcomp (F.obj (G.obj y)) (a.epsilon y') =
    𝟙 _ ≫ enrichedPrecomp (a.epsilon y) y' at h
  simpa only [Category.assoc, Category.id_comp] using h

private theorem transpose_untranspose (x : C) (y : D) :
    a.transpose x y ≫ a.untranspose x y = 𝟙 _ := by
  have h := congrArg (ForgetEnrichment.homOf V) (a.left_triangle x)
  rw [ForgetEnrichment.homOf_comp, ForgetEnrichment.homOf_eId] at h
  simp only [transpose, untranspose, Category.assoc]
  rw [reassoc_of% (map_precomp F (a.eta x) (G.obj y)),
    precomp_postcomp (X := F.obj x) (Y := F.obj (G.obj (F.obj x)))
      (Z := F.obj (G.obj y)) (T := y) (a.eta x ≫ F.map x (G.obj (F.obj x))) (a.epsilon y),
    a.counit_naturality_assoc, ← eHomWhiskerRight_comp, h]
  exact eHomWhiskerRight_id V (ForgetEnrichment.of V (F.obj x)) (ForgetEnrichment.of V y)

private theorem untranspose_transpose (x : C) (y : D) :
    a.untranspose x y ≫ a.transpose x y = 𝟙 _ := by
  have h := congrArg (ForgetEnrichment.homOf V (X := G.obj y) (Y := G.obj y)) (a.right_triangle y)
  rw [ForgetEnrichment.homOf_comp V (a.eta (G.obj y))
    (a.epsilon y ≫ G.map (F.obj (G.obj y)) y), ForgetEnrichment.homOf_eId] at h
  simp only [transpose, untranspose, Category.assoc]
  rw [reassoc_of% (map_postcomp G (F.obj x) (a.epsilon y)), ← precomp_postcomp, a.unit_naturality_assoc,
    ← eHomWhiskerLeft_comp, h]
  exact eHomWhiskerLeft_id V (ForgetEnrichment.of V x) (ForgetEnrichment.of V (G.obj y))

/-- The strict unit and counit give a natural isomorphism of enriched hom-objects. -/
def toAdjunction : EnrichedAdjunction F G where
  homIso x y := ⟨a.transpose x y, a.untranspose x y,
    a.transpose_untranspose x y, a.untranspose_transpose x y⟩
  naturality_left x x' y := by
    change _ ≫ eComp V _ _ _ ≫ a.transpose x y =
      _ ◁ a.transpose x' y ≫ eComp V _ _ _
    rw [transpose, transpose, G.map_comp_assoc, comp_precomp,
      ← tensorHom_id, tensorHom_comp_tensorHom_assoc, tensorHom_def'_assoc,
      ← comp_whiskerRight_assoc]
    simp only [Category.id_comp, Category.assoc]
    rw [a.unit_naturality, whisker_middle, ← whiskerLeft_comp_assoc]
  naturality_right x y y' := by
    change eComp V _ _ _ ≫ a.transpose x y' =
      (a.transpose x y ⊗ₘ G.map y y') ≫ eComp V _ _ _
    rw [transpose, transpose, G.map_comp_assoc, comp_precomp,
      tensorHom_comp_whiskerRight_assoc]

end EnrichedAdjunctionUnitCounit

namespace EnrichedAdjunction

/-- The enriched hom-isomorphism and strict unit–counit descriptions are equivalent. -/
def unitCounitEquiv (F : EnrichedFunctor V C D) (G : EnrichedFunctor V D C) :
    EnrichedAdjunction F G ≃ EnrichedAdjunctionUnitCounit F G where
  toFun := toUnitCounit
  invFun := EnrichedAdjunctionUnitCounit.toAdjunction
  left_inv a := by
    apply EnrichedAdjunctionSpec.HomIsoData.ext
    funext x y
    apply Iso.ext
    exact (a.hom_eq x y).symm
  right_inv a := by
    apply EnrichedAdjunctionSpec.UnitCounitData.ext
    · apply StrictNatTrans.ext
      funext x
      change eId V (F.obj x) ≫ G.map (F.obj x) (F.obj x) ≫
        enrichedPrecomp (a.unit.app x) (G.obj (F.obj x)) = _
      rw [G.map_id_assoc, whisker_eId_right]
    · apply StrictNatTrans.ext
      funext y
      change eId V (G.obj y) ≫ F.map (G.obj y) (G.obj y) ≫
        enrichedPostcomp (F.obj (G.obj y)) (a.counit.app y) = _
      rw [F.map_id_assoc, whisker_eId_left]

theorem bridge : EnrichedAdjunctionSpec.Bridge := by
  intro V _ _ C _ D _ F G
  exact ⟨unitCounitEquiv F G, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

end EnrichedAdjunction

namespace EnrichedAdjunction

open WeightedLimitsSpec WeightedLimits

/-- Reversing both enriched categories interchanges the left and right adjoints. -/
def oppositeAdjunction [BraidedCategory V] (a : EnrichedAdjunction F G) :
    EnrichedAdjunction (opposite G) (opposite F) where
  homIso y x := (a.homIso x.unop y.unop).symm
  naturality_left y y' x := by
    change (G.map y'.unop y.unop ▷ _) ≫ eComp V (Opposite.op (G.obj y.unop))
      (Opposite.op (G.obj y'.unop)) x ≫ (a.homIso x.unop y.unop).inv =
        _ ◁ (a.homIso x.unop y'.unop).inv ≫ eComp V y y' (Opposite.op (F.obj x.unop))
    simp only [eComp_op_eq, Category.assoc]
    change _ ≫ (β_ _ _).hom ≫ _ = _ ≫ (β_ _ _).hom ≫ _
    erw [braiding_naturality_left_assoc, braiding_naturality_right_assoc]
    exact congrArg (_ ≫ ·) (a.inv_naturality_right x.unop y'.unop y.unop)
  naturality_right y x x' := by
    change eComp V (Opposite.op (G.obj y.unop)) x x' ≫ (a.homIso x'.unop y.unop).inv =
      ((a.homIso x.unop y.unop).inv ⊗ₘ F.map x'.unop x.unop) ≫
        eComp V y (Opposite.op (F.obj x.unop)) (Opposite.op (F.obj x'.unop))
    rw [tensorHom_eComp_op_eq, eComp_op_eq]
    simp only [Opposite.unop_op, Category.assoc]
    rw [a.inv_naturality_left]

section Weighted

variable {I : Type i} [EnrichedCategory V I] [EnrichedBase.{w, v, i} V]

open private isoOfComponents postcomp_π
  from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

/-- The diagram of hom-objects into an adjoint vertex is pointwise the adjunction
isomorphism, with enriched naturality in the indexing category. -/
private def sectionsIso (a : EnrichedAdjunction F G) (J : EnrichedFunctor V I Cᵒᵖ) (y : D) :
    StrictNatIso (sections J (G.obj y)) (sections (J.comp V (opposite F)) y) := by
  let t := StrictNatTrans.whiskerLeft J
    (relativeHom (opposite F) (a.oppositeAdjunction.unitApp (Opposite.op y)))
  refine isoOfComponents (fun d ↦ (a.homIso (J.obj d).unop y).inv) ?_ (fun _ ↦ inferInstance)
  have h (d : I) : t.app d = MonoidalClosed.curry' ((a.homIso (J.obj d).unop y).inv) :=
    congrArg MonoidalClosed.curry' (a.oppositeAdjunction.hom_eq (Opposite.op y) (J.obj d)).symm
  have hn := t.naturality
  unfold StrictNaturality at hn ⊢
  intro d e
  simpa only [h, EnrichedFunctor.comp_map, Category.assoc] using! hn d e

private theorem sectionsIso_inv_app (a : EnrichedAdjunction F G) (J : EnrichedFunctor V I Cᵒᵖ)
    (y : D) (d : I) :
    MonoidalClosed.uncurry' ((a.sectionsIso J y).inv.app d) =
      (a.homIso (J.obj d).unop y).hom := by
  change MonoidalClosed.uncurry' (MonoidalClosed.curry' (inv (a.homIso (J.obj d).unop y).inv)) = _
  rw [MonoidalClosed.uncurry'_curry']
  exact IsIso.inv_eq_of_hom_inv_id (a.homIso (J.obj d).unop y).inv_hom_id

/-- The comparison for the transported cone is the composite of adjunction and
the original comparison, using the natural hom-object of the weighted families. -/
private theorem comparison_mapFamily (a : EnrichedAdjunction F G) {W : EnrichedFunctor V I V}
    {J : EnrichedFunctor V I Cᵒᵖ} {x : C} (c : SectionCone W J x) (y : D) :
    comparison (mapFamily F c) y ≫
      eHomWhiskerLeft V (StrictEnrichedFunctor.of W) (a.sectionsIso J y).inv =
        (a.homIso x y).hom ≫ comparison c (G.obj y) := by
  apply NaturalHom.hom_ext
  intro d
  simp only [Category.assoc]
  rw [postcomp_π (a.sectionsIso J y).inv, sectionsIso_inv_app]
  have hl : comparison (mapFamily F c) y ≫ NaturalHom.π W (sections (J.comp V (opposite F)) y) d =
      component (mapFamily F c) y d := comparison_spec (mapFamily F c) y d
  have hr : comparison c (G.obj y) ≫ NaturalHom.π W (sections J (G.obj y)) d =
      component c (G.obj y) d := comparison_spec c (G.obj y) d
  rw [reassoc_of% hl, hr]
  let b := (J.obj d).unop
  change MonoidalClosed.curry (leg (mapFamily F c) d ▷ (F.obj x ⟶[V] y) ≫
      eComp V (F.obj b) (F.obj x) y) ≫ (ihom (W.obj d)).map (a.homIso b y).hom =
    (a.homIso x y).hom ≫ MonoidalClosed.curry (leg c d ▷ (x ⟶[V] G.obj y) ≫ eComp V b x (G.obj y))
  rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left]
  congr 1
  rw [mapFamily_leg, comp_whiskerRight_assoc]
  simp only [Category.assoc]
  rw [a.naturality_left b x y, ← whisker_exchange_assoc]

/-- Enriched left adjoints preserve the universal property in the common
orientation of weighted families. -/
theorem isUniversal_mapFamily (a : EnrichedAdjunction F G) {W : EnrichedFunctor V I V}
    {J : EnrichedFunctor V I Cᵒᵖ} {x : C} {c : SectionCone W J x} (hc : IsUniversal c) :
    IsUniversal (mapFamily F c) := by
  rw [isUniversal_iff] at hc ⊢
  intro y
  let e := (a.sectionsIso J y).toIso.symm
  let k := eHomWhiskerLeft V (StrictEnrichedFunctor.of W) e.hom
  have : IsIso k := by
    change IsIso (((eHomFunctor V (EnrichedFunctorCategory V I V)).obj
      (Opposite.op (StrictEnrichedFunctor.of W))).map e.hom)
    infer_instance
  have := hc (G.obj y)
  have : IsIso (comparison (mapFamily F c) y ≫ k) := by
    change IsIso (comparison (mapFamily F c) y ≫
      eHomWhiskerLeft V (StrictEnrichedFunctor.of W) (a.sectionsIso J y).inv)
    rw [a.comparison_mapFamily c y]
    infer_instance
  exact IsIso.of_isIso_comp_right _ k

/-- A left enriched adjoint preserves colimits of every small weight. -/
theorem preservesColimits (a : EnrichedAdjunction F G) (W : EnrichedFunctor V Iᵒᵖ V) :
    PreservesColimitsOfWeight F W := by
  intro H
  apply (preservesColimit_iff F W H).mpr
  intro x c h
  exact isUniversal_mapFamily a (J := opposite H) h

/-- A right enriched adjoint preserves limits of every small weight. -/
theorem preservesLimits (a : EnrichedAdjunction F G) (W : EnrichedFunctor V I V) :
    PreservesLimitsOfWeight G W := by
  intro H
  apply (preservesLimit_iff G W H).mpr
  intro x c h
  exact isUniversal_mapFamily (oppositeAdjunction a) (J := doubleOpposite H) h

end Weighted

end EnrichedAdjunction

end TopicsUA
