import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedNaturalHom
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedLimits
import Batteries.Tactic.OpenPrivate

/-! Weighted limits and colimits in a category enriched in a closed symmetric monoidal base. -/

noncomputable section

namespace TopicsUA.WeightedLimits

open CategoryTheory CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open WeightedLimitsSpec

open private TopicsUA.EnrichedBasicsSpec.map_precomp from MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.EnrichedBasics

set_option backward.isDefEq.respectTransparency false

universe w v i u u'

variable {V : Type v} [Category.{w} V] [MonoidalCategory V]
  {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]

section Closed

variable [MonoidalClosed V]

/-- Enriched naturality into the self-enrichment, written using arrows in the base. -/
private theorem naturality_iff {F G : EnrichedFunctor V K V}
    (f : ∀ x, F.obj x ⟶ G.obj x) :
    StrictNaturality F G (fun x ↦ MonoidalClosed.curry' (f x)) ↔
      ∀ x y, MonoidalClosed.uncurry (F.map x y) ≫ f y =
        f x ▷ (x ⟶[V] y) ≫ MonoidalClosed.uncurry (G.map x y) := by
  unfold StrictNaturality
  apply forall_congr'
  intro x
  apply forall_congr'
  intro y
  change F.map x y ≫ eHomWhiskerLeft V (F.obj x) (f y) =
    G.map x y ≫ eHomWhiskerRight V (f x) (G.obj y) ↔ _
  rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
    MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
    ← MonoidalClosed.uncurry_injective.eq_iff,
    MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_pre_app]

/-- Applying an enriched functor to an arrow with fixed source, then precomposing
with a fixed unit-shaped arrow, is enriched natural in its target. -/
def relativeHom (F : EnrichedFunctor V K L) {a : L} {x : K}
    (f : 𝟙_ V ⟶ a ⟶[V] F.obj x) :
    StrictNatTrans (homFrom x) (F.comp V (homFrom a)) where
  app y := MonoidalClosed.curry' (F.map x y ≫ enrichedPrecomp f (F.obj y))
  naturality := (naturality_iff _).mpr (by
    intro y z
    change MonoidalClosed.uncurry (MonoidalClosed.curry (eComp V x y z)) ≫
          F.map x z ≫ enrichedPrecomp f (F.obj z) =
      (F.map x y ≫ enrichedPrecomp f (F.obj y)) ▷ (y ⟶[V] z) ≫
        MonoidalClosed.uncurry (F.map y z ≫ MonoidalClosed.curry (eComp V a (F.obj y) (F.obj z)))
    have assoc_f : eComp V (F.obj x) (F.obj y) (F.obj z) ≫ enrichedPrecomp f (F.obj z) =
        enrichedPrecomp f (F.obj y) ▷ _ ≫ eComp V a (F.obj y) (F.obj z) :=
      eComp_eHomWhiskerRight V (ForgetEnrichment.homOf V f)
        (ForgetEnrichment.of V (F.obj y)) (ForgetEnrichment.of V (F.obj z))
    rw [MonoidalClosed.uncurry_curry, F.map_comp_assoc, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, assoc_f, comp_whiskerRight_assoc,
      tensorHom_def_assoc]
    simp only [whisker_exchange_assoc])

/-- Pointwise isomorphisms with enriched natural forward maps give strict natural isomorphisms. -/
private def isoOfComponents {F G : EnrichedFunctor V K V}
    (f : ∀ x, F.obj x ⟶ G.obj x)
    (hf : StrictNaturality F G (fun x ↦ MonoidalClosed.curry' (f x)))
    (hi : ∀ x, IsIso (f x)) : StrictNatIso F G := by
  letI (x : K) := hi x
  refine ⟨⟨_, hf⟩, ⟨fun x ↦ MonoidalClosed.curry' (inv (f x)), (naturality_iff _).mpr ?_⟩,
    ?_, ?_⟩
  · intro x y
    have h := (naturality_iff f).mp hf x y
    apply (cancel_epi (f x ▷ (x ⟶[V] y))).mp
    rw [← Category.assoc, ← h, Category.assoc, IsIso.hom_inv_id, Category.comp_id,
      ← comp_whiskerRight_assoc, IsIso.hom_inv_id, id_whiskerRight_assoc]
  · apply StrictNatTrans.ext
    funext x
    change (λ_ (𝟙_ V)).inv ≫
      (MonoidalClosed.curry' (f x) ⊗ₘ MonoidalClosed.curry' (inv (f x))) ≫
        MonoidalClosed.comp _ _ _ = MonoidalClosed.id _
    rw [← MonoidalClosed.curry'_comp, IsIso.hom_inv_id, MonoidalClosed.curry'_id]
  · apply StrictNatTrans.ext
    funext x
    change (λ_ (𝟙_ V)).inv ≫
      (MonoidalClosed.curry' (inv (f x)) ⊗ₘ MonoidalClosed.curry' (f x)) ≫
        MonoidalClosed.comp _ _ _ = MonoidalClosed.id _
    rw [← MonoidalClosed.curry'_comp, IsIso.inv_hom_id, MonoidalClosed.curry'_id]

end Closed

section Sections

variable {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]

private theorem representables_natural (x y : K) :
    EnrichedNaturalHomSpec.IsNatural (homTo (V := V) x) (homTo y)
      (fun d : Kᵒᵖ ↦ (homFrom d.unop).map x y) := by
  intro d e
  let A := d.unop ⟶[V] x
  let B := x ⟶[V] y
  let C := e.unop ⟶[V] d.unop
  change (β_ B C).hom ≫
        (MonoidalClosed.curry ((β_ A C).hom ≫ eComp V e.unop d.unop x) ⊗ₘ
          MonoidalClosed.curry (eComp V e.unop x y)) ≫ eComp V A (e.unop ⟶[V] x) (e.unop ⟶[V] y) =
      (MonoidalClosed.curry (eComp V d.unop x y) ⊗ₘ
        MonoidalClosed.curry ((β_ (d.unop ⟶[V] y) C).hom ≫ eComp V e.unop d.unop y)) ≫
        eComp V A (d.unop ⟶[V] y) (e.unop ⟶[V] y)
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, uncurry_enriched_comp, uncurry_enriched_comp]
  simp only [MonoidalClosed.uncurry_curry, comp_whiskerRight_assoc]
  rw [← e_assoc' V e.unop d.unop x y, braiding_naturality_left_assoc, braiding_tensor_left_hom_assoc,
    Iso.inv_hom_id_assoc]

private theorem sections_natural (J : EnrichedFunctor V D Kᵒᵖ) (x y : K) :
    EnrichedNaturalHomSpec.IsNatural (sections J x) (sections J y)
      (fun d ↦ (homFrom (J.obj d).unop).map x y) := by
  intro d e
  change (β_ (x ⟶[V] y) (d ⟶[V] e)).hom ≫
    ((J.map d e ≫ (homTo x).map (J.obj d) (J.obj e)) ⊗ₘ
      (homFrom (J.obj e).unop).map x y) ≫ eComp V _ _ _ =
    ((homFrom (J.obj d).unop).map x y ⊗ₘ (J.map d e ≫ (homTo y).map (J.obj d) (J.obj e))) ≫
      eComp V _ _ _
  rw [← whiskerRight_comp_tensorHom_assoc, ← braiding_naturality_right_assoc,
    ← whiskerLeft_comp_tensorHom_assoc]
  exact congrArg ((x ⟶[V] y) ◁ J.map d e ≫ ·)
    (representables_natural (V := V) x y (J.obj d) (J.obj e))

/-- The diagram of hom-objects varies enriched-functorially in the vertex. -/
def sectionsFunctor (J : EnrichedFunctor V D Kᵒᵖ) :
    EnrichedFunctor V K (EnrichedFunctorCategory V D V) where
  obj x := StrictEnrichedFunctor.of (sections J x)
  map x y := NaturalHom.lift (fun d ↦ (homFrom (J.obj d).unop).map x y) (sections_natural J x y)
  map_id x := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc]
    change eId V x ≫ NaturalHom.lift _ (sections_natural J x x) ≫
      NaturalHom.π _ _ d = NaturalHom.pointwiseOperations.identity _ ≫ NaturalHom.π _ _ d
    rw [NaturalHom.lift_π, NaturalHom.identity_π, (homFrom (J.obj d).unop).map_id]
  map_comp x y z := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc]
    change eComp V x y z ≫ NaturalHom.lift _ (sections_natural J x z) ≫
      NaturalHom.π _ _ d =
      (_ ⊗ₘ _) ≫ NaturalHom.pointwiseOperations.compose
        (StrictEnrichedFunctor.of (sections J x)) (StrictEnrichedFunctor.of (sections J y))
        (StrictEnrichedFunctor.of (sections J z)) ≫ NaturalHom.π _ _ d
    simp only [NaturalHom.lift_π, NaturalHom.compose_π, tensorHom_comp_tensorHom_assoc]
    exact (homFrom (J.obj d).unop).map_comp x y z

@[reassoc (attr := simp)]
theorem sectionsFunctor_map_π (J : EnrichedFunctor V D Kᵒᵖ) (x y : K) (d : D) :
    (sectionsFunctor J).map x y ≫ NaturalHom.π (sections J x) (sections J y) d =
      (homFrom (J.obj d).unop).map x y := NaturalHom.lift_π _ (sections_natural J x y) d

/-- The functor represented by a universal weighted family. -/
def representation (W : EnrichedFunctor V D V) (J : EnrichedFunctor V D Kᵒᵖ) :
    EnrichedFunctor V K V :=
  (sectionsFunctor J).comp V (homFrom (StrictEnrichedFunctor.of W))

/-- The enriched-natural comparison of the representable with the functor of weighted families. -/
def comparisonNat {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W J x) : StrictNatTrans (homFrom x) (representation W J) :=
  relativeHom (sectionsFunctor J) (NaturalHom.strictEquiv W (sections J x) c)

/-- The comparison on hom-objects induced by composition with the weighted legs. -/
def comparison {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W J x) (y : K) : (x ⟶[V] y) ⟶ NaturalHom.obj W (sections J y) :=
  (sectionsFunctor J).map x y ≫
    enrichedPrecomp (X := StrictEnrichedFunctor.of W) (Y := StrictEnrichedFunctor.of (sections J x))
      (NaturalHom.strictEquiv W (sections J x) c) (StrictEnrichedFunctor.of (sections J y))

private theorem precomp_π {F G H : EnrichedFunctor V D V} (c : StrictNatTrans F G) (d : D) :
    enrichedPrecomp (NaturalHom.strictEquiv F G c) (StrictEnrichedFunctor.of H) ≫
      NaturalHom.π F H d =
    (λ_ (NaturalHom.obj G H)).inv ≫ (c.app d ⊗ₘ NaturalHom.π G H d) ≫
      eComp V (F.obj d) (G.obj d) (H.obj d) := by
  change ((λ_ (NaturalHom.obj G H)).inv ≫ NaturalHom.strictEquiv F G c ▷ _ ≫
    NaturalHom.pointwiseOperations.compose (StrictEnrichedFunctor.of F) (StrictEnrichedFunctor.of G)
      (StrictEnrichedFunctor.of H)) ≫ NaturalHom.π F H d = _
  rw [Category.assoc, Category.assoc]
  rw [NaturalHom.compose_π (StrictEnrichedFunctor.of F) (StrictEnrichedFunctor.of G)
    (StrictEnrichedFunctor.of H)]
  rw [whiskerRight_comp_tensorHom_assoc, NaturalHom.strictEquiv_π]

theorem comparison_spec {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W J x) (y : K) : IsComparison c y (comparison c y) := by
  intro d
  change comparison c y ≫ NaturalHom.π W (sections J y) d = component c y d
  rw [comparison, Category.assoc, precomp_π]
  change NaturalHom.lift _ (sections_natural J x y) ≫
    (λ_ (NaturalHom.obj (sections J x) (sections J y))).inv ≫
    (c.app d ⊗ₘ NaturalHom.π (sections J x) (sections J y) d) ≫ eComp V (W.obj d)
      ((J.obj d).unop ⟶[V] x) ((J.obj d).unop ⟶[V] y) = component c y d
  rw [leftUnitor_inv_naturality_assoc, whiskerLeft_comp_tensorHom_assoc, NaturalHom.lift_π]
  apply MonoidalClosed.uncurry_injective
  change MonoidalClosed.uncurry ((λ_ (x ⟶[V] y)).inv ≫
      (c.app d ⊗ₘ MonoidalClosed.curry (eComp V (J.obj d).unop x y)) ≫
        eComp V (W.obj d) ((J.obj d).unop ⟶[V] x) ((J.obj d).unop ⟶[V] y)) =
      MonoidalClosed.uncurry (component c y d)
  rw [MonoidalClosed.uncurry_natural_left, uncurry_enriched_comp]
  simp only [component, leg, MonoidalClosed.uncurry', MonoidalClosed.uncurry_curry,
    comp_whiskerRight_assoc]
  rw [triangle_assoc_comp_left_inv_assoc]

/-- A weighted family is universal precisely when its canonical comparison is invertible
at each object. -/
theorem isUniversal_iff {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W J x) : IsUniversal c ↔ ∀ y, IsIso (comparison c y) := by
  constructor
  · intro h y
    obtain ⟨f, hf, hi⟩ := h y
    have he : f = comparison c y :=
      NaturalHom.hom_ext (fun d ↦ (hf d).trans (comparison_spec c y d).symm)
    exact he ▸ hi
  · intro h y
    exact ⟨comparison c y, comparison_spec c y, h y⟩

/-- The canonical comparison is an enriched natural isomorphism for a universal cone. -/
def comparisonIso {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    {c : SectionCone W J x} (h : IsUniversal c) :
    StrictNatIso (homFrom x) (representation W J) :=
  isoOfComponents (comparison c) (comparisonNat c).naturality ((isUniversal_iff c).mp h)

theorem representationLaw : RepresentationLaw := by
  intro V _ _ D _ _ K _ W J
  refine ⟨representation W J, fun _ ↦ rfl, ?_, ?_⟩
  · intro y z d
    simp only [eqToHom_refl, id_whiskerRight, Category.id_comp]
    change MonoidalClosed.uncurry ((sectionsFunctor J).map y z ≫
        MonoidalClosed.curry (NaturalHom.pointwiseOperations.compose
          (StrictEnrichedFunctor.of W) (StrictEnrichedFunctor.of (sections J y))
          (StrictEnrichedFunctor.of (sections J z)))) ≫
        NaturalHom.π W (sections J z) d = _
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, Category.assoc]
    rw [NaturalHom.compose_π (StrictEnrichedFunctor.of W)
      (StrictEnrichedFunctor.of (sections J y)) (StrictEnrichedFunctor.of (sections J z))]
    rw [whiskerLeft_comp_tensorHom_assoc, sectionsFunctor_map_π]
    rfl
  · intro x c
    refine ⟨comparisonNat c, fun y ↦ ?_⟩
    change IsComparison c y
      (MonoidalClosed.uncurry' (MonoidalClosed.curry' (comparison c y)) ≫ 𝟙 _)
    simpa only [MonoidalClosed.uncurry'_curry', Category.comp_id] using comparison_spec c y

theorem universalRepresentation : UniversalRepresentation := by
  intro V _ _ D _ _ K _ W J
  refine ⟨representation W J, fun _ ↦ rfl, fun x c h ↦ ⟨comparisonIso h, fun y ↦ ?_⟩⟩
  change IsComparison c y
    (MonoidalClosed.uncurry' (MonoidalClosed.curry' (comparison c y)) ≫ 𝟙 _)
  simpa only [MonoidalClosed.uncurry'_curry', Category.comp_id] using comparison_spec c y

/-- Applying an enriched functor to the hom-objects with a fixed source. -/
private def mapHomFrom (F : EnrichedFunctor V K L) (x : K) :
    StrictNatTrans (homFrom x) (F.comp V (homFrom (F.obj x))) where
  app y := MonoidalClosed.curry' (F.map x y)
  naturality := by
    have h (y : K) : enrichedPrecomp (eId V (F.obj x)) (F.obj y) = 𝟙 _ :=
      e_id_comp V (F.obj x) (F.obj y)
    simpa only [relativeHom, h, Category.comp_id] using
      (relativeHom F (eId V (F.obj x))).naturality

private def mapSections (F : EnrichedFunctor V K L) (J : EnrichedFunctor V D Kᵒᵖ) (x : K) :
    StrictNatTrans (sections J x) (sections (J.comp V (opposite F)) (F.obj x)) where
  app d := MonoidalClosed.curry' (F.map (J.obj d).unop x)
  naturality := by
    have h := (StrictNatTrans.whiskerLeft J (mapHomFrom (opposite F) (Opposite.op x))).naturality
    simpa only [StrictNaturality, StrictNatTrans.whiskerLeft_app, mapHomFrom,
      EnrichedFunctor.comp_map, Category.assoc] using! h

private theorem comp_leg {F G H : EnrichedFunctor V D V}
    (a : StrictNatTrans F G) (b : StrictNatTrans G H) (d : D) :
    MonoidalClosed.uncurry' ((StrictNatTrans.comp a b).app d) =
      MonoidalClosed.uncurry' (a.app d) ≫ MonoidalClosed.uncurry' (b.app d) := by
  have h := MonoidalClosed.curry'_comp (MonoidalClosed.uncurry' (a.app d))
    (MonoidalClosed.uncurry' (b.app d))
  rw [MonoidalClosed.curry'_uncurry', MonoidalClosed.curry'_uncurry'] at h
  apply MonoidalClosed.curry'_injective
  rw [MonoidalClosed.curry'_uncurry', h, StrictNatTrans.comp_app]
  rfl

/-- Applying a functor to the legs of a cone in the common orientation. -/
def mapFamily (F : EnrichedFunctor V K L) {W : EnrichedFunctor V D V}
    {J : EnrichedFunctor V D Kᵒᵖ} {x : K} (c : SectionCone W J x) :
    SectionCone W (J.comp V (opposite F)) (F.obj x) :=
  StrictNatTrans.comp c (mapSections F J x)

@[simp]
theorem mapFamily_leg (F : EnrichedFunctor V K L) {W : EnrichedFunctor V D V}
    {J : EnrichedFunctor V D Kᵒᵖ} {x : K} (c : SectionCone W J x) (d : D) :
    leg (mapFamily F c) d = leg c d ≫ F.map (J.obj d).unop x := by
  rw [leg, mapFamily, comp_leg]
  change leg c d ≫ MonoidalClosed.uncurry' (MonoidalClosed.curry' (F.map (J.obj d).unop x)) = _
  rw [MonoidalClosed.uncurry'_curry']

private theorem family_ext {F G : EnrichedFunctor V D V} {a b : StrictNatTrans F G}
    (h : ∀ d, MonoidalClosed.uncurry' (a.app d) = MonoidalClosed.uncurry' (b.app d)) : a = b :=
  StrictNatTrans.ext (funext (fun d ↦ MonoidalClosed.uncurry'_injective (h d)))

/-- Transport a weighted family by a map of its vertex. -/
def changeVertex {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ}
    {x x' : K} (c : SectionCone W J x)
    (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V x') : SectionCone W J x' :=
  c ≫ (eHomEquiv V).symm (ForgetEnrichment.homTo V f ≫ (sectionsFunctor J).map x x')

/-- Changing the vertex precomposes the comparison with the corresponding map of hom-objects. -/
theorem comparison_changeVertex {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ}
    {x x' : K} (c : SectionCone W J x)
    (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V x') (y : K) :
    comparison (changeVertex c f) y =
      eHomWhiskerRight V f (ForgetEnrichment.of V y) ≫ comparison c y := by
  let S := sectionsFunctor J
  let W' := StrictEnrichedFunctor.of W
  let c' : W' ⟶ S.obj x := c
  let g : S.obj x ⟶ S.obj x' :=
    (eHomEquiv V).symm (ForgetEnrichment.homTo V f ≫ S.map x x')
  change S.map x' y ≫ eHomWhiskerRight V (c' ≫ g) (S.obj y) =
    eHomWhiskerRight V f (ForgetEnrichment.of V y) ≫ S.map x y ≫
      eHomWhiskerRight V c' (S.obj y)
  rw [eHomWhiskerRight_comp, ← Category.assoc (S.map x' y), ← Category.assoc]
  congr 1
  have hg : eHomEquiv V g = ForgetEnrichment.homTo V f ≫ S.map x x' :=
    (eHomEquiv V).apply_symm_apply _
  unfold eHomWhiskerRight
  rw [hg]
  exact (TopicsUA.EnrichedBasicsSpec.map_precomp S (ForgetEnrichment.homTo V f) y).symm

/-- Transport universality along an isomorphism of vertices. -/
theorem isUniversal_changeVertex {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ}
    {x x' : K} (c : SectionCone W J x)
    (f : ForgetEnrichment.of V x ≅ ForgetEnrichment.of V x') (h : IsUniversal c) :
    IsUniversal (changeVertex c f.hom) := by
  apply (isUniversal_iff _).mpr
  intro y
  rw [comparison_changeVertex]
  have := (isUniversal_iff c).mp h y
  have : IsIso (eHomWhiskerRight V f.hom (ForgetEnrichment.of V y)) :=
    ⟨⟨eHomWhiskerRight V f.inv (ForgetEnrichment.of V y),
      by rw [← eHomWhiskerRight_comp, f.inv_hom_id, eHomWhiskerRight_id],
      by rw [← eHomWhiskerRight_comp, f.hom_inv_id, eHomWhiskerRight_id]⟩⟩
  infer_instance

/-- Precompose the cone with a change of weight. -/
def changeWeight {W W' : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ}
    {x : K} (c : SectionCone W J x) (a : StrictNatTrans W' W) : SectionCone W' J x :=
  StrictNatTrans.comp a c

/-- Transport universality along an isomorphism of weights. -/
theorem isUniversal_changeWeight {W W' : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ}
    {x : K} (c : SectionCone W J x)
    (a : StrictEnrichedFunctor.of W' ≅ StrictEnrichedFunctor.of W) (h : IsUniversal c) :
    IsUniversal (changeWeight c a.hom) := by
  apply (isUniversal_iff _).mpr
  intro y
  let S := sectionsFunctor J
  let c' : StrictEnrichedFunctor.of W ⟶ S.obj x := c
  change IsIso (S.map x y ≫ eHomWhiskerRight V (a.hom ≫ c') (S.obj y))
  rw [eHomWhiskerRight_comp, ← Category.assoc]
  change IsIso (comparison c y ≫ eHomWhiskerRight V a.hom (S.obj y))
  have := (isUniversal_iff c).mp h y
  have : IsIso (eHomWhiskerRight V a.hom (S.obj y)) :=
    ⟨⟨eHomWhiskerRight V a.inv (S.obj y),
      by rw [← eHomWhiskerRight_comp, a.inv_hom_id, eHomWhiskerRight_id],
      by rw [← eHomWhiskerRight_comp, a.hom_inv_id, eHomWhiskerRight_id]⟩⟩
  infer_instance


/-- Build a weighted family from legs satisfying the enriched action equation. -/
def ofLegs {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    {a : ∀ d, W.obj d ⟶ (J.obj d).unop ⟶[V] x} (h : IsLegFamily W J x a) :
    SectionCone W J x where
  app d := MonoidalClosed.curry' (a d)
  naturality := (naturality_iff (F := W) (G := sections J x) a).mpr h

@[simp]
theorem ofLegs_leg {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    {a : ∀ d, W.obj d ⟶ (J.obj d).unop ⟶[V] x} (h : IsLegFamily W J x a) (d : D) :
    leg (ofLegs h) d = a d := by
  change MonoidalClosed.uncurry' (MonoidalClosed.curry' (a d)) = a d
  exact MonoidalClosed.uncurry'_curry' _

theorem leg_natural {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W J x) : IsLegFamily W J x (leg c) := by
  apply (naturality_iff (F := W) (G := sections J x) (leg c)).mp
  have h (d : D) : MonoidalClosed.curry' (leg c d) = c.app d :=
    MonoidalClosed.curry'_uncurry' _
  simpa only [h] using c.naturality

theorem coneLegs : ConeLegs := by
  intro V _ _ D _ _ K _ W J x a
  constructor
  · intro h
    exact ⟨ofLegs h, ofLegs_leg h, fun c hc ↦ family_ext
      (fun d ↦ (hc d).trans (ofLegs_leg h d).symm)⟩
  · rintro ⟨c, hc, _⟩
    exact (funext hc) ▸ leg_natural c

theorem changeVertex_leg {W : EnrichedFunctor V D V} {J : EnrichedFunctor V D Kᵒᵖ}
    {x x' : K} (c : SectionCone W J x)
    (f : ForgetEnrichment.of V x ⟶ ForgetEnrichment.of V x') (d : D) :
    leg (changeVertex c f) d =
      leg c d ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (J.obj d).unop) f := by
  let g : StrictEnrichedFunctor.of (sections J x) ⟶ StrictEnrichedFunctor.of (sections J x') :=
    (eHomEquiv V).symm (ForgetEnrichment.homTo V f ≫ (sectionsFunctor J).map x x')
  change MonoidalClosed.uncurry' ((StrictNatTrans.comp c g).app d) = _
  have hg : NaturalHom.strictEquiv _ _ g =
      ForgetEnrichment.homTo V f ≫ (sectionsFunctor J).map x x' := by
    change (eHomEquiv V) g = _
    exact (eHomEquiv V).apply_symm_apply _
  have hgd : g.app d = ForgetEnrichment.homTo V f ≫ (homFrom (J.obj d).unop).map x x' := by
    rw [← NaturalHom.strictEquiv_π g d, hg, Category.assoc, sectionsFunctor_map_π]
  rw [comp_leg, hgd]
  have h (a : 𝟙_ V ⟶ x ⟶[V] x') :
      MonoidalClosed.uncurry' (a ≫ MonoidalClosed.curry (eComp V (J.obj d).unop x x')) =
        (ρ_ ((J.obj d).unop ⟶[V] x)).inv ≫ ((J.obj d).unop ⟶[V] x) ◁ a ≫
          eComp V (J.obj d).unop x x' := by
    simp only [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
  exact congrArg (leg c d ≫ ·) (h (ForgetEnrichment.homTo V f))

theorem vertexTransport : VertexTransport := by
  intro V _ _ D _ _ K _ W J x x' c f h
  exact ⟨changeVertex c f.hom, isUniversal_changeVertex c f h, changeVertex_leg c f.hom⟩

theorem weightTransport : WeightTransport := by
  intro V _ _ D _ _ K _ W W' J x c a h
  exact isUniversal_changeWeight c a h

private def diagramChange {J J' : EnrichedFunctor V D Kᵒᵖ}
    (a : StrictNatTrans J J') (y : K) : StrictNatTrans (sections J y) (sections J' y) :=
  StrictNatTrans.whiskerRight a (homTo y)

private theorem diagramChange_leg {J J' : EnrichedFunctor V D Kᵒᵖ}
    (a : StrictNatTrans J J') (y : K) (d : D) :
    MonoidalClosed.uncurry' ((diagramChange a y).app d) = enrichedPrecomp (X := (J'.obj d).unop) (Y := (J.obj d).unop) (a.app d) y := by
  let f : 𝟙_ V ⟶ (J'.obj d).unop ⟶[V] (J.obj d).unop := a.app d
  change MonoidalClosed.uncurry' (f ≫ MonoidalClosed.curry
      ((β_ ((J.obj d).unop ⟶[V] y) ((J'.obj d).unop ⟶[V] (J.obj d).unop)).hom ≫
        eComp V (J'.obj d).unop (J.obj d).unop y)) =
    (λ_ ((J.obj d).unop ⟶[V] y)).inv ≫ f ▷ _ ≫ eComp V (J'.obj d).unop (J.obj d).unop y
  rw [MonoidalClosed.uncurry', MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, braiding_naturality_right_assoc, braiding_tensorUnit_right,
    Category.assoc, Iso.inv_hom_id_assoc]

/-- Postcomposition with an enriched functor maps strict isomorphisms to strict isomorphisms. -/
private def whiskerIso {C E F : Type*} [EnrichedCategory V C] [EnrichedCategory V E]
    [EnrichedCategory V F] {G H : EnrichedFunctor V C E} (a : StrictNatIso G H)
    (T : EnrichedFunctor V E F) : StrictNatIso (G.comp V T) (H.comp V T) := by
  have inverseIdentity {I J : EnrichedFunctor V C E} (b : StrictNatTrans I J) (c : StrictNatTrans J I)
      (hc : StrictNatTrans.comp b c = StrictNatTrans.id I) :
      StrictNatTrans.comp (StrictNatTrans.whiskerRight b T) (StrictNatTrans.whiskerRight c T) =
        StrictNatTrans.id (I.comp V T) := by
    apply StrictNatTrans.ext
    funext x
    have hh := congrArg (fun k : StrictNatTrans I I ↦ k.app x ≫ T.map (I.obj x) (I.obj x)) hc
    simpa only [StrictNatTrans.comp_app, StrictNatTrans.whiskerRight_app, StrictNatTrans.id_app,
      EnrichedFunctor.comp_obj, Category.assoc, T.map_comp, T.map_id, tensorHom_comp_tensorHom_assoc] using! hh
  exact ⟨StrictNatTrans.whiskerRight a.hom T, StrictNatTrans.whiskerRight a.inv T,
    inverseIdentity a.hom a.inv a.hom_inv_id, inverseIdentity a.inv a.hom a.inv_hom_id⟩

private theorem postcomp_π {W F G : EnrichedFunctor V D V}
    (a : StrictEnrichedFunctor.of F ⟶ StrictEnrichedFunctor.of G) (d : D) :
    eHomWhiskerLeft V (StrictEnrichedFunctor.of W) a ≫ NaturalHom.π W G d =
      NaturalHom.π W F d ≫ (ihom (W.obj d)).map (MonoidalClosed.uncurry' (a.app d)) := by
  change ((ρ_ (NaturalHom.obj W F)).inv ≫ _ ◁ NaturalHom.strictEquiv F G a ≫
    NaturalHom.pointwiseOperations.compose (StrictEnrichedFunctor.of W) (StrictEnrichedFunctor.of F)
      (StrictEnrichedFunctor.of G)) ≫ NaturalHom.π W G d = _
  rw [Category.assoc, Category.assoc]
  rw [NaturalHom.compose_π (StrictEnrichedFunctor.of W) (StrictEnrichedFunctor.of F)
    (StrictEnrichedFunctor.of G)]
  rw [whiskerLeft_comp_tensorHom_assoc, NaturalHom.strictEquiv_π]
  change (ρ_ (NaturalHom.obj W F)).inv ≫ (NaturalHom.π W F d ⊗ₘ a.app d) ≫
      MonoidalClosed.comp (W.obj d) (F.obj d) (G.obj d) = _
  rw [tensorHom_def_assoc, ← rightUnitor_inv_naturality_assoc]
  let b : F.obj d ⟶ G.obj d := MonoidalClosed.uncurry' (a.app d)
  have h : (ρ_ ((ihom (W.obj d)).obj (F.obj d))).inv ≫
        (ihom (W.obj d)).obj (F.obj d) ◁ MonoidalClosed.curry' b ≫
          MonoidalClosed.comp (W.obj d) (F.obj d) (G.obj d) = (ihom (W.obj d)).map b := by
    rw [MonoidalClosed.whiskerLeft_curry'_comp, Iso.inv_hom_id_assoc]
  have q : MonoidalClosed.curry' b = a.app d := MonoidalClosed.curry'_uncurry' _
  exact congrArg (NaturalHom.π W F d ≫ ·) (by simpa only [q] using! h)

/-- Carry a weighted family across a strict natural morphism of its diagram in the common
opposite orientation. -/
def changeDiagram {W : EnrichedFunctor V D V} {J J' : EnrichedFunctor V D Kᵒᵖ}
    {x : K} (c : SectionCone W J x) (a : StrictNatTrans J J') : SectionCone W J' x :=
  StrictNatTrans.comp c (diagramChange a x)

theorem changeDiagram_leg {W : EnrichedFunctor V D V} {J J' : EnrichedFunctor V D Kᵒᵖ}
    {x : K} (c : SectionCone W J x) (a : StrictNatTrans J J') (d : D) :
    leg (changeDiagram c a) d = leg c d ≫ enrichedPrecomp (X := (J'.obj d).unop) (Y := (J.obj d).unop) (a.app d) x := by
  exact (comp_leg c (diagramChange a x) d).trans (congrArg (leg c d ≫ ·) (diagramChange_leg a x d))

theorem comparison_changeDiagram {W : EnrichedFunctor V D V} {J J' : EnrichedFunctor V D Kᵒᵖ}
    {x : K} (c : SectionCone W J x) (a : StrictNatTrans J J') (y : K) :
    comparison (changeDiagram c a) y =
      comparison c y ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of W)
        (show StrictEnrichedFunctor.of (sections J y) ⟶ StrictEnrichedFunctor.of (sections J' y)
          from diagramChange a y) := by
  apply NaturalHom.hom_ext
  intro d
  have h := comparison_spec (changeDiagram c a) y d
  change comparison (changeDiagram c a) y ≫ NaturalHom.π W (sections J' y) d = _ at h
  rw [h, Category.assoc, postcomp_π, ← Category.assoc]
  have h' := comparison_spec c y d
  change comparison c y ≫ NaturalHom.π W (sections J y) d = _ at h'
  rw [h', component, component, changeDiagram_leg, ← MonoidalClosed.curry_natural_right,
    diagramChange_leg, comp_whiskerRight_assoc]
  congr 1
  let f : ForgetEnrichment.of V (J'.obj d).unop ⟶ ForgetEnrichment.of V (J.obj d).unop :=
    ForgetEnrichment.homOf V (a.app d)
  simpa only [Category.assoc] using! congrArg (leg c d ▷ (x ⟶[V] y) ≫ ·)
    (eComp_eHomWhiskerRight V f (ForgetEnrichment.of V x) (ForgetEnrichment.of V y)).symm

theorem isUniversal_changeDiagram {W : EnrichedFunctor V D V}
    {J J' : EnrichedFunctor V D Kᵒᵖ} {x : K} (c : SectionCone W J x)
    (a : StrictNatIso J J') (h : IsUniversal c) : IsUniversal (changeDiagram c a.hom) := by
  apply (isUniversal_iff _).mpr
  intro y
  let e : StrictEnrichedFunctor.of (sections J y) ≅ StrictEnrichedFunctor.of (sections J' y) :=
    (whiskerIso a (homTo y)).toIso
  rw [comparison_changeDiagram]
  change IsIso (comparison c y ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of W) e.hom)
  have := (isUniversal_iff c).mp h y
  have : IsIso (eHomWhiskerLeft V (StrictEnrichedFunctor.of W) e.hom) :=
    ⟨⟨eHomWhiskerLeft V (StrictEnrichedFunctor.of W) e.inv,
      by rw [← eHomWhiskerLeft_comp, e.hom_inv_id, eHomWhiskerLeft_id],
      by rw [← eHomWhiskerLeft_comp, e.inv_hom_id, eHomWhiskerLeft_id]⟩⟩
  infer_instance

theorem diagramTransport : DiagramTransport := by
  intro V _ _ D _ _ K _ W J J' x c a h
  exact ⟨changeDiagram c a.hom, isUniversal_changeDiagram c a h, changeDiagram_leg c a.hom⟩

end Sections

section Weighted

variable {D : Type i} [EnrichedCategory V D] [EnrichedBase.{w, v, i} V]

abbrev WeightedCocone : CoconeType := @Cocone
abbrev WeightedCone : ConeType := @Cone
abbrev IsWeightedColimit : IsColimitType := @IsColimit
abbrev IsWeightedLimit : IsLimitType := @IsLimit
abbrev HasWeightedColimit : HasColimitType := @HasColimit
abbrev HasWeightedLimit : HasLimitType := @HasLimit
abbrev PreservesWeightedColimit : PreservesColimitType := @PreservesColimit
abbrev PreservesWeightedLimit : PreservesLimitType := @PreservesLimit
abbrev HasWeightedColimitsOfWeight : HasColimitsOfWeightType := @HasColimitsOfWeight
abbrev HasWeightedLimitsOfWeight : HasLimitsOfWeightType := @HasLimitsOfWeight
abbrev PreservesWeightedColimitsOfWeight : PreservesColimitsOfWeightType := @PreservesColimitsOfWeight
abbrev PreservesWeightedLimitsOfWeight : PreservesLimitsOfWeightType := @PreservesLimitsOfWeight

/-- The enriched nerve associated to a diagram, sending y to the presheaf of arrows into y. -/
abbrev coconeDiagram (H : EnrichedFunctor V D K) :
    EnrichedFunctor V K (EnrichedFunctorCategory V Dᵒᵖ V) :=
  sectionsFunctor (opposite H)

/-- The diagram of hom-objects out of a varying vertex. -/
abbrev coneDiagram (H : EnrichedFunctor V D K) :
    EnrichedFunctor V Kᵒᵖ (EnrichedFunctorCategory V D V) :=
  sectionsFunctor (doubleOpposite H)

/-- A weighted cocone mapped along an enriched functor. -/
def mapCocone (F : EnrichedFunctor V K L) {W : EnrichedFunctor V Dᵒᵖ V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cocone W H x) :
    Cocone W (H.comp V F) (F.obj x) :=
  mapFamily (J := opposite H) F c

/-- A weighted cone mapped along an enriched functor. -/
def mapCone (F : EnrichedFunctor V K L) {W : EnrichedFunctor V D V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cone W H x) :
    Cone W (H.comp V F) (F.obj x) :=
  mapFamily (J := doubleOpposite H) (opposite F) c

/-- The image cocone has the legs obtained by applying the enriched functor on hom-objects. -/
theorem mapCocone_leg (F : EnrichedFunctor V K L) {W : EnrichedFunctor V Dᵒᵖ V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cocone W H x) (d : Dᵒᵖ) :
    leg (mapCocone F c) d = leg c d ≫ F.map (H.obj d.unop) x :=
  mapFamily_leg F c d

/-- The image cone has the legs obtained by applying the enriched functor on hom-objects. -/
theorem mapCone_leg (F : EnrichedFunctor V K L) {W : EnrichedFunctor V D V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cone W H x) (d : D) :
    leg (mapCone F c) d = leg c d ≫ F.map x (H.obj d) :=
  mapFamily_leg (opposite F) c d

theorem preservesColimit_iff (F : EnrichedFunctor V K L)
    (W : EnrichedFunctor V Dᵒᵖ V) (H : EnrichedFunctor V D K) :
    PreservesColimit F W H ↔ ∀ (x : K) (c : Cocone W H x), IsColimit c → IsColimit (mapCocone F c) := by
  constructor
  · intro h x c hc
    obtain ⟨c', hc', he⟩ := h x c hc
    have h' : c' = mapCocone F c := family_ext (fun d ↦ (he d).trans (mapCocone_leg F c d).symm)
    exact h' ▸ hc'
  · exact fun h x c hc ↦ ⟨mapCocone F c, h x c hc, mapCocone_leg F c⟩

theorem preservesLimit_iff (F : EnrichedFunctor V K L)
    (W : EnrichedFunctor V D V) (H : EnrichedFunctor V D K) :
    PreservesLimit F W H ↔ ∀ (x : K) (c : Cone W H x), IsLimit c → IsLimit (mapCone F c) := by
  constructor
  · intro h x c hc
    obtain ⟨c', hc', he⟩ := h x c hc
    have h' : c' = mapCone F c := family_ext (fun d ↦ (he d).trans (mapCone_leg F c d).symm)
    exact h' ▸ hc'
  · exact fun h x c hc ↦ ⟨mapCone F c, h x c hc, mapCone_leg F c⟩

/-- The limit comparison in its original covariant-weight orientation. -/
abbrev limitComparison {W : EnrichedFunctor V D V} {H : EnrichedFunctor V D K} {x : K}
    (c : Cone W H x) (y : K) :
    (y ⟶[V] x) ⟶ NaturalHom.obj W (sections (doubleOpposite H) (Opposite.op y)) :=
  comparison c (Opposite.op y)

/-- The colimit comparison in its original presheaf orientation. -/
abbrev colimitComparison {W : EnrichedFunctor V Dᵒᵖ V} {H : EnrichedFunctor V D K} {x : K}
    (c : Cocone W H x) (y : K) :
    (x ⟶[V] y) ⟶ NaturalHom.obj W (sections (opposite H) y) :=
  comparison c y

/-- A weighted limit gives the enriched natural isomorphism on hom-objects out of y. -/
abbrev limitIso {W : EnrichedFunctor V D V} {H : EnrichedFunctor V D K} {x : K}
    {c : Cone W H x} (h : IsLimit c) :
    StrictNatIso (homTo x) (representation W (doubleOpposite H)) :=
  comparisonIso h

/-- A weighted colimit gives the enriched natural isomorphism on hom-objects into y. -/
abbrev colimitIso {W : EnrichedFunctor V Dᵒᵖ V} {H : EnrichedFunctor V D K} {x : K}
    {c : Cocone W H x} (h : IsColimit c) :
    StrictNatIso (homFrom x) (representation W (opposite H)) :=
  comparisonIso h

theorem isWeightedColimit_iff {W : EnrichedFunctor V Dᵒᵖ V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cocone W H x) :
    IsWeightedColimit c ↔ ∀ y : K, IsIso (colimitComparison c y) :=
  isUniversal_iff c

theorem isWeightedLimit_iff {W : EnrichedFunctor V D V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cone W H x) :
    IsWeightedLimit c ↔ ∀ y : K, IsIso (limitComparison c y) := by
  exact (isUniversal_iff c).trans ⟨fun h y ↦ h (Opposite.op y), fun h y ↦ h y.unop⟩

theorem colimitComparison_π {W : EnrichedFunctor V Dᵒᵖ V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cocone W H x) (y : K) (d : Dᵒᵖ) :
    colimitComparison c y ≫ NaturalHom.π W (sections (opposite H) y) d =
      MonoidalClosed.curry (leg c d ▷ (x ⟶[V] y) ≫ eComp V (H.obj d.unop) x y) :=
  comparison_spec c y d

theorem limitComparison_π {W : EnrichedFunctor V D V}
    {H : EnrichedFunctor V D K} {x : K} (c : Cone W H x) (y : K) (d : D) :
    limitComparison c y ≫ NaturalHom.π W (sections (doubleOpposite H) (Opposite.op y)) d =
      MonoidalClosed.curry (leg c d ▷ (y ⟶[V] x) ≫ (β_ (x ⟶[V] H.obj d) (y ⟶[V] x)).hom ≫
        eComp V y x (H.obj d)) :=
  comparison_spec c (Opposite.op y) d

theorem imageCocone : ImageCocone := by
  intro V _ _ D _ _ K _ L _ F W H x c
  exact ⟨mapCocone F c, mapCocone_leg F c,
    fun c' h ↦ family_ext (fun d ↦ (h d).trans (mapCocone_leg F c d).symm)⟩

theorem imageCone : ImageCone := by
  intro V _ _ D _ _ K _ L _ F W H x c
  exact ⟨mapCone F c, mapCone_leg F c,
    fun c' h ↦ family_ext (fun d ↦ (h d).trans (mapCone_leg F c d).symm)⟩

end Weighted

end TopicsUA.WeightedLimits
