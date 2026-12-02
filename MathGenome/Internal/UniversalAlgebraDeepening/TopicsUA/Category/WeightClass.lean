import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedYoneda
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightClass
import Batteries.Tactic.OpenPrivate

/-! Saturation and flatness of classes of small enriched weights. -/

noncomputable section

namespace TopicsUA

open CategoryTheory Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open EnrichedNaturalHomSpec WeightedLimitsSpec WeightedLimits
open EnrichedTensorCoend (coend ι)
open MonoidalClosed (curry uncurry)

universe w v i u u'

abbrev WeightClass (V : Type v) [Category.{w} V] [MonoidalCategory V] [MonoidalClosed V] :=
  WeightClassSpec.Class.{w,v,i} V

namespace WeightClass

abbrev saturation := @WeightClassSpec.Saturation.{w,v,i}
abbrev Saturated := @WeightClassSpec.Saturated.{w,v,i}
abbrev LocallySmall := @WeightClassSpec.LocallySmall.{w,v,i}
abbrev Complete := @WeightClassSpec.Complete.{w,v,i,u}
abbrev Cocomplete := @WeightClassSpec.Cocomplete.{w,v,i,u}
abbrev Continuous := @WeightClassSpec.Continuous.{w,v,i,u,u'}
abbrev Cocontinuous := @WeightClassSpec.Cocontinuous.{w,v,i,u,u'}
abbrev PresheafFlat := @WeightClassSpec.PresheafFlat.{w,v,i}
abbrev Flat := @WeightClassSpec.Flat.{w,v,i}
abbrev Accessible := @WeightClassSpec.Accessible.{w,v,i,u,u'}
abbrev Presentable := @WeightClassSpec.Presentable.{w,v,i,u}
abbrev AxiomA := @WeightClassSpec.AxiomA.{w,v,i}
abbrev B1 := @WeightClassSpec.B1.{w,v,i,u}

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
variable {D J : Type i} [EnrichedCategory V D] [EnrichedCategory V J]
variable {K : Type u} [EnrichedCategory V K] {L : Type u'} [EnrichedCategory V L]

open WeightClassSpec (Operations IsWeightedColimitOperation)
open private ops_unique from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

set_option backward.isDefEq.respectTransparency false

/-- Closure in the canonical enrichment of the functor category. -/
theorem mem_saturation_iff (Ψ : WeightClass.{w,v,i} V) (W : EnrichedFunctor V D V) :
    saturation Ψ D W ↔ WeightClassSpec.Closure Ψ D NaturalHom.pointwiseOperations
      (StrictEnrichedFunctor.of W) := by
  constructor
  · rintro ⟨ops, h⟩
    cases ops_unique ops
    exact h
  · exact fun h ↦ ⟨NaturalHom.pointwiseOperations, h⟩

/-- The full subcategory used in the B1 presentation. -/
abbrev continuousFunctors (Φ : WeightClass.{w,v,i} V) (D : Type i) [EnrichedCategory V D] :
    ObjectProperty (EnrichedFunctorCategory V D V) :=
  fun P ↦ Continuous Φ P.toEnrichedFunctor

theorem b1_iff (Φ : WeightClass.{w,v,i} V) :
    B1 Φ K ↔ ∃ (A : Type i) (_ : EnrichedCategory V A), Complete Φ A ∧
      Nonempty (EnrichedEquivalence V K (continuousFunctors Φ A).FullSubcategory) := by
  constructor
  · rintro ⟨A, inst, hA, ops, h⟩
    cases ops_unique ops
    exact ⟨A, inst, hA, h⟩
  · rintro ⟨A, inst, hA, h⟩
    exact ⟨A, inst, hA, NaturalHom.pointwiseOperations, h⟩

theorem Cocomplete.hasColimitsOfWeight (Φ : WeightClass.{w,v,i} V) (hK : Cocomplete Φ K)
    {W : EnrichedFunctor V Dᵒᵖ V} (hW : Φ Dᵒᵖ W) :
    HasColimitsOfWeight K W :=
  fun H ↦ hK W hW (opposite H)

theorem Cocontinuous.preservesColimitsOfWeight {Φ : WeightClass.{w,v,i} V}
    {F : EnrichedFunctor V K L} (hF : Cocontinuous Φ F)
    {W : EnrichedFunctor V Dᵒᵖ V} (hW : Φ Dᵒᵖ W) :
    PreservesColimitsOfWeight F W :=
  fun H ↦ hF W hW (opposite H)

section ColimitOperation

variable (W : EnrichedFunctor V Dᵒᵖ V)

private def colimitAction (P Q : EnrichedFunctorCategory V D V) :
    coend W P.toEnrichedFunctor ⊗ (P ⟶[V] Q) ⟶ coend W Q.toEnrichedFunctor :=
  EnrichedPointwise.coendTensorMap W (NaturalHom.π _ _) (NaturalHom.naturality _ _)

@[reassoc]
private theorem colimitAction_ι (P Q : EnrichedFunctorCategory V D V) (d : D) :
    ι W P.toEnrichedFunctor d ▷ (P ⟶[V] Q) ≫ colimitAction W P Q =
      (α_ _ _ _).hom ≫ W.obj (Opposite.op d) ◁
        uncurry (NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor d) ≫
        ι W Q.toEnrichedFunctor d :=
  EnrichedPointwise.ι_coendTensorMap W _ _ d

private theorem colimitAction_id (P : EnrichedFunctorCategory V D V) :
    coend W P.toEnrichedFunctor ◁ eId V P ≫ colimitAction W P P =
      (ρ_ (coend W P.toEnrichedFunctor)).hom := by
  apply EnrichedTensorCoend.tensor_hom_ext
  intro d
  let A := W.obj (Opposite.op d)
  let X := P.toEnrichedFunctor.obj d
  let q := ι W P.toEnrichedFunctor d
  change q ▷ (𝟙_ V) ≫ coend W P.toEnrichedFunctor ◁ eId V P ≫ _ = q ▷ (𝟙_ V) ≫ _
  rw [← whisker_exchange_assoc]
  change (A ⊗ X) ◁ eId V P ≫ (ι W P.toEnrichedFunctor d ▷ (P ⟶[V] P)) ≫ _ = _
  rw [colimitAction_ι]
  change (A ⊗ X) ◁ eId V P ≫ (α_ A X (P ⟶[V] P)).hom ≫
    A ◁ uncurry (NaturalHom.π P.toEnrichedFunctor P.toEnrichedFunctor d) ≫ q = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  have h : X ◁ eId V P ≫ uncurry (NaturalHom.π P.toEnrichedFunctor P.toEnrichedFunctor d) =
      (ρ_ X).hom := by
    have hh := congrArg uncurry ((NaturalHom.evaluation (C := V) d).map_id P)
    rw [MonoidalClosed.uncurry_natural_left] at hh
    exact hh.trans (MonoidalClosed.uncurry_curry _)
  rw [h, rightUnitor_naturality]
  monoidal

private theorem colimitAction_comp (P Q R : EnrichedFunctorCategory V D V) :
    coend W P.toEnrichedFunctor ◁ eComp V P Q R ≫ colimitAction W P R =
      (α_ _ _ _).inv ≫ colimitAction W P Q ▷ (Q ⟶[V] R) ≫ colimitAction W Q R := by
  apply EnrichedTensorCoend.tensor_hom_ext
  intro d
  let A := P ⟶[V] Q
  let B := Q ⟶[V] R
  let X := P.toEnrichedFunctor.obj d
  let U := W.obj (Opposite.op d)
  let q := ι W P.toEnrichedFunctor d
  change (q ▷ (A ⊗ B)) ≫ _ = (q ▷ (A ⊗ B)) ≫ _
  rw [← whisker_exchange_assoc]
  change (U ⊗ X) ◁ eComp V P Q R ≫ (ι W P.toEnrichedFunctor d ▷ (P ⟶[V] R)) ≫ _ = _
  rw [colimitAction_ι]
  change (U ⊗ X) ◁ eComp V P Q R ≫ (α_ U X (P ⟶[V] R)).hom ≫
    U ◁ uncurry (NaturalHom.π P.toEnrichedFunctor R.toEnrichedFunctor d) ≫
    ι W R.toEnrichedFunctor d = _
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc]
  have h : X ◁ eComp V P Q R ≫ uncurry (NaturalHom.π P.toEnrichedFunctor R.toEnrichedFunctor d) =
      (α_ X A B).inv ≫ uncurry (NaturalHom.π P.toEnrichedFunctor Q.toEnrichedFunctor d) ▷ B ≫
        uncurry (NaturalHom.π Q.toEnrichedFunctor R.toEnrichedFunctor d) := by
    have hh := congrArg uncurry ((NaturalHom.evaluation (C := V) d).map_comp P Q R)
    rw [MonoidalClosed.uncurry_natural_left] at hh
    exact hh.trans (uncurry_enriched_comp _ _)
  rw [h, associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc]
  change _ = (α_ (U ⊗ X) A B).inv ≫
    (ι W P.toEnrichedFunctor d ▷ A ≫ colimitAction W P Q) ▷ B ≫ colimitAction W Q R
  rw [colimitAction_ι, comp_whiskerRight_assoc, comp_whiskerRight_assoc, colimitAction_ι]
  monoidal

/-- The enriched functor sending a diagram to its tensor coend with the weight. -/
def colimitOperation : EnrichedFunctor V (EnrichedFunctorCategory V D V) V where
  obj P := coend W P.toEnrichedFunctor
  map P Q := curry (colimitAction W P Q)
  map_id P := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    exact (colimitAction_id W P).trans (MonoidalClosed.uncurry_curry _).symm
  map_comp P Q R := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, uncurry_enriched_comp,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    exact colimitAction_comp W P Q R

theorem isWeightedColimitOperation :
    IsWeightedColimitOperation NaturalHom.pointwiseOperations W (colimitOperation W) := by
  refine ⟨fun _ ↦ rfl, fun P Q d ↦ ?_⟩
  simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id, colimitOperation,
    MonoidalClosed.uncurry_curry]
  exact colimitAction_ι W P Q d

private theorem functor_eq_of_uncurry {C : Type*} [EnrichedCategory V C]
    {F G : EnrichedFunctor V C V} (h : ∀ P, F.obj P = G.obj P)
    (hm : ∀ P Q, eqToHom (h P).symm ▷ (P ⟶[V] Q) ≫
      uncurry (F.map P Q) ≫ eqToHom (h Q) = uncurry (G.map P Q)) :
    F = G := by
  cases F with
  | mk objF mapF idF compF =>
    cases G with
    | mk objG mapG idG compG =>
      change ∀ P, objF P = objG P at h
      have ho := funext h
      subst objG
      simp only [eqToHom_refl, id_whiskerRight, Category.id_comp, Category.comp_id] at hm
      have he : mapF = mapG := funext fun P ↦ funext fun Q ↦
        MonoidalClosed.uncurry_injective (hm P Q)
      subst mapG
      rfl

private theorem colimitOperation_eq
    (F : EnrichedFunctor V (EnrichedFunctorCategory V D V) V)
    (hF : IsWeightedColimitOperation NaturalHom.pointwiseOperations W F) :
    F = colimitOperation W := by
  obtain ⟨h, hm⟩ := hF
  apply functor_eq_of_uncurry h
  intro P Q
  apply EnrichedTensorCoend.tensor_hom_ext
  intro d
  change (_ ≫ _ ≫ uncurry (F.map P Q) ≫ _) =
    ι W P.toEnrichedFunctor d ▷ (P ⟶[V] Q) ≫ uncurry (curry (colimitAction W P Q))
  rw [MonoidalClosed.uncurry_curry, colimitAction_ι]
  exact hm P Q d

theorem presheafFlat_iff (Φ : WeightClass.{w,v,i} V) :
    WeightClassSpec.PresheafFlat Φ W ↔ WeightClassSpec.Continuous Φ (colimitOperation W) := by
  constructor
  · intro h
    exact h NaturalHom.pointwiseOperations (colimitOperation W) (isWeightedColimitOperation W)
  · intro h ops F hF
    cases ops_unique ops
    rw [colimitOperation_eq W F hF]
    exact h

end ColimitOperation

theorem flatRealization : WeightClassSpec.FlatRealization.{w,v,i} := by
  intro V _ _ _ D _ Φ W ops
  cases ops_unique ops
  exact ⟨colimitOperation W, isWeightedColimitOperation W, presheafFlat_iff W Φ⟩

open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

/-- Preservation of the pointwise limit is exactly invertibility of the
comparison to the limit of the coended diagram. -/
theorem flatInterchange : WeightClassSpec.FlatInterchange.{w,v,i} := by
  intro V _ _ _ D _ Φ W ops
  cases ops_unique ops
  intro F hF
  rw [colimitOperation_eq W F hF]
  change WeightClassSpec.PresheafFlat Φ W ↔ _
  rw [presheafFlat_iff W Φ]
  constructor
  · intro hp J _ U hU H x c hc
    have h := (EnrichedPointwise.limitIffPointwise NaturalHom.pointwiseOperations c).2 hc
    have hm := (preservesLimit_iff _ U H).1 (hp U hU H) x c h
    let G := H.comp V (colimitOperation W)
    let q := EnrichedTensorCoend.cone U G
    obtain ⟨e, he⟩ := EnrichedPointwise.universalVertexIso q (EnrichedTensorCoend.isLimit_cone U G)
      (mapCone (colimitOperation W) c) hm
    refine ⟨e.hom, inferInstance, fun j ↦ ?_⟩
    rw [← mapCone_leg, ← he, changeVertex_leg, EnrichedTensorCoend.cone_leg]
    rfl
  · intro hi J _ U hU H
    apply (preservesLimit_iff _ U H).2
    intro x c hc
    obtain ⟨f, hf, he⟩ := hi U hU H x c
      ((EnrichedPointwise.limitIffPointwise NaturalHom.pointwiseOperations c).1 hc)
    let G := H.comp V (colimitOperation W)
    let q := EnrichedTensorCoend.cone U G
    let e := asIso f
    have hu := isUniversal_changeVertex q e (EnrichedTensorCoend.isLimit_cone U G)
    have heq : changeVertex q f = mapCone (colimitOperation W) c := by
      apply family_ext
      intro j
      change leg (changeVertex q f) j = leg (mapCone (colimitOperation W) c) j
      rw [changeVertex_leg, EnrichedTensorCoend.cone_leg, mapCone_leg]
      exact (he j).symm
    exact heq ▸ hu

section Representables

open private extension_natural family_eval unitInput unitInput_action from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedYoneda

private abbrev evalAt (a : D) (P : EnrichedFunctor V D V) :
    NaturalHom.obj (homFrom a) P ⟶ P.obj a :=
  unitInput (eId V a) ≫ uncurry (NaturalHom.π (homFrom a) P a)

private def covariantYoneda (a : D) (P : EnrichedFunctor V D V) :
    NaturalHom.obj (homFrom a) P ≅ P.obj a where
  hom := evalAt a P
  inv := NaturalHom.lift _ (extension_natural P a)
  hom_inv_id := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc, NaturalHom.lift_π, Category.id_comp]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, ← whiskerLeft_comp_assoc,
      braiding_naturality_right_assoc]
    exact (family_eval P a d (NaturalHom.π (homFrom a) P) (NaturalHom.naturality _ _)).symm
  inv_hom_id := by
    change NaturalHom.lift _ (extension_natural P a) ≫ unitInput (eId V a) ≫
      uncurry (NaturalHom.π (homFrom a) P a) = 𝟙 _
    rw [unitInput, ← Category.assoc (NaturalHom.lift _ _), leftUnitor_inv_naturality_assoc,
      Category.assoc, Category.assoc, whisker_exchange_assoc,
      ← MonoidalClosed.uncurry_natural_left, NaturalHom.lift_π, MonoidalClosed.uncurry_curry]
    simpa only [unitInput, Category.assoc] using unitInput_action P a

/-- A representable weight evaluates the diagram at its representing object. -/
def representableFamily (H : EnrichedFunctor V D Kᵒᵖ) (a : D) :
    SectionCone (homFrom a) H (H.obj a).unop :=
  ofLegs (a := fun d ↦ H.map a d) (by
    intro d e
    change uncurry (curry (eComp V a d e)) ≫ H.map a e =
      H.map a d ▷ (d ⟶[V] e) ≫ uncurry (H.map d e ≫
        curry (eComp V (H.obj a) (H.obj d) (H.obj e)))
    rw [MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, H.map_comp, tensorHom_def'_assoc,
      whisker_exchange_assoc])

@[simp]
theorem representableFamily_leg (H : EnrichedFunctor V D Kᵒᵖ) (a d : D) :
    leg (representableFamily H a) d = H.map a d :=
  ofLegs_leg _ d

theorem isUniversal_representableFamily (H : EnrichedFunctor V D Kᵒᵖ) (a : D) :
    IsUniversal (representableFamily H a) := by
  apply (isUniversal_iff _).2
  intro y
  let k := comparison (representableFamily H a) y
  let p := covariantYoneda a (sections H y)
  have h : k ≫ p.hom = 𝟙 _ := by
    change k ≫ (unitInput (eId V a) ≫
      uncurry (NaturalHom.π (homFrom a) (sections H y) a)) = 𝟙 _
    simp only [unitInput, Category.assoc]
    dsimp only [k]
    have hs : comparison (representableFamily H a) y ≫
        NaturalHom.π (homFrom a) (sections H y) a = component (representableFamily H a) y a :=
      comparison_spec _ _ _
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
      ← MonoidalClosed.uncurry_natural_left, hs,
      component, MonoidalClosed.uncurry_curry, representableFamily_leg,
      ← comp_whiskerRight_assoc, H.map_id]
    exact e_id_comp V (H.obj a).unop y
  have he : k = p.inv := by
    apply (cancel_mono p.hom).1
    rw [h, p.inv_hom_id]
  change IsIso k
  rw [he]
  infer_instance

end Representables

section Opposite

private def unDoubleTarget (H : EnrichedFunctor V D Kᵒᵖᵒᵖ) : EnrichedFunctor V D K where
  obj d := (H.obj d).unop.unop
  map := H.map
  map_id := H.map_id
  map_comp a b c := by
    have h := H.map_comp a b c
    simp only [eComp_op_eq] at h
    change _ = _ ≫
      (β_ ((H.obj a).unop.unop ⟶[V] (H.obj b).unop.unop)
        ((H.obj b).unop.unop ⟶[V] (H.obj c).unop.unop)).hom ≫
      (β_ ((H.obj b).unop.unop ⟶[V] (H.obj c).unop.unop)
        ((H.obj a).unop.unop ⟶[V] (H.obj b).unop.unop)).hom ≫ _ at h
    rw [SymmetricCategory.symmetry_assoc] at h
    exact h

private theorem double_unDoubleTarget (H : EnrichedFunctor V D Kᵒᵖᵒᵖ) :
    doubleOpposite (unDoubleTarget H) = H := by
  apply EnrichedFunctor.ext V (fun _ ↦ rfl)
  intro a b
  simp only [eqToHom_refl, Category.comp_id]

/-- Weighted completeness is weighted cocompleteness of the enriched opposite. -/
theorem complete_iff_op_cocomplete (Φ : WeightClass.{w,v,i} V) :
    WeightClassSpec.Complete Φ K ↔ WeightClassSpec.Cocomplete Φ Kᵒᵖ := by
  constructor
  · intro h A _ W hW H
    rw [← double_unDoubleTarget H]
    obtain ⟨x, c, hc⟩ := h W hW (unDoubleTarget H)
    exact ⟨Opposite.op x, c, hc⟩
  · intro h A _ W hW H
    obtain ⟨x, c, hc⟩ := h W hW (doubleOpposite H)
    exact ⟨x.unop, c, hc⟩

/-- Preservation needs no completeness hypothesis when changing orientation. -/
theorem continuous_iff_op_cocontinuous (Φ : WeightClass.{w,v,i} V) (F : EnrichedFunctor V K L) :
    WeightClassSpec.Continuous Φ F ↔ WeightClassSpec.Cocontinuous Φ (opposite F) := by
  constructor
  · intro h A _ W hW H
    rw [← double_unDoubleTarget H]
    intro x c hc
    exact h W hW (unDoubleTarget H) x.unop c hc
  · intro h A _ W hW H x c hc
    exact h W hW (doubleOpposite H) (Opposite.op x) c hc

end Opposite

section Density

private abbrev opop (d : D) : Dᵒᵖᵒᵖ := Opposite.op (Opposite.op d)

private def contractIndex {C : Type*} [EnrichedCategory V C]
    (P : EnrichedFunctor V Dᵒᵖᵒᵖ C) : EnrichedFunctor V D C where
  obj d := P.obj (opop d)
  map d e := P.map (opop d) (opop e)
  map_id d := P.map_id (opop d)
  map_comp d e f := by
    have h := P.map_comp (opop d) (opop e) (opop f)
    have he : eComp V (opop d) (opop e) (opop f) = eComp V d e f := by
      simp only [eComp_op_eq]
      change (β_ (d ⟶[V] e) (e ⟶[V] f)).hom ≫
        (β_ (e ⟶[V] f) (d ⟶[V] e)).hom ≫ _ = _
      rw [SymmetricCategory.symmetry_assoc]
    rw [he] at h
    exact h

private def contractHom (P Q : EnrichedFunctor V Dᵒᵖᵒᵖ V) :
    NaturalHom.obj P Q ≅ NaturalHom.obj (contractIndex P) (contractIndex Q) where
  hom := NaturalHom.lift (fun d ↦ NaturalHom.π P Q (opop d))
    (fun d e ↦ NaturalHom.naturality P Q (opop d) (opop e))
  inv := NaturalHom.lift
    (fun d ↦ NaturalHom.π (contractIndex P) (contractIndex Q) d.unop.unop)
    (fun d e ↦ NaturalHom.naturality (contractIndex P) (contractIndex Q) d.unop.unop e.unop.unop)
  hom_inv_id := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc, NaturalHom.lift_π, Category.id_comp]
  inv_hom_id := by
    apply NaturalHom.hom_ext
    intro d
    simp only [Category.assoc, NaturalHom.lift_π, Category.id_comp]

private def contractFamily {W : EnrichedFunctor V Dᵒᵖᵒᵖ V}
    {H : EnrichedFunctor V Dᵒᵖᵒᵖ Kᵒᵖ} {x : K} (c : SectionCone W H x) :
    SectionCone (contractIndex W) (contractIndex H) x :=
  ofLegs (a := fun d ↦ leg c (opop d)) fun d e ↦ leg_natural c (opop d) (opop e)

private theorem contractFamily_universal {W : EnrichedFunctor V Dᵒᵖᵒᵖ V}
    {H : EnrichedFunctor V Dᵒᵖᵒᵖ Kᵒᵖ} {x : K} (c : SectionCone W H x)
    (hc : IsUniversal c) : IsUniversal (contractFamily c) := by
  apply (isUniversal_iff _).2
  intro y
  have h : comparison (contractFamily c) y = comparison c y ≫ (contractHom W (sections H y)).hom := by
    apply NaturalHom.hom_ext
    intro d
    rw [Category.assoc]
    change comparison (contractFamily c) y ≫ NaturalHom.π _ _ d =
      comparison c y ≫ (contractHom W (sections H y)).hom ≫ NaturalHom.π _ _ d
    rw [contractHom, NaturalHom.lift_π]
    have hl : comparison (contractFamily c) y ≫ NaturalHom.π _ _ d =
        component (contractFamily c) y d := comparison_spec _ _ _
    have hr : comparison c y ≫ NaturalHom.π _ _ (opop d) =
        component c y (opop d) := comparison_spec _ _ _
    rw [hl, hr]
    unfold component contractFamily
    rw [ofLegs_leg]
    rfl
  rw [h]
  letI := (isUniversal_iff c).1 hc y
  infer_instance

set_option maxHeartbeats 600000 in
/-- Every generating weight is the colimit of the representables with that weight. -/
theorem generatorInSaturation : WeightClassSpec.GeneratorInSaturation.{w,v,i} := by
  intro V _ _ _ Ψ A _ W hW
  let S : EnrichedFunctor V A Aᵒᵖᵒᵖ :=
    doubleOpposite (EnrichedFunctor.id V A)
  let R := EnrichedPointwise.restriction (K := V) S
  let Y := EnrichedYoneda.embedding (V := V) (A := Aᵒᵖ)
  let U := WeightClassSpec.liftWeight W
  let P := StrictEnrichedFunctor.of U
  let c := EnrichedYoneda.densityCocone P
  have hc := EnrichedYoneda.isColimit_densityCocone P
  obtain ⟨q, hq, _⟩ := EnrichedPointwise.restriction_preservesColimit S Y U P c hc
  let T := contractIndex (opposite (Y.comp V R))
  have hr := contractFamily_universal q hq
  have hP : (R.obj P).toEnrichedFunctor = W := by
    refine EnrichedFunctor.ext V (F := (R.obj P).toEnrichedFunctor) (G := W) (fun _ ↦ rfl) ?_
    intro a b
    change ((𝟙 _ ≫ W.map a b) ≫ eqToHom _) = W.map a b
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  have hY (a : A) : (T.obj a).unop.toEnrichedFunctor = homFrom a := by
    refine EnrichedFunctor.ext V (F := (T.obj a).unop.toEnrichedFunctor)
      (G := homFrom a) (fun _ ↦ rfl) ?_
    intro b d
    change ((𝟙 _ ≫ _) ≫ eqToHom _) = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    change curry ((β_ (a ⟶[V] b) (b ⟶[V] d)).hom ≫
      (β_ (b ⟶[V] d) (a ⟶[V] b)).hom ≫ eComp V a b d) = _
    rw [SymmetricCategory.symmetry_assoc]
  refine ⟨NaturalHom.pointwiseOperations, ?_⟩
  have hcl : WeightClassSpec.Closure Ψ A NaturalHom.pointwiseOperations (R.obj P) :=
    .colimit W hW T (fun a ↦ by
      change WeightClassSpec.Closure Ψ A NaturalHom.pointwiseOperations
        (StrictEnrichedFunctor.of (T.obj a).unop.toEnrichedFunctor)
      rw [hY]
      exact .representable a) (contractFamily q) hr
  change WeightClassSpec.Closure Ψ A NaturalHom.pointwiseOperations
    (StrictEnrichedFunctor.of (R.obj P).toEnrichedFunctor) at hcl
  rwa [hP] at hcl

end Density

section Substitution

private theorem eComp_middle {C : Type*} [EnrichedCategory V C] {a b c : C}
    (f : 𝟙_ V ⟶ b ⟶[V] c) (d : C) :
    enrichedPostcomp a f ▷ (c ⟶[V] d) ≫ eComp V a c d =
      (a ⟶[V] b) ◁ enrichedPrecomp f d ≫ eComp V a b d := by
  change ((ρ_ (a ⟶[V] b)).inv ≫ (a ⟶[V] b) ◁ f ≫ eComp V a b c) ▷ (c ⟶[V] d) ≫
    eComp V a c d = (a ⟶[V] b) ◁ ((λ_ (c ⟶[V] d)).inv ≫ f ▷ (c ⟶[V] d) ≫
      eComp V b c d) ≫ eComp V a b d
  rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, ← e_assoc',
    associator_naturality_middle_assoc]
  have he : (ρ_ (a ⟶[V] b)).inv ▷ (c ⟶[V] d) ≫
      (α_ (a ⟶[V] b) (𝟙_ V) (c ⟶[V] d)).hom =
    (a ⟶[V] b) ◁ (λ_ (c ⟶[V] d)).inv := by monoidal
  simp only [reassoc_of% he, whiskerLeft_comp, Category.assoc]

private theorem eComp_precomp {C : Type*} [EnrichedCategory V C] {a b : C}
    (f : 𝟙_ V ⟶ a ⟶[V] b) (c d : C) :
    eComp V b c d ≫ enrichedPrecomp f d =
      enrichedPrecomp f c ▷ (c ⟶[V] d) ≫ eComp V a c d :=
  eComp_eHomWhiskerRight V (ForgetEnrichment.homOf V f)
    (ForgetEnrichment.of V c) (ForgetEnrichment.of V d)

private theorem eComp_postcomp {C : Type*} [EnrichedCategory V C] {c d : C}
    (a b : C) (f : 𝟙_ V ⟶ c ⟶[V] d) :
    eComp V a b c ≫ enrichedPostcomp a f =
      (a ⟶[V] b) ◁ enrichedPostcomp b f ≫ eComp V a b d :=
  eComp_eHomWhiskerLeft V (ForgetEnrichment.of V a) (ForgetEnrichment.of V b)
    (ForgetEnrichment.homOf V f)

private theorem eId_precomp {C : Type*} [EnrichedCategory V C] {a b : C}
    (f : 𝟙_ V ⟶ a ⟶[V] b) :
    eId V b ≫ enrichedPrecomp f b = f := by
  change eId V b ≫ (λ_ _).inv ≫ f ▷ _ ≫ eComp V a b b = f
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  have he : (λ_ (𝟙_ V)).inv = (ρ_ (𝟙_ V)).inv := by monoidal
  rw [he, ← rightUnitor_inv_naturality_assoc, e_comp_id, Category.comp_id]

private theorem eId_postcomp {C : Type*} [EnrichedCategory V C] {a b : C}
    (f : 𝟙_ V ⟶ a ⟶[V] b) :
    eId V a ≫ enrichedPostcomp a f = f := by
  change eId V a ≫ (ρ_ _).inv ≫ _ ◁ f ≫ eComp V a a b = f
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  have he : (ρ_ (𝟙_ V)).inv = (λ_ (𝟙_ V)).inv := by monoidal
  rw [he, ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]

variable (T : EnrichedFunctor V J (EnrichedFunctorCategory V D V)ᵒᵖ)
variable (H : EnrichedFunctor V D Kᵒᵖ) (x : J → K)
variable (c : ∀ j, SectionCone (T.obj j).unop.toEnrichedFunctor H (x j))
variable (hc : ∀ j, IsUniversal (c j))

private abbrev innerWeight (j : J) := (T.obj j).unop

private abbrev intoSection (j : J) :=
  NaturalHom.strictEquiv (innerWeight T j).toEnrichedFunctor (sections H (x j)) (c j)

private def liftedMap (j k : J) : (j ⟶[V] k) ⟶ (x k ⟶[V] x j) :=
  letI := (isUniversal_iff (c k)).1 (hc k) (x j)
  T.map j k ≫ enrichedPostcomp (innerWeight T k) (intoSection T H x c j) ≫
    inv (comparison (c k) (x j))

@[reassoc]
private theorem liftedMap_comparison (j k : J) :
    liftedMap T H x c hc j k ≫ comparison (c k) (x j) =
      T.map j k ≫ enrichedPostcomp (innerWeight T k) (intoSection T H x c j) := by
  letI := (isUniversal_iff (c k)).1 (hc k) (x j)
  simp only [liftedMap, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

private theorem liftedMap_id (j : J) :
    eId V j ≫ liftedMap T H x c hc j j = eId V (x j) := by
  letI := (isUniversal_iff (c j)).1 (hc j) (x j)
  apply (cancel_mono (comparison (c j) (x j))).1
  rw [Category.assoc, liftedMap_comparison, EnrichedFunctor.map_id_assoc]
  change eId V (innerWeight T j) ≫ enrichedPostcomp (innerWeight T j) (intoSection T H x c j) =
    eId V (x j) ≫ (sectionsFunctor H).map (x j) (x j) ≫
      enrichedPrecomp (intoSection T H x c j) ((sectionsFunctor H).obj (x j))
  rw [EnrichedFunctor.map_id_assoc, eId_postcomp, eId_precomp]

private theorem liftedMap_comp (a b d : J) :
    eComp V a b d ≫ liftedMap T H x c hc a d =
      (liftedMap T H x c hc a b ⊗ₘ liftedMap T H x c hc b d) ≫
        ((β_ _ _).hom ≫ eComp V (x d) (x b) (x a)) := by
  letI := (isUniversal_iff (c d)).1 (hc d) (x a)
  let S := sectionsFunctor H
  let B := innerWeight T b
  let C := innerWeight T d
  let A := innerWeight T a
  let f : 𝟙_ V ⟶ A ⟶[V] S.obj (x a) := intoSection T H x c a
  let g : 𝟙_ V ⟶ B ⟶[V] S.obj (x b) := intoSection T H x c b
  let h : 𝟙_ V ⟶ C ⟶[V] S.obj (x d) := intoSection T H x c d
  let l := liftedMap T H x c hc a b
  let m := liftedMap T H x c hc b d
  have hl : l ≫ S.map (x b) (x a) ≫ enrichedPrecomp g (S.obj (x a)) =
      T.map a b ≫ enrichedPostcomp B f := liftedMap_comparison T H x c hc a b
  have hm : m ≫ S.map (x d) (x b) ≫ enrichedPrecomp h (S.obj (x b)) =
      T.map b d ≫ enrichedPostcomp C g := liftedMap_comparison T H x c hc b d
  apply (cancel_mono (comparison (c d) (x a))).1
  rw [Category.assoc, liftedMap_comparison, EnrichedFunctor.map_comp_assoc]
  simp only [eComp_op_eq, Category.assoc]
  change (T.map a b ⊗ₘ T.map b d) ≫ (β_ (B ⟶[V] A) (C ⟶[V] B)).hom ≫ eComp V C B A ≫
      enrichedPostcomp C f =
    (l ⊗ₘ m) ≫ (β_ (x b ⟶[V] x a) (x d ⟶[V] x b)).hom ≫ eComp V (x d) (x b) (x a) ≫
      S.map (x d) (x a) ≫ enrichedPrecomp h (S.obj (x a))
  have hb : (T.map a b ⊗ₘ T.map b d) ≫ (β_ (B ⟶[V] A) (C ⟶[V] B)).hom =
      (β_ (a ⟶[V] b) (b ⟶[V] d)).hom ≫ (T.map b d ⊗ₘ T.map a b) :=
    braiding_naturality (T.map a b) (T.map b d)
  rw [reassoc_of% hb, braiding_naturality_assoc, EnrichedFunctor.map_comp_assoc]
  simp only [tensorHom_comp_tensorHom_assoc]
  apply congrArg ((β_ (a ⟶[V] b) (b ⟶[V] d)).hom ≫ ·)
  calc
    _ = (T.map b d ⊗ₘ (T.map a b ≫ enrichedPostcomp B f)) ≫
        eComp V C B (S.obj (x a)) := by
      rw [eComp_postcomp C B f]
      erw [tensorHom_comp_whiskerLeft_assoc]
    _ = (T.map b d ⊗ₘ (l ≫ S.map (x b) (x a))) ≫
        (C ⟶[V] B) ◁ enrichedPrecomp g (S.obj (x a)) ≫ eComp V C B (S.obj (x a)) := by
      rw [← hl]
      erw [tensorHom_comp_whiskerLeft_assoc]
      simp only [Category.assoc]
    _ = ((T.map b d ≫ enrichedPostcomp C g) ⊗ₘ (l ≫ S.map (x b) (x a))) ≫
        eComp V C (S.obj (x b)) (S.obj (x a)) := by
      rw [← eComp_middle]
      erw [tensorHom_comp_whiskerRight_assoc]
    _ = _ := by
      rw [← hm, eComp_precomp h]
      erw [tensorHom_comp_whiskerRight_assoc]
      simp only [Category.assoc]

/-- The universal families for the individual weights give an enriched
diagram of their vertices, with the reversed diagram orientation. -/
def substitutionDiagram : EnrichedFunctor V J Kᵒᵖ where
  obj j := Opposite.op (x j)
  map := liftedMap T H x c hc
  map_id := liftedMap_id T H x c hc
  map_comp := liftedMap_comp T H x c hc

end Substitution

section ComposeFamilies

open private naturality_iff isoOfComponents postcomp_π mapSections comp_leg from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private changeVertex_bijective from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

variable (T : EnrichedFunctor V J (EnrichedFunctorCategory V D V)ᵒᵖ)
variable (H : EnrichedFunctor V D Kᵒᵖ) (G : EnrichedFunctor V J Kᵒᵖ)
variable (c : ∀ j, SectionCone (T.obj j).unop.toEnrichedFunctor H (G.obj j).unop)

private abbrev Compatible : Prop :=
  ∀ a b, G.map a b ≫ comparison (c b) (G.obj a).unop =
    T.map a b ≫ enrichedPostcomp (T.obj b).unop (intoSection T H (fun j ↦ (G.obj j).unop) c a)

private theorem comparison_components_natural (hG : Compatible T H G c) (y : K) :
    StrictNaturality (sections G y) (sections T ((sectionsFunctor H).obj y))
      (fun j ↦ MonoidalClosed.curry' (comparison (c j) y)) := by
  apply (naturality_iff _).2
  intro a b
  let A := (G.obj a).unop
  let B := (G.obj b).unop
  let P := (T.obj a).unop
  let Q := (T.obj b).unop
  let S := sectionsFunctor H
  let f : 𝟙_ V ⟶ P ⟶[V] S.obj A := intoSection T H (fun j ↦ (G.obj j).unop) c a
  let g : 𝟙_ V ⟶ Q ⟶[V] S.obj B := intoSection T H (fun j ↦ (G.obj j).unop) c b
  change uncurry (G.map a b ≫ curry (eComp V (Opposite.op y) (G.obj a) (G.obj b))) ≫
      comparison (c b) y =
    comparison (c a) y ▷ (a ⟶[V] b) ≫
      uncurry (T.map a b ≫ curry (eComp V (Opposite.op (S.obj y)) (T.obj a) (T.obj b)))
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    eComp_op_eq, Category.assoc]
  change (A ⟶[V] y) ◁ G.map a b ≫ (β_ (A ⟶[V] y) (B ⟶[V] A)).hom ≫
      eComp V B A y ≫ S.map B y ≫ enrichedPrecomp g (S.obj y) =
    comparison (c a) y ▷ (a ⟶[V] b) ≫ (P ⟶[V] S.obj y) ◁ T.map a b ≫
      (β_ (P ⟶[V] S.obj y) (Q ⟶[V] P)).hom ≫ eComp V Q P (S.obj y)
  have hb : comparison (c a) y ▷ (a ⟶[V] b) ≫ (P ⟶[V] S.obj y) ◁ T.map a b ≫
      (β_ (P ⟶[V] S.obj y) (Q ⟶[V] P)).hom =
    (β_ (A ⟶[V] y) (a ⟶[V] b)).hom ≫ (T.map a b ⊗ₘ comparison (c a) y) := by
    erw [← tensorHom_def_assoc, braiding_naturality]
  rw [reassoc_of% hb]
  erw [braiding_naturality_right_assoc, EnrichedFunctor.map_comp_assoc]
  apply congrArg ((β_ (A ⟶[V] y) (a ⟶[V] b)).hom ≫ ·)
  have h : G.map a b ≫ S.map B A ≫ enrichedPrecomp g (S.obj A) =
      T.map a b ≫ enrichedPostcomp Q f := hG a b
  calc
    _ = ((G.map a b ≫ S.map B A ≫ enrichedPrecomp g (S.obj A)) ⊗ₘ S.map A y) ≫
        eComp V Q (S.obj A) (S.obj y) := by
      erw [eComp_precomp g, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_whiskerRight_assoc, Category.id_comp]
      simp only [Category.assoc]
    _ = _ := by
      erw [h, ← tensorHom_comp_whiskerRight_assoc, eComp_middle, tensorHom_comp_whiskerLeft_assoc]
      rfl

private def comparisonFamilyIso (hG : Compatible T H G c)
    (hc : ∀ j, IsUniversal (c j)) (y : K) :
    StrictNatIso (sections G y) (sections T ((sectionsFunctor H).obj y)) :=
  isoOfComponents (fun j ↦ comparison (c j) y)
    (comparison_components_natural T H G c hG y)
    (fun j ↦ (isUniversal_iff (c j)).1 (hc j) y)

variable {U : EnrichedFunctor V J V}
variable {Q : EnrichedFunctorCategory V D V} (q : SectionCone U T Q)
variable {y : K} (p : SectionCone U G y)

/-- The equation characterizing substitution at the composite vertex. -/
private def Substitutes (r : SectionCone Q.toEnrichedFunctor H y) : Prop :=
  ∀ j, leg q j ≫ enrichedPostcomp (T.obj j).unop
      (NaturalHom.strictEquiv _ _ r) =
    leg p j ≫ comparison (c j) y

private theorem exists_substitutes (hq : IsUniversal q)
    (hG : Compatible T H G c) (hc : ∀ j, IsUniversal (c j)) :
    ∃ r : SectionCone Q.toEnrichedFunctor H y, Substitutes T H G c q p r := by
  let S := sectionsFunctor H
  let I := comparisonFamilyIso T H G c hG hc y
  let a : SectionCone U T (S.obj y) := StrictNatTrans.comp p I.hom
  obtain ⟨f, hf⟩ := (changeVertex_bijective q hq (S.obj y)).2 a
  let r : SectionCone Q.toEnrichedFunctor H y :=
    (NaturalHom.strictEquiv Q.toEnrichedFunctor (sections H y)).symm (ForgetEnrichment.homTo V f)
  have hr : NaturalHom.strictEquiv Q.toEnrichedFunctor (sections H y) r =
      ForgetEnrichment.homTo V f := Equiv.apply_symm_apply _ _
  refine ⟨r, fun j ↦ ?_⟩
  rw [hr]
  change leg q j ≫ eHomWhiskerLeft V (ForgetEnrichment.of V (T.obj j).unop) f = _
  change changeVertex q f = a at hf
  rw [← changeVertex_leg, hf]
  change MonoidalClosed.uncurry' ((StrictNatTrans.comp p I.hom).app j) = _
  rw [comp_leg]
  change leg p j ≫ MonoidalClosed.uncurry' (MonoidalClosed.curry' (comparison (c j) y)) = _
  rw [MonoidalClosed.uncurry'_curry']

private theorem isUniversal_of_substitutes
    (hq : IsUniversal q) (hp : IsUniversal p)
    (hG : Compatible T H G c) (hc : ∀ j, IsUniversal (c j))
    (r : SectionCone Q.toEnrichedFunctor H y) (hr : Substitutes T H G c q p r) :
    IsUniversal r := by
  apply (isUniversal_iff r).2
  intro z
  let S := sectionsFunctor H
  let I := (comparisonFamilyIso T H G c hG hc z).toIso
  let k := eHomWhiskerLeft V (StrictEnrichedFunctor.of U) I.hom
  have he : comparison r z ≫ comparison q (S.obj z) = comparison p z ≫ k := by
    apply NaturalHom.hom_ext
    intro j
    simp only [Category.assoc]
    change comparison r z ≫ comparison q (S.obj z) ≫ NaturalHom.π _ _ j =
      comparison p z ≫ k ≫ NaturalHom.π _ _ j
    have hqj : comparison q (S.obj z) ≫ NaturalHom.π _ _ j =
        component q (S.obj z) j := comparison_spec _ _ _
    have hpj : comparison p z ≫ NaturalHom.π _ _ j = component p z j := comparison_spec _ _ _
    rw [hqj]
    dsimp only [k]
    rw [postcomp_π, ← Category.assoc (comparison p z), hpj]
    apply MonoidalClosed.uncurry_injective
    unfold component
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
      MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
    have hleft := tensorHom_def'_assoc (leg q j) (comparison r z)
      (eComp V (T.obj j).unop Q (S.obj z))
    erw [← hleft]
    have hI : MonoidalClosed.uncurry' (I.hom.app j) = comparison (c j) z := by
      change MonoidalClosed.uncurry' (MonoidalClosed.curry' (comparison (c j) z)) = _
      exact MonoidalClosed.uncurry'_curry' _
    rw [hI, Category.assoc]
    change (leg q j ⊗ₘ comparison r z) ≫ eComp V (T.obj j).unop Q (S.obj z) =
      leg p j ▷ (y ⟶[V] z) ≫ eComp V (G.obj j).unop y z ≫ comparison (c j) z
    change (leg q j ⊗ₘ (S.map y z ≫ enrichedPrecomp (NaturalHom.strictEquiv _ _ r) (S.obj z))) ≫
      eComp V (T.obj j).unop Q (S.obj z) =
      leg p j ▷ (y ⟶[V] z) ≫ eComp V (G.obj j).unop y z ≫
        S.map (G.obj j).unop z ≫ enrichedPrecomp
          (intoSection T H (fun j ↦ (G.obj j).unop) c j) (S.obj z)
    erw [← tensorHom_comp_whiskerLeft_assoc, ← eComp_middle, tensorHom_comp_whiskerRight_assoc,
      hr j, EnrichedFunctor.map_comp_assoc, eComp_precomp, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, tensorHom_comp_whiskerRight_assoc, Category.id_comp]
    simp only [Category.assoc]
    rfl
  letI := (isUniversal_iff q).1 hq (S.obj z)
  letI := (isUniversal_iff p).1 hp z
  have hk : IsIso k := by
    change IsIso (eHomWhiskerLeft V (StrictEnrichedFunctor.of U) I.hom)
    refine ⟨⟨eHomWhiskerLeft V (StrictEnrichedFunctor.of U) I.inv, ?_, ?_⟩⟩
    · rw [← eHomWhiskerLeft_comp, I.hom_inv_id, eHomWhiskerLeft_id]
    · rw [← eHomWhiskerLeft_comp, I.inv_hom_id, eHomWhiskerLeft_id]
  have hh : IsIso (comparison r z ≫ comparison q (S.obj z)) := by rw [he]; infer_instance
  exact IsIso.of_isIso_comp_right (comparison r z) (comparison q (S.obj z))

end ComposeFamilies

section ImageSubstitution

open private mapSections postcomp_π from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

@[reassoc]
private theorem comparison_mapFamily (F : EnrichedFunctor V K L)
    {W : EnrichedFunctor V D V} {H : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W H x) (y : K) :
    F.map x y ≫ comparison (mapFamily F c) (F.obj y) =
      comparison c y ≫ eHomWhiskerLeft V (StrictEnrichedFunctor.of W) (mapSections F H y) := by
  apply NaturalHom.hom_ext
  intro d
  simp only [Category.assoc]
  have h₁ : comparison (mapFamily F c) (F.obj y) ≫ NaturalHom.π _ _ d =
      component (mapFamily F c) (F.obj y) d := comparison_spec _ _ _
  have h₂ : comparison c y ≫ NaturalHom.π _ _ d = component c y d := comparison_spec _ _ _
  rw [h₁, postcomp_π, ← Category.assoc (comparison c y), h₂]
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  simp only [component, MonoidalClosed.uncurry_curry, mapFamily_leg, mapSections,
    MonoidalClosed.uncurry'_curry', comp_whiskerRight_assoc, Category.assoc]
  change _ ≫ _ ≫ _ ≫ eComp V (F.obj (H.obj d).unop) (F.obj x) (F.obj y) =
    _ ≫ eComp V (H.obj d).unop x y ≫ F.map (H.obj d).unop y
  rw [EnrichedFunctor.map_comp]
  simp only [tensorHom_def'_assoc, whisker_exchange_assoc]
  rfl

@[reassoc]
private theorem postcomp_mapFamily (F : EnrichedFunctor V K L)
    {W : EnrichedFunctor V D V} {H : EnrichedFunctor V D Kᵒᵖ} {x : K}
    (c : SectionCone W H x) (P : EnrichedFunctorCategory V D V) :
    enrichedPostcomp P (NaturalHom.strictEquiv _ _ c) ≫
        eHomWhiskerLeft V P (mapSections F H x) =
      enrichedPostcomp P (NaturalHom.strictEquiv _ _ (mapFamily F c)) := by
  change eHomWhiskerLeft V P c ≫ eHomWhiskerLeft V P (mapSections F H x) =
    eHomWhiskerLeft V P (StrictNatTrans.comp c (mapSections F H x))
  rw [← eHomWhiskerLeft_comp]
  rfl

variable (F : EnrichedFunctor V K L)
variable {T : EnrichedFunctor V J (EnrichedFunctorCategory V D V)ᵒᵖ}
variable {H : EnrichedFunctor V D Kᵒᵖ} {G : EnrichedFunctor V J Kᵒᵖ}
variable {c : ∀ j, SectionCone (T.obj j).unop.toEnrichedFunctor H (G.obj j).unop}

private theorem compatible_mapFamily (hG : Compatible T H G c) :
    Compatible T (H.comp V (opposite F)) (G.comp V (opposite F)) (fun j ↦ mapFamily F (c j)) := by
  intro a b
  change (G.map a b ≫ F.map (G.obj b).unop (G.obj a).unop) ≫
      comparison (mapFamily F (c b)) (F.obj (G.obj a).unop) =
    T.map a b ≫ enrichedPostcomp (T.obj b).unop (NaturalHom.strictEquiv _ _ (mapFamily F (c a)))
  rw [Category.assoc, comparison_mapFamily, ← Category.assoc (G.map a b), hG a b, Category.assoc,
    postcomp_mapFamily]

private theorem substitutes_mapFamily {U : EnrichedFunctor V J V}
    {Q : EnrichedFunctorCategory V D V} {q : SectionCone U T Q}
    {y : K} {p : SectionCone U G y} {r : SectionCone Q.toEnrichedFunctor H y}
    (hr : Substitutes T H G c q p r) :
    Substitutes T (H.comp V (opposite F)) (G.comp V (opposite F))
      (fun j ↦ mapFamily F (c j)) q (mapFamily F p) (mapFamily F r) := by
  intro j
  change leg q j ≫ enrichedPostcomp (T.obj j).unop (NaturalHom.strictEquiv _ _ (mapFamily F r)) =
    leg (mapFamily F p) j ≫ comparison (mapFamily F (c j)) (F.obj y)
  rw [mapFamily_leg, Category.assoc, comparison_mapFamily, ← Category.assoc (leg p j), ← hr j,
    Category.assoc, postcomp_mapFamily]

end ImageSubstitution

/-- An individual substitution uses exactly its inner and outer universal families.
If these families are preserved, the substituted family is preserved. -/
theorem substitution : WeightClassSpec.Substitution.{w,v,i,u,u'} := by
  intro V _ _ _ D J _ _ K _ L _ ops U T
  cases ops_unique ops
  intro Q q hq H F x c hc
  let G := substitutionDiagram T H x c hc
  have hG : Compatible T H G c := liftedMap_comparison T H x c hc
  refine ⟨G, fun _ ↦ rfl, fun y p hp ↦ ?_⟩
  obtain ⟨r, hr⟩ := exists_substitutes T H G c q p hq hG hc
  refine ⟨r, isUniversal_of_substitutes T H G c q p hq hp hG hc r hr, ?_⟩
  rintro ⟨hm, p', hp', he⟩
  have hpm : IsUniversal (mapFamily F p) := by
    have e : p' = mapFamily F p := family_ext (fun j ↦ (he j).trans (mapFamily_leg F p j).symm)
    exact e ▸ hp'
  have hcm (j : J) : IsUniversal (mapFamily F (c j)) := by
    obtain ⟨c', hc', he'⟩ := hm j
    have e : c' = mapFamily F (c j) :=
      family_ext (fun d ↦ (he' d).trans (mapFamily_leg F (c j) d).symm)
    exact e ▸ hc'
  refine ⟨mapFamily F r, ?_, mapFamily_leg F r⟩
  exact isUniversal_of_substitutes _ _ _ _ q (mapFamily F p) hq hpm
    (compatible_mapFamily F hG) hcm (mapFamily F r) (substitutes_mapFamily F hr)

section Closure

open WeightClassSpec (Closure)
open private comp_leg from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits

variable (Ψ : WeightClass.{w,v,i} V) (F : EnrichedFunctor V K L)
variable (H : EnrichedFunctor V D Kᵒᵖ)

/-- One universal family together with universality of its image suffices
to check preservation of all universal families with the same weight. -/
private def PreservedFamily (W : EnrichedFunctor V D V) : Prop :=
  ∃ (x : K) (c : SectionCone W H x), IsUniversal c ∧ IsUniversal (mapFamily F c)

private theorem map_representableFamily (a : D) :
    mapFamily F (representableFamily H a) = representableFamily (H.comp V (opposite F)) a := by
  apply family_ext
  intro d
  change leg (mapFamily F (representableFamily H a)) d =
    leg (representableFamily (H.comp V (opposite F)) a) d
  rw [mapFamily_leg, representableFamily_leg, representableFamily_leg]
  rfl

private theorem preservedFamily_of_iso {P Q : EnrichedFunctorCategory V D V}
    (e : P ≅ Q) (h : PreservedFamily F H P.toEnrichedFunctor) :
    PreservedFamily F H Q.toEnrichedFunctor := by
  obtain ⟨x, c, hc, hm⟩ := h
  let a : StrictEnrichedFunctor.of Q.toEnrichedFunctor ≅
      StrictEnrichedFunctor.of P.toEnrichedFunctor := e.symm
  have he : mapFamily F (changeWeight c a.hom) =
      changeWeight (mapFamily F c) a.hom := by
    apply family_ext
    intro d
    change leg (mapFamily F (changeWeight c a.hom)) d =
      leg (changeWeight (mapFamily F c) a.hom) d
    rw [mapFamily_leg]
    unfold changeWeight
    simp only [leg, comp_leg, Category.assoc]
    exact congrArg (fun g ↦ MonoidalClosed.uncurry' (a.hom.app d) ≫ g)
      (mapFamily_leg F c d).symm
  refine ⟨x, changeWeight c a.hom, isUniversal_changeWeight c a hc, ?_⟩
  rw [he]
  exact isUniversal_changeWeight (mapFamily F c) a hm

private theorem closure_preservedFamily
    (hK : WeightClassSpec.Cocomplete Ψ K) (hF : WeightClassSpec.Cocontinuous Ψ F)
    {P : EnrichedFunctorCategory V D V} (h : Closure Ψ D NaturalHom.pointwiseOperations P) :
    PreservedFamily F H P.toEnrichedFunctor := by
  induction h with
  | representable a =>
    refine ⟨(H.obj a).unop, representableFamily H a, isUniversal_representableFamily H a, ?_⟩
    rw [map_representableFamily]
    exact isUniversal_representableFamily _ a
  | iso _ e ih => exact preservedFamily_of_iso F H e ih
  | colimit U hU T _ q hq ih =>
    classical
    choose x c hc using ih
    obtain ⟨G, _, hG⟩ := substitution NaturalHom.pointwiseOperations U T q hq H F x c
      (fun j ↦ (hc j).1)
    obtain ⟨y, p, hp⟩ := hK U hU G
    obtain ⟨r, hr, hr'⟩ := hG y p hp
    have hT : ∀ j, ∃ c' : SectionCone (T.obj j).unop.toEnrichedFunctor
        (H.comp V (opposite F)) (F.obj (x j)), IsUniversal c' ∧
        ∀ d, leg c' d = leg (c j) d ≫ F.map (H.obj d).unop (x j) :=
      fun j ↦ ⟨mapFamily F (c j), (hc j).2, mapFamily_leg F (c j)⟩
    obtain ⟨r', hur', he⟩ := hr' ⟨hT, hF U hU G y p hp⟩
    have heq : r' = mapFamily F r := family_ext (fun d ↦ (he d).trans (mapFamily_leg F r d).symm)
    exact ⟨y, r, hr, heq ▸ hur'⟩

private theorem cocontinuous_id (Φ : WeightClass.{w,v,i} V) :
    WeightClassSpec.Cocontinuous Φ (EnrichedFunctor.id V K) := by
  intro A _ W hW H x c hc
  let G := H.comp V (opposite (EnrichedFunctor.id V K))
  have hH : G = H := by
    refine EnrichedFunctor.ext V (F := G) (G := H) (fun _ ↦ rfl) ?_
    intro a b
    simp only [G, EnrichedFunctor.comp_map, WeightedLimitsSpec.opposite, EnrichedFunctor.id_map, eqToHom_refl,
      Category.comp_id]
    exact Category.comp_id _
  have aux (T : EnrichedFunctor V A Kᵒᵖ) (ht : T = H) :
      ∃ p : SectionCone W T x, IsUniversal p ∧ ∀ a,
        leg p a ≫ eqToHom (by cases ht; rfl : ((T.obj a).unop ⟶[V] x) =
          ((H.obj a).unop ⟶[V] x)) = leg c a := by
    subst T
    exact ⟨c, hc, fun a ↦ Category.comp_id _⟩
  obtain ⟨p, hp, he⟩ := aux G hH
  refine ⟨p, hp, fun a ↦ ?_⟩
  simpa only [eqToHom_refl, Category.comp_id, EnrichedFunctor.id_map] using he a

end Closure

open private mapFamily_isUniversal_of_reference from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise

/-- Cocompleteness and cocontinuity extend from a class to its saturation. -/
theorem colimitGeneration : WeightClassSpec.ColimitGeneration.{w,v,i,u,u'} := by
  intro V _ _ _ K _ L _ Ψ F hk
  constructor
  · intro A _ W hW H
    obtain ⟨x, c, hc, _⟩ := closure_preservedFamily Ψ (EnrichedFunctor.id V K) H
      hk (cocontinuous_id Ψ) ((mem_saturation_iff Ψ W).1 hW)
    exact ⟨x, c, hc⟩
  · constructor
    · intro hf A _ W hW H y c hc
      obtain ⟨x, p, hp, hm⟩ := closure_preservedFamily Ψ F H hk hf ((mem_saturation_iff Ψ W).1 hW)
      exact ⟨mapFamily F c, mapFamily_isUniversal_of_reference p F hp hm c hc, mapFamily_leg F c⟩
    · intro hf A _ W hW
      exact hf W (generatorInSaturation Ψ A W hW)

/-- Completeness and continuity extend from a class to its saturation. -/
theorem limitGeneration : WeightClassSpec.LimitGeneration.{w,v,i,u,u'} := by
  intro V _ _ _ K _ L _ Ψ F hk
  obtain ⟨hks, hs⟩ := colimitGeneration Ψ (opposite F) ((complete_iff_op_cocomplete Ψ).1 hk)
  exact ⟨(complete_iff_op_cocomplete _).2 hks,
    (continuous_iff_op_cocontinuous Ψ F).trans
      (hs.trans (continuous_iff_op_cocontinuous _ F).symm)⟩

end WeightClass
end TopicsUA
