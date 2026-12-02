import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.TheoryProductPowerModelTest
import MathGenome.Internal.UniversalAlgebraDeepening.Specs.TopicsUA.Category.WeightedPresentableArityTheorem
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions

import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.AbsoluteWeightedArityPresentations
import MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedPresentableArityTheorem
/-! The product and power criterion for models of a weighted Lawvere theory (CA10). -/

noncomputable section

namespace TopicsUA.TheoryProductPowerModelTest

open CategoryTheory CategoryTheory.Limits CategoryTheory.Category MonoidalCategory BraidedCategory
open scoped MonoidalClosed
open EnrichedTheorySpec WeightClassSpec WeightedArityNerveSpec WeightedLimitsSpec WeightedLimits
open TheoryProductPowerModelTestSpec AbsoluteWeightedArityPresentationsSpec

open private family_ext from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.WeightedLimits
open private mapFamily_isUniversal_of_reference from MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedPointwise
open private toDoubleCone toDoubleCone_leg universal_double_iff from
  MathGenome.Internal.UniversalAlgebraDeepening.TopicsUA.Category.EnrichedTheoryDefinitions

set_option backward.isDefEq.respectTransparency false

universe w v i u z

variable {V : Type v} [Category.{w} V] [MonoidalCategory V] [EnrichedBase.{w,v,i} V]
  {A : Type u} [EnrichedCategory V A]
  {Φ : Class.{w,v,i} V}

theorem restrictionCriterion : RestrictionCriterion (A := A) Φ := by
  intro E M
  constructor
  · rintro ⟨N, rfl⟩
    exact N.property
  · intro h
    exact ⟨⟨StrictEnrichedFunctor.of M, h⟩, rfl⟩

section Discrete

local instance (D : Type i) : EnrichedCategory V D := discreteEnrichment D

private theorem discrete_naturality {D : Type i} {K : Type*} [EnrichedCategory V K]
    (F G : EnrichedFunctor V D K) {Z : V}
    (f : ∀ d, Z ⟶ F.obj d ⟶[V] G.obj d) : EnrichedNaturalHomSpec.IsNatural F G f := by
  intro a b
  by_cases hab : a = b
  · subst b
    have hi : IsIso (eId V a) := by
      rw [discreteId]
      infer_instance
    apply (cancel_epi (Z ◁ eId V a)).mp
    simp only [braiding_naturality_right_assoc, whiskerRight_comp_tensorHom_assoc,
      whiskerLeft_comp_tensorHom_assoc, EnrichedFunctor.map_id]
    apply (cancel_epi (ρ_ Z).inv).mp
    rw [rightUnitor_inv_braiding_assoc, tensorHom_def'_assoc (eId V (F.obj a)),
      ← leftUnitor_inv_naturality_assoc, e_id_comp, Category.comp_id]
    rw [tensorHom_def_assoc (f a), ← rightUnitor_inv_naturality_assoc,
      e_comp_id, Category.comp_id]
  · exact (initialTensorRight Z (discreteOffDiagonal hab)).hom_ext _ _

/-- The enriched hom of diagrams on a discrete shape is the product of their component homs. -/
def discreteNaturalHomIso {D : Type i} {K : Type*} [EnrichedCategory V K]
    (F G : EnrichedFunctor V D K) :
    NaturalHom.obj F G ≅ ∏ᶜ (fun d ↦ F.obj d ⟶[V] G.obj d) where
  hom := Pi.lift (NaturalHom.π F G)
  inv := NaturalHom.lift _ (discrete_naturality F G
    (Pi.π (fun d ↦ F.obj d ⟶[V] G.obj d)))
  hom_inv_id := by
    apply NaturalHom.hom_ext
    intro d
    simp
  inv_hom_id := by
    apply Pi.hom_ext
    intro d
    simp

private def singletonNaturalHomIso {K : Type*} [EnrichedCategory V K]
    (F G : EnrichedFunctor V PUnit.{i+1} K) :
    NaturalHom.obj F G ≅ (F.obj PUnit.unit ⟶[V] G.obj PUnit.unit) where
  hom := NaturalHom.π F G PUnit.unit
  inv := NaturalHom.lift (fun | PUnit.unit => 𝟙 _) (discrete_naturality F G _)
  hom_inv_id := by
    apply NaturalHom.hom_ext
    intro d
    cases d
    simp
  inv_hom_id := by simp

def coneLeg {D : Type i} {K : Type*} [EnrichedCategory V K]
    {W : EnrichedFunctor V D V} {H : EnrichedFunctor V D K} {x : K}
    (c : Cone W H x) (d : D) : W.obj d ⟶ x ⟶[V] H.obj d :=
  leg c d

/-- Every family of legs on a free discrete shape gives a weighted cone. -/
theorem exists_discreteCone {D : Type i} {K : Type*} [EnrichedCategory V K]
    {W : EnrichedFunctor V D V} {H : EnrichedFunctor V D K} {x : K}
    (a : ∀ d, W.obj d ⟶ x ⟶[V] H.obj d) :
    ∃ c : Cone W H x, ∀ d, coneLeg c d = a d := by
  let S := sections (doubleOpposite H) (Opposite.op x)
  let f (d : D) : 𝟙_ V ⟶ (ihom (W.obj d)).obj (S.obj d) := MonoidalClosed.curry' (a d)
  let t : EnrichedNaturalHomSpec.Family (𝟙_ V) W S := ⟨f, discrete_naturality W S f⟩
  refine ⟨(StrictNatTrans.equivGraded W S).symm t, fun d ↦ ?_⟩
  exact MonoidalClosed.uncurry'_curry' (a d)

/-- The one-label weighted limit is the power by C, with the canonical closed transpose. -/
theorem isPower_iff {K : Type*} [EnrichedCategory V K] (C : V)
    {H : EnrichedFunctor V PUnit.{i+1} K} {x : K}
    (c : Cone (powerWeight C) H x) :
    IsLimit c ↔ ∀ y : K,
      IsIso (MonoidalClosed.curry (coneLeg c PUnit.unit ▷ (y ⟶[V] x) ≫
        (β_ (x ⟶[V] H.obj PUnit.unit) (y ⟶[V] x)).hom ≫ eComp V y x (H.obj PUnit.unit)) :
        (y ⟶[V] x) ⟶ (ihom C).obj (y ⟶[V] H.obj PUnit.unit)) := by
  refine (isWeightedLimit_iff c).trans ?_
  apply forall_congr'
  intro y
  let e := singletonNaturalHomIso (powerWeight C) (sections (doubleOpposite H) (Opposite.op y))
  have h := limitComparison_π c y PUnit.unit
  change limitComparison c y ≫ e.hom =
    MonoidalClosed.curry (coneLeg c PUnit.unit ▷ (y ⟶[V] x) ≫
      (β_ (x ⟶[V] H.obj PUnit.unit) (y ⟶[V] x)).hom ≫ eComp V y x (H.obj PUnit.unit)) at h
  rw [← h]
  exact ⟨fun hi ↦ by infer_instance, fun hi ↦ IsIso.of_isIso_comp_right _ e.hom⟩

private def unitHomIso (X : V) : (ihom (𝟙_ V)).obj X ≅ X where
  hom := (λ_ ((ihom (𝟙_ V)).obj X)).inv ≫ (ihom.ev (𝟙_ V)).app X
  inv := MonoidalClosed.curry (λ_ X).hom
  hom_inv_id := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
      leftUnitor_naturality, Iso.hom_inv_id_assoc, MonoidalClosed.uncurry_id_eq_ev]
  inv_hom_id := by
    rw [leftUnitor_inv_naturality_assoc, ← MonoidalClosed.uncurry_eq,
      MonoidalClosed.uncurry_curry, Iso.inv_hom_id]

/-- The constant-unit discrete weighted limits are enriched finite products. -/
theorem isFiniteProduct_iff {K : Type*} [EnrichedCategory V K] (n : ℕ)
    {H : EnrichedFunctor V (ULift.{i} (Fin n)) K} {x : K}
    (c : Cone (finiteProductWeight n) H x) :
    IsLimit c ↔ ∀ y : K,
      IsIso (Pi.lift (fun d ↦ enrichedPostcomp y (coneLeg c d)) :
        (y ⟶[V] x) ⟶ ∏ᶜ (fun d : ULift.{i} (Fin n) ↦ y ⟶[V] H.obj d)) := by
  refine (isWeightedLimit_iff c).trans ?_
  apply forall_congr'
  intro y
  let G := sections (doubleOpposite H) (Opposite.op y)
  let e := discreteNaturalHomIso (finiteProductWeight n) G ≪≫
    Pi.mapIso (fun d ↦ unitHomIso (y ⟶[V] H.obj d))
  have he : limitComparison c y ≫ e.hom = Pi.lift (fun d ↦ enrichedPostcomp y (coneLeg c d)) := by
    apply Pi.hom_ext
    intro d
    change (_ ≫ (_ ≫ (Pi.mapIso _).hom)) ≫ _ = _
    simp only [Category.assoc, Pi.mapIso_hom_π, discreteNaturalHomIso,
      Pi.lift_comp_π, Pi.lift_comp_π_assoc]
    rw [← Category.assoc (limitComparison c y), limitComparison_π]
    change MonoidalClosed.curry _ ≫ ((λ_ _).inv ≫ (ihom.ev _).app _) = _
    rw [leftUnitor_inv_naturality_assoc, ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
    change (λ_ (y ⟶[V] x)).inv ≫ coneLeg c d ▷ (y ⟶[V] x) ≫
      (β_ (x ⟶[V] H.obj d) (y ⟶[V] x)).hom ≫ eComp V y x (H.obj d) = _
    rw [braiding_naturality_left_assoc, leftUnitor_inv_braiding_assoc]
    rfl
  rw [← he]
  exact ⟨fun hi ↦ by infer_instance, fun hi ↦ IsIso.of_isIso_comp_right _ e.hom⟩

/-- Enriched diagrams on a free discrete shape are determined by their objects. -/
theorem discreteDiagram_ext {D : Type i} {K : Type*} [EnrichedCategory V K]
    {F G : EnrichedFunctor V D K} (h : ∀ a, F.obj a = G.obj a) : F = G := by
  apply EnrichedFunctor.ext V h
  intro a b
  by_cases hab : a = b
  · subst b
    have : IsIso (eId V a) := by
      rw [discreteId]
      infer_instance
    apply (cancel_epi (eId V a)).mp
    rw [F.map_id_assoc, G.map_id]
    have id_congr {x y : K} (e : x = y) :
        eId V x ≫ eqToHom (congrArg (fun z : K ↦ z ⟶[V] z) e) = eId V y := by
      subst y
      simp
    exact id_congr (h a)
  · exact (discreteOffDiagonal hab).hom_ext _ _

/-- Lift a discrete diagram along the arity functor by lifting each label. -/
theorem liftDiscreteDiagram {D : Type i} (E : Lawvere (A := A) Φ)
    (H : EnrichedFunctor V D E.L) :
    ∃ J : EnrichedFunctor V D Aᵒᵖ, J.comp V E.lawvereArity = H := by
  let labels a := (opLabelEquiv A).symm (H.obj a)
  refine ⟨discreteDiagram labels, discreteDiagram_ext ?_⟩
  intro a
  exact (E.obj.onLabels _).trans ((opLabelEquiv A).apply_symm_apply (H.obj a))

private theorem isLimit_congr {D : Type i} {K : Type*} [EnrichedCategory V K]
    {W : EnrichedFunctor V D V} {H J : EnrichedFunctor V D K} {x : K}
    (h : H = J) (c : Cone W H x) (p : Cone W J x)
    (hlegs : ∀ d, HEq (leg c d) (leg p d)) : IsLimit c ↔ IsLimit p := by
  subst J
  have he : c = p := family_ext (fun d ↦ eq_of_heq (hlegs d))
  rw [he]

private theorem isLimit_mapCone_comp {D : Type i} {K L T : Type*}
    [EnrichedCategory V K] [EnrichedCategory V L] [EnrichedCategory V T]
    (F : EnrichedFunctor V K L) (G : EnrichedFunctor V L T)
    {W : EnrichedFunctor V D V} {H : EnrichedFunctor V D K} {x : K} (c : Cone W H x) :
    IsLimit (mapCone (F.comp V G) c) ↔ IsLimit (mapCone G (mapCone F c)) := by
  apply isLimit_congr
  · refine EnrichedFunctor.ext V (F := H.comp V (F.comp V G))
      (G := (H.comp V F).comp V G) (fun _ ↦ rfl) ?_
    intro a b
    simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp_map, Category.assoc]
    rfl
  · intro d
    apply heq_of_eq
    simp only [mapCone_leg, EnrichedFunctor.comp_map, Category.assoc]
    rfl

/-- A generator limit lifts to the complete arity category. Its image gives a
reference limit in the theory, and preservation of this image tests every cone. -/
private theorem discrete_preservation {D : Type i} (E : Lawvere (A := A) Φ)
    (M : EnrichedFunctor V E.L V) (W : EnrichedFunctor V D V)
    (hW : Φ D W) (hA : Complete Φ Aᵒᵖ) :
    PreservesLimitsOfWeight (E.lawvereArity.comp V M) W ↔ PreservesLimitsOfWeight M W := by
  have hE : Continuous Φ E.lawvereArity := E.property
  constructor
  · intro h H
    obtain ⟨J, rfl⟩ := liftDiscreteDiagram E H
    obtain ⟨a, c, hc⟩ := hA W hW J
    have hcE := (preservesLimit_iff _ _ _).mp (hE W hW J) a c hc
    have hcEM := (preservesLimit_iff _ _ _).mp (h J) a c hc
    have hcM := (isLimit_mapCone_comp E.lawvereArity M c).mp hcEM
    apply (preservesLimit_iff M W (J.comp V E.lawvereArity)).mpr
    intro x p hp
    exact mapFamily_isUniversal_of_reference (mapCone E.lawvereArity c) (opposite M)
      hcE hcM p hp
  · intro h H
    apply (preservesLimit_iff (E.lawvereArity.comp V M) W H).mpr
    intro x c hc
    apply (isLimit_mapCone_comp E.lawvereArity M c).mpr
    exact (preservesLimit_iff _ _ _).mp (h (H.comp V E.lawvereArity)) _ _
      ((preservesLimit_iff _ _ _).mp (hE W hW H) x c hc)

/-- On a complete arity domain, preservation of its generators is equivalent
to preservation of the generators in the theory. -/
theorem generatorCriterion (products : Prop) (powers : V → Prop)
    (hA : Complete Φ Aᵒᵖ) (hΦ : Φ = Saturation (Generator products powers)) :
    GeneratorCriterion (A := A) Φ (Generator products powers) := by
  intro E M
  rw [restrictionCriterion (Φ := Φ) E M]
  have inc {D : Type i} [EnrichedCategory V D] (W : EnrichedFunctor V D V)
      (hW : Generator products powers D W) : Φ D W := by
    rw [hΦ]
    exact WeightClass.generatorInSaturation _ D W hW
  have hgen : Complete (Generator products powers) Aᵒᵖ := fun W hW ↦ hA W (inc W hW)
  have gen := (WeightClass.limitGeneration (Generator products powers)
    (E.lawvereArity.comp V M) hgen).2
  rw [← hΦ] at gen
  rw [← gen]
  have test {D : Type i} [EnrichedCategory V D] (W : EnrichedFunctor V D V)
      (hW : Generator products powers D W) :
      PreservesLimitsOfWeight (E.lawvereArity.comp V M) W ↔ PreservesLimitsOfWeight M W := by
    cases hW with
    | product hp n => exact discrete_preservation E M _ (inc _ (.product hp n)) hA
    | power C hp => exact discrete_preservation E M _ (inc _ (.power C hp)) hA
  constructor
  · intro h D _ W hW
    exact (test W hW).mp (h W hW)
  · intro h D _ W hW
    exact (test W hW).mpr (h W hW)

end Discrete

private theorem complete_op {C : Type*} [EnrichedCategory V C] (h : Cocomplete Φ C) :
    Complete Φ Cᵒᵖ := by
  intro D _ W hW H
  obtain ⟨a, c, hc⟩ := h W hW H
  exact ⟨Opposite.op a, toDoubleCone c, (universal_double_iff (toDoubleCone_leg c)).mpr hc⟩

/-- The conditional derivation for CA10, with the three upstream propositions in order. -/
theorem productPowerModelTest_conditional
    (_arity : WeightedPresentableArityTheoremSpec.WeightedPresentableArityTheorem.{w,v,i,u})
    (_absolute : AbsolutePresentations.{w,v,i,u,z})
    (presentableColimits : PresentableColimits.{w,v,i,u}) :
    ProductPowerModelTest.{w,v,i,u} := by
  intro V _ _ _ K _ Φ hsmall hsat hA hB
  refine ⟨fun _ hI ↦ restrictionCriterion, restrictionCriterion, ?_⟩
  intro products powers hΦ
  refine ⟨?_, ?_⟩
  · intro A _ I hI
    exact generatorCriterion products powers (complete_op hI.cocomplete) hΦ
  · exact generatorCriterion products powers
      (complete_op (presentableColimits Φ hsmall hsat hA hB).1) hΦ

end TopicsUA.TheoryProductPowerModelTest

universe v8_closure_eeb44df5a30846da_u0 v8_closure_eeb44df5a30846da_u1 v8_closure_eeb44df5a30846da_u2 v8_closure_eeb44df5a30846da_u3
theorem _root_.«TopicsUA».«TheoryProductPowerModelTest».«productPowerModelTest» : _root_.«TopicsUA».«TheoryProductPowerModelTestSpec».«ProductPowerModelTest».{v8_closure_eeb44df5a30846da_u0, v8_closure_eeb44df5a30846da_u1, v8_closure_eeb44df5a30846da_u2, v8_closure_eeb44df5a30846da_u3} :=
  @_root_.«TopicsUA».«TheoryProductPowerModelTest».«productPowerModelTest_conditional».{v8_closure_eeb44df5a30846da_u0, v8_closure_eeb44df5a30846da_u1, v8_closure_eeb44df5a30846da_u2, v8_closure_eeb44df5a30846da_u3, 0} (@_root_.«TopicsUA».«WeightedPresentableArityTheorem».«weightedPresentableArityTheorem».{v8_closure_eeb44df5a30846da_u0, v8_closure_eeb44df5a30846da_u1, v8_closure_eeb44df5a30846da_u2, v8_closure_eeb44df5a30846da_u3}) (@_root_.«TopicsUA».«AbsoluteWeightedArityPresentations».«absolutePresentations».{v8_closure_eeb44df5a30846da_u0, v8_closure_eeb44df5a30846da_u1, v8_closure_eeb44df5a30846da_u2, v8_closure_eeb44df5a30846da_u3, 0}) (@_root_.«TopicsUA».«AbsoluteWeightedArityPresentations».«presentableColimits».{v8_closure_eeb44df5a30846da_u0, v8_closure_eeb44df5a30846da_u1, v8_closure_eeb44df5a30846da_u2, v8_closure_eeb44df5a30846da_u3})
