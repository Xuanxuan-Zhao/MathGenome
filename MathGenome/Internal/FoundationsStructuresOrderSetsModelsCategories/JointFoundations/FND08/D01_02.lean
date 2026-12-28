import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.D01_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.EnrichedEnd

open CategoryTheory MonoidalCategory BraidedCategory Limits
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.EnrichedEnd
open JointFoundations.FND08 JointFoundations.FND08.EnrichedEnd
noncomputable section
namespace JointFoundations.FND08.Yoneda
universe v u w
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {A : Type w} [P : VCategory V A]
attribute [local instance] closedEnrichment

private lemma betaE {T X Y : V} (f : T ⊗ X ⟶ Y) :
    RightTensorHomEquiv T X Y f ▷ X ≫ rightEval X Y = f :=
  (RightTensorHomEquiv T X Y).symm_apply_apply f

private lemma pairEval {S T X Y Z : V}
    (f : S ⟶ InternalHom Y Z) (g : T ⟶ InternalHom X Y) :
    ((f ⊗ₘ g) ≫ selfComp X Y Z) ▷ X ≫ rightEval X Z =
      (α_ _ _ _).hom ≫ _ ◁ (g ▷ X ≫ rightEval X Y) ≫ f ▷ Y ≫ rightEval Y Z := by
  unfold selfComp
  rw [comp_whiskerRight, Category.assoc, betaE, tensorHom_def, comp_whiskerRight,
    Category.assoc, associator_naturality_middle_assoc, associator_naturality_left_assoc,
    whisker_exchange_assoc, whiskerLeft_comp, Category.assoc]

variable (a b c : A) (G H : VFunctor V A V)

omit [SymmetricCategory V] [MonoidalClosed V] in
private lemma leftId : P.id b ▷ _ ≫ P.comp a b b = (λ_ _).hom := by
  apply (cancel_epi (λ_ _).inv).mp
  rw [P.left_unit, Iso.inv_hom_id]

abbrev rep (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] {A : Type w} [P : VCategory V A] (a : A) : VFunctor V A V where
  obj := P.Hom a
  map b c := RightTensorHomEquiv _ _ _ (P.comp a b c)
  map_id b := by
    apply (RightTensorHomEquiv _ _ _).symm.injective
    change (_ ≫ RightTensorHomEquiv _ _ _ (P.comp a b b)) ▷ _ ≫ rightEval _ _ =
      selfUnit _ ▷ _ ≫ rightEval _ _
    unfold selfUnit
    rw [comp_whiskerRight, Category.assoc, betaE, betaE, leftId]
  map_comp b c d := by
    apply (RightTensorHomEquiv _ _ _).symm.injective
    change (P.comp b c d ≫ RightTensorHomEquiv _ _ _ (P.comp a b d)) ▷ _ ≫ rightEval _ _ =
      ((_ ⊗ₘ _) ≫ selfComp _ _ _) ▷ _ ≫ rightEval _ _
    rw [pairEval, betaE, betaE, comp_whiskerRight, Category.assoc, betaE,
      ← Iso.inv_comp_eq]
    exact P.assoc a b c d

private lemma action (b c : A) : act rfl G b c =
    G.map b c ▷ _ ≫ rightEval _ _ := by
  unfold act
  rw [eqToHom_refl, Category.comp_id]
  rfl

private lemma repAct : act rfl (rep V a) b c = P.comp a b c := by
  rw [action]
  exact betaE _

private lemma actId : P.id a ▷ _ ≫ act rfl G a a = (λ_ _).hom := by
  rw [action, ← comp_whiskerRight_assoc, G.map_id]
  exact betaE _

private lemma actComp : P.comp a b c ▷ _ ≫ act rfl G a c =
    (α_ _ _ _).hom ≫ _ ◁ act rfl G a b ≫ act rfl G b c := by
  rw [action, ← comp_whiskerRight_assoc, G.map_comp, action, action]
  exact pairEval (G.map b c) (G.map a b)

private lemma familyNat : Natural rfl (rep V a) G (G.obj a)
    (fun b => (β_ _ _).hom ≫ act rfl G a b) := by
  intro b c
  dsimp only
  rw [repAct, braiding_naturality_right_assoc, actComp, braiding_tensor_right_hom]
  unfold swap
  simp only [Category.assoc, Iso.inv_hom_id_assoc, whiskerLeft_comp]

variable [HasProducts.{w} V] [HasEqualizers V]
abbrev N := NatObj rfl (rep V a) G
abbrev C (b : A) : N a G ⊗ P.Hom a b ⟶ G.obj b := component rfl (rep V a) G b

def ev : N a G ⟶ G.obj a := (ρ_ _).inv ≫ _ ◁ P.id a ≫ C a G a
def back : G.obj a ⟶ N a G := EnrichedEnd.lift rfl (rep V a) G _ (familyNat a G)

private lemma backC (b : A) : back a G ▷ _ ≫ C a G b =
    (β_ _ _).hom ≫ act rfl G a b :=
  lift_eval rfl (rep V a) G _ (familyNat a G) b

private lemma backEv : back a G ≫ ev a G = 𝟙 _ := by
  unfold ev
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, backC,
    braiding_naturality_right_assoc, actId, braiding_tensorUnit_right]
  simp

omit [MonoidalClosed V] [HasProducts V] [HasEqualizers V] in
@[reassoc] private lemma insert {X T Y : V} (f : 𝟙_ V ⟶ Y) :
    T ◁ (ρ_ X).inv ≫ T ◁ X ◁ f ≫ swap T X Y =
      (β_ T X).hom ≫ X ◁ (ρ_ T).inv ≫ X ◁ T ◁ f := by
  unfold swap
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]
  monoidal

private lemma recover (b : A) :
    ev a G ▷ _ ≫ (β_ _ _).hom ≫ act rfl G a b = C a G b := by
  have d := component_natural rfl (rep V a) G a b
  rw [repAct] at d
  change N a G ◁ P.comp a a b ≫ C a G b =
    swap _ _ _ ≫ _ ◁ C a G a ≫ act rfl G a b at d
  unfold ev
  rw [braiding_naturality_left_assoc]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [← insert_assoc]
  simp only [← d]
  rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc, Category.assoc,
    P.right_unit, MonoidalCategory.whiskerLeft_id, Category.id_comp]

def isoY : N a G ≅ G.obj a where
  hom := ev a G
  inv := back a G
  inv_hom_id := backEv a G
  hom_inv_id := by
    apply hom_ext rfl (rep V a) G
    intro b
    change (ev a G ≫ back a G) ▷ _ ≫ C a G b = (𝟙 _) ▷ _ ≫ C a G b
    rw [comp_whiskerRight, Category.assoc, backC, recover, id_whiskerRight, Category.id_comp]

private lemma natG : composeMap rfl (rep V a) G H ≫ ev a H =
    _ ◁ ev a G ≫ component rfl G H a := by
  unfold ev C
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, compose_eval,
    associator_naturality_right_assoc]
  monoidal

private lemma natA :
    _ ◁ back b (rep V a) ≫ composeMap rfl (rep V b) (rep V a) G ≫ ev b G =
      ev a G ▷ _ ≫ (β_ _ _).hom ≫ act rfl G a b := by
  rw [natG, ← whiskerLeft_comp_assoc, backEv, whiskerLeft_id, Category.id_comp, recover]

private lemma mapId : P.id a ≫ back a (rep V a) = unitMap rfl (rep V a) := by
  apply (cancel_mono (isoY a (rep V a)).hom).mp
  change (_ ≫ _) ≫ ev _ _ = _ ≫ ev _ _
  rw [Category.assoc, backEv, Category.comp_id]
  unfold ev C
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, unit_eval,
    leftUnitor_naturality]
  simp [unitors_equal]

private lemma mapComp :
    (β_ _ _).hom ≫ P.comp a b c ≫ back c (rep V a) =
      (back b (rep V a) ⊗ₘ back c (rep V b)) ≫
        composeMap rfl (rep V c) (rep V b) (rep V a) := by
  apply (cancel_mono (isoY c (rep V a)).hom).mp
  change _ ≫ ev c (rep V a) = _ ≫ ev c (rep V a)
  rw [tensorHom_def, Category.assoc, Category.assoc, backEv, Category.comp_id,
    Category.assoc, Category.assoc, natA, ← comp_whiskerRight_assoc, backEv,
    id_whiskerRight, Category.id_comp, repAct]

omit P in
theorem resultFor (P : VCategory V A) :
    Specs.JointFoundations.FND08.Yoneda.conclusion (Q := closedEnrichment V) rfl P := by
  refine ⟨rep V, fun _ _ => rfl, enrichment (A := A) (Q := closedEnrichment V) rfl,
    (fun F => unitMap rfl F), (fun F G H => composeMap rfl F G H),
    (fun a G => isoY a G), ?_, rfl, HEq.rfl, HEq.rfl, (fun F => unit_eval rfl F),
    (fun F G H => compose_eval rfl F G H), ?_, ?_,
    (fun a G H => natG a G H), ?_⟩
  · intro a b c
    simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp, Category.comp_id, repAct]
  · intro a G
    rw [eqToHom_refl, Category.comp_id]
    rfl
  · intro a G T t b
    simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp, comp_whiskerRight,
      Category.assoc]
    exact congrArg (fun f => t ▷ P.Hom a b ≫ f) (backC a G b)
  · dsimp only
    simp only [eqToHom_refl, Category.id_comp]
    exact ⟨(fun a b G => natA a b G), fun a b => inferInstanceAs (IsIso (isoY b (rep V a)).inv),
      (fun a => mapId a), (fun a b c => mapComp a b c)⟩

theorem enrichedYoneda : Specs.JointFoundations.FND08.Yoneda.enrichedYoneda := by
  intro V _ _ _ _
  refine ⟨closedEnrichment V, rfl, HEq.rfl, HEq.rfl, ?_⟩
  intro A P _ _
  refine ⟨resultFor P, resultFor (Specs.JointFoundations.FND08.Yoneda.opposite P), ?_⟩
  cases P
  unfold Specs.JointFoundations.FND08.Yoneda.opposite
  dsimp only
  congr 1
  funext a b c
  exact SymmetricCategory.symmetry_assoc _ _ _

end JointFoundations.FND08.Yoneda
