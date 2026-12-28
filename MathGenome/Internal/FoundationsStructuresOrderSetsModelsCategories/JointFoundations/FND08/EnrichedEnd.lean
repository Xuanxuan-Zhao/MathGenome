import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.D01_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EnrichedEnd

open CategoryTheory MonoidalCategory BraidedCategory Limits
open Specs.JointFoundations.FND08 Specs.JointFoundations.FND08.EnrichedEnd
noncomputable section
namespace JointFoundations.FND08.EnrichedEnd
universe v u w
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {A : Type w} [P : VCategory V A] [Q : VCategory V V]
  (h : Q.Hom = InternalHom) (F G H K : VFunctor V A V)
  [HasProducts.{w} V] [HasEqualizers V]

omit Q [HasProducts V] [HasEqualizers V] in
private lemma testEq {T X Y : V} (f g : T ⟶ InternalHom X Y) :
    f = g ↔ f ▷ X ≫ rightEval X Y = g ▷ X ≫ rightEval X Y :=
  (RightTensorHomEquiv T X Y).symm.injective.eq_iff.symm

omit Q [HasProducts V] [HasEqualizers V] in
private lemma betaEval {T X Y : V} (f : T ⊗ X ⟶ Y) :
    RightTensorHomEquiv T X Y f ▷ X ≫ rightEval X Y = f :=
  (RightTensorHomEquiv T X Y).symm_apply_apply f

omit [MonoidalClosed V] Q [HasProducts V] [HasEqualizers V] in
private lemma swap_param {T S X Y : V} (f : T ⟶ S) :
    f ▷ (X ⊗ Y) ≫ swap S X Y = swap T X Y ≫ X ◁ f ▷ Y := by
  unfold swap
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_left, comp_whiskerRight, Category.assoc,
    associator_naturality_middle]
  simp only [Category.assoc]

omit [HasEqualizers V] in
lemma comparison {T : V} (f : T ⟶ families F G) :
    f ≫ first h F G = f ≫ second h F G ↔
      Natural h F G T (fun b => f ▷ _ ≫ atObj F G b) := by
  have step (p : A × A) :
      (f ≫ first h F G) ≫ Pi.π (fun p : A × A =>
        InternalHom (P.Hom p.1 p.2 ⊗ F.obj p.1) (G.obj p.2)) p =
      (f ≫ second h F G) ≫ Pi.π (fun p : A × A =>
        InternalHom (P.Hom p.1 p.2 ⊗ F.obj p.1) (G.obj p.2)) p ↔
      T ◁ act h F p.1 p.2 ≫ f ▷ _ ≫ atObj F G p.2 =
        swap T _ _ ≫ _ ◁ (f ▷ _ ≫ atObj F G p.1) ≫ act h G p.1 p.2 := by
    unfold first second
    rw [Category.assoc, Category.assoc, Pi.lift_comp_π, Pi.lift_comp_π, testEq]
    simp only [comp_whiskerRight, Category.assoc, betaEval, whiskerLeft_comp]
    rw [← whisker_exchange_assoc, ← Category.assoc (f ▷ _) (swap _ _ _), swap_param]
    simp only [Category.assoc]
  constructor
  · intro e b c
    apply (step (b,c)).mp
    rw [e]
  · intro e
    exact Pi.hom_ext _ _ fun p => (step p).mpr (e _ _)

lemma hom_ext {T : V} {f g : T ⟶ NatObj h F G}
    (e : ∀ b, f ▷ _ ≫ component h F G b = g ▷ _ ≫ component h F G b) :
    f = g := by
  apply (cancel_mono (equalizer.ι (first h F G) (second h F G))).mp
  apply Pi.hom_ext
  intro b
  rw [testEq]
  simp only [comp_whiskerRight, Category.assoc]
  exact e b

lemma component_natural : Natural h F G (NatObj h F G) (component h F G) :=
  (comparison h F G _).mp (equalizer.condition _ _)

theorem represents : Specs.JointFoundations.FND08.EnrichedEnd.represents := by
  intro V _ _ _ _ A P Q h _ _ F G T
  constructor
  · intro f
    have e := (comparison h F G (f ≫ equalizer.ι _ _)).mp (by
      rw [Category.assoc, equalizer.condition, Category.assoc])
    simpa only [component, comp_whiskerRight, Category.assoc] using e
  intro θ hθ
  let p : T ⟶ families F G := Pi.lift fun b => RightTensorHomEquiv _ _ _ (θ b)
  have ep (b : A) : p ▷ _ ≫ atObj F G b = θ b := by
    unfold atObj p
    rw [← comp_whiskerRight_assoc, Pi.lift_comp_π, betaEval]
  have cond := (comparison h F G p).mpr (by simpa only [ep] using hθ)
  let f : T ⟶ NatObj h F G := equalizer.lift p cond
  have ef (b : A) : f ▷ _ ≫ component h F G b = θ b := by
    unfold component f
    rw [← comp_whiskerRight_assoc, equalizer.lift_ι, ep]
  exact ⟨f, ef, fun g eg => hom_ext h F G fun b => (eg b).trans (ef b).symm⟩

def lift {T : V} (θ : ∀ b, T ⊗ F.obj b ⟶ G.obj b) (e : Natural h F G T θ) :
    T ⟶ NatObj h F G :=
  ((represents V A h F G T).2 θ e).exists.choose

lemma lift_eval {T : V} (θ : ∀ b, T ⊗ F.obj b ⟶ G.obj b)
    (e : Natural h F G T θ) (b : A) :
    lift h F G θ e ▷ _ ≫ component h F G b = θ b :=
  ((represents V A h F G T).2 θ e).exists.choose_spec b

omit [HasProducts V] [HasEqualizers V] in
lemma unit_natural : Natural h F F (𝟙_ V) (fun b => (λ_ (F.obj b)).hom) := by
  intro b c
  rw [leftUnitor_naturality]
  unfold swap
  rw [braiding_tensorUnit_left]
  monoidal

omit [MonoidalClosed V] Q [HasProducts V] [HasEqualizers V] in
private lemma swap_last {T X Y Z : V} (f : Y ⟶ Z) :
    T ◁ X ◁ f ≫ swap T X Z = swap T X Y ≫ X ◁ T ◁ f := by
  unfold swap
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right]
  simp only [Category.assoc]

omit [MonoidalClosed V] Q [HasProducts V] [HasEqualizers V] in
private lemma swap_tensor (S T X Y : V) :
    (α_ S T (X ⊗ Y)).hom ≫ S ◁ swap T X Y ≫ swap S X (T ⊗ Y) =
      swap (S ⊗ T) X Y ≫ X ◁ (α_ S T Y).hom := by
  unfold swap
  rw [braiding_tensor_left_hom]
  monoidal

omit [HasProducts V] [HasEqualizers V] in
lemma comp_natural {S T : V} {φ : ∀ b, S ⊗ G.obj b ⟶ H.obj b}
    {θ : ∀ b, T ⊗ F.obj b ⟶ G.obj b}
    (e : Natural h G H S φ) (d : Natural h F G T θ) :
    Natural h F H (S ⊗ T) (fun b => (α_ _ _ _).hom ≫ S ◁ θ b ≫ φ b) := by
  intro b c
  rw [associator_naturality_right_assoc, ← whiskerLeft_comp_assoc, d b c,
    whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc, e b c,
    ← Category.assoc (S ◁ _ ◁ θ b) (swap _ _ _), swap_last]
  simp only [Category.assoc, whiskerLeft_comp]
  rw [← Category.assoc (S ◁ swap _ _ _) (swap _ _ _), ← Category.assoc, swap_tensor]
  simp only [Category.assoc]

def unitMap : 𝟙_ V ⟶ NatObj h F F :=
  lift h F F _ (unit_natural h F)

def composeMap : NatObj h G H ⊗ NatObj h F G ⟶ NatObj h F H :=
  lift h F H _ (comp_natural h F G H (component_natural h G H) (component_natural h F G))

lemma unit_eval (b : A) :
    unitMap h F ▷ _ ≫ component h F F b = (λ_ _).hom :=
  lift_eval h F F _ (unit_natural h F) b

lemma compose_eval (b : A) :
    composeMap h F G H ▷ _ ≫ component h F H b =
      (α_ _ _ _).hom ≫ _ ◁ component h F G b ≫ component h G H b :=
  lift_eval h F H _ (comp_natural h F G H (component_natural h G H)
    (component_natural h F G)) b

@[instance_reducible] def enrichment : VCategory V (VFunctor V A V) where
  Hom F G := NatObj h F G
  id F := unitMap h F
  comp F G H := composeMap h F G H
  left_unit F G := by
    apply hom_ext h F G
    intro b
    simp only [comp_whiskerRight, Category.assoc, compose_eval, id_whiskerRight, Category.id_comp]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, unit_eval,
      leftUnitor_naturality]
    simp
  right_unit F G := by
    apply hom_ext h F G
    intro b
    simp only [comp_whiskerRight, Category.assoc, compose_eval, id_whiskerRight, Category.id_comp]
    rw [associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, unit_eval, triangle_assoc]
    simp
  assoc F G H K := by
    apply hom_ext h F K
    intro b
    simp only [comp_whiskerRight, Category.assoc, compose_eval]
    rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, compose_eval,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc, compose_eval]
    simp

theorem functorCategory : Specs.JointFoundations.FND08.EnrichedEnd.functorCategory := by
  intro V _ _ _ _ A P Q h _ _
  exact ⟨enrichment (A := A) h, fun F => unitMap h F, fun F G H => composeMap h F G H,
    rfl, HEq.rfl, HEq.rfl, fun F => unit_eval h F, fun F G H => compose_eval h F G H⟩

end JointFoundations.FND08.EnrichedEnd

namespace JointFoundations.FND08.EnrichedEnd

/-- Specialization to the self-enrichment constructed in D01-01. -/
@[instance_reducible] def closedFunctorCategory (V : Type u) [Category.{v} V]
    [MonoidalCategory V] [SymmetricCategory V] [MonoidalClosed V]
    (A : Type w) [VCategory V A] [HasLimitsOfSize.{w,w} V] :
    letI := closedEnrichment V
    VCategory V (VFunctor V A V) := by
  letI := closedEnrichment V
  letI := hasLimitsOfSizeShrink.{0,0} V
  exact enrichment (A := A) (Q := closedEnrichment V) rfl

end JointFoundations.FND08.EnrichedEnd
