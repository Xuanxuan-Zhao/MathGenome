import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Enriched

open CategoryTheory MonoidalCategory
noncomputable section
namespace Specs.JointFoundations.FND08
universe v u w t r

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  (A : Type w) [P : VCategory V A] (B : Type t) [Q : VCategory V B]
  (C : Type r) [R : VCategory V C]

/-- Keep the object type, using maps out of the tensor unit as arrows. -/
abbrev underlying : Category.{v} A :=
  letI := toEnriched V A P
  inferInstanceAs (Category (ForgetEnrichment V A))

def underlyingLaws : Prop :=
  ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
    (A : Type w) [P : VCategory V A],
    letI := underlying V A
    (∀ a : A, 𝟙 a = P.id a) ∧
    ∀ (a b c : A) (f : 𝟙_ V ⟶ P.Hom a b) (g : 𝟙_ V ⟶ P.Hom b c),
      (show a ⟶ b from f) ≫ (show b ⟶ c from g) =
        (λ_ (𝟙_ V)).inv ≫ (g ⊗ₘ f) ≫ P.comp a b c

def vIdentity : VFunctor V A A where
  obj := id
  map _ _ := 𝟙 _
  map_id := by simp
  map_comp := by simp

variable {A B C}

def vComposite (F : VFunctor V A B) (G : VFunctor V B C) : VFunctor V A C where
  obj a := G.obj (F.obj a)
  map a b := F.map a b ≫ G.map _ _
  map_id := by intro a; rw [← Category.assoc, F.map_id, G.map_id]
  map_comp := by
    intro a b c
    rw [← Category.assoc, F.map_comp, Category.assoc, G.map_comp,
      ← Category.assoc, tensorHom_comp_tensorHom]

/-- The ordinary functor is specified on objects and on every global element. -/
def ActsOnElements (F : VFunctor V A B) :
    letI := underlying V A
    letI := underlying V B
    (A ⥤ B) → Prop :=
  letI := underlying V A
  letI := underlying V B
  fun H => H.obj = F.obj ∧ ∀ (a b : A) (f : 𝟙_ V ⟶ P.Hom a b),
    HEq (H.map (show a ⟶ b from f)) (f ≫ F.map a b)

def underlyingFunctors : Prop :=
  ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
    (A : Type w) [VCategory V A] (B : Type t) [VCategory V B]
    (C : Type r) [VCategory V C],
    letI := underlying V A
    letI := underlying V B
    letI := underlying V C
    ActsOnElements V (vIdentity V A) (𝟭 A) ∧
    (∀ F : VFunctor V A B, ∃! H, ActsOnElements V F H) ∧
    ∀ (F : VFunctor V A B) (G : VFunctor V B C) (H : A ⥤ B) (K : B ⥤ C),
      ActsOnElements V F H → ActsOnElements V G K →
      ActsOnElements V (vComposite V F G) (H ⋙ K)

abbrev setCategory (A : Type w) (P : VCategory (Type v) A) : Category.{v} A :=
  letI := toEnriched (Type v) A P
  categoryOfEnrichedCategoryType A

def cartesianRecovery : Prop :=
  (∀ A : Type w, Function.Bijective (setCategory.{v,w} A)) ∧
  ∀ (A : Type w) [P : VCategory (Type v) A] (B : Type t) [Q : VCategory (Type v) B],
    letI := setCategory A P
    letI := setCategory B Q
    (∀ a b : A, Function.Bijective
      (fun f : 𝟙_ (Type v) ⟶ P.Hom a b => f PUnit.unit)) ∧
    (∀ a : A, 𝟙 a = P.id a PUnit.unit) ∧
    (∀ (a b c : A) (f : a ⟶ b) (g : b ⟶ c), f ≫ g = P.comp a b c (g,f)) ∧
    ∃ e : VFunctor (Type v) A B ≃ (A ⥤ B),
      ∀ F, (e F).obj = F.obj ∧ ∀ (a b : A) (f : a ⟶ b), HEq ((e F).map f) (F.map a b f)

variable {V} [MonoidalClosed V]

abbrev rightEval (X Y : V) : InternalHom X Y ⊗ X ⟶ Y :=
  (RightTensorAdjunction X).counit.app Y

def selfUnit (X : V) : 𝟙_ V ⟶ InternalHom X X :=
  RightTensorHomEquiv _ X X (λ_ X).hom

def selfComp (X Y Z : V) : InternalHom Y Z ⊗ InternalHom X Y ⟶ InternalHom X Z :=
  RightTensorHomEquiv _ X Z ((α_ _ _ _).hom ≫ _ ◁ rightEval X Y ≫ rightEval Y Z)

def selfEnrichment : Prop :=
  ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V] [MonoidalClosed V],
    ∃ E : VCategory V V, E.Hom = InternalHom ∧ HEq E.id (@selfUnit V _ _ _ _) ∧
      HEq E.comp (@selfComp V _ _ _ _)

end Specs.JointFoundations.FND08
