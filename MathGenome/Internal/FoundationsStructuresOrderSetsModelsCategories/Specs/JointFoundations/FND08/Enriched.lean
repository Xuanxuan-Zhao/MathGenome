import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.Monoidal
import Mathlib.CategoryTheory.Enriched.Opposite

/-! FND08-D01-01. The later arrow occupies the first tensor factor.
Reindexing by opposite objects lets us use Mathlib's braided opposite
for the change of convention without reversing the source and target. -/
open CategoryTheory MonoidalCategory Opposite
noncomputable section
namespace Specs.JointFoundations.FND08
universe v u w t

variable (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]

def VCategoryType := ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
  (_ : Type w), Type (max u v w)

class VCategory (A : Type w) where
  Hom : A → A → V
  id (a : A) : 𝟙_ V ⟶ Hom a a
  comp (a b c : A) : Hom b c ⊗ Hom a b ⟶ Hom a c
  left_unit (a b : A) : (λ_ (Hom a b)).inv ≫ id b ▷ _ ≫ comp a b b = 𝟙 _
  right_unit (a b : A) : (ρ_ (Hom a b)).inv ≫ _ ◁ id a ≫ comp a a b = 𝟙 _
  assoc (a b c d : A) : (α_ _ _ _).inv ≫ comp b c d ▷ _ ≫ comp a b d =
    _ ◁ comp a b c ≫ comp a c d

def VFunctorType := ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
  (A : Type w) [VCategory V A] (B : Type t) [VCategory V B],
  Type (max w t v)

structure VFunctor (A : Type w) [P : VCategory V A] (B : Type t) [Q : VCategory V B] where
  obj : A → B
  map (a b : A) : P.Hom a b ⟶ Q.Hom (obj a) (obj b)
  map_id (a : A) : P.id a ≫ map a a = Q.id (obj a)
  map_comp (a b c : A) : P.comp a b c ≫ map a c =
    (map b c ⊗ₘ map a b) ≫ Q.comp (obj a) (obj b) (obj c)

abbrev VCategoryValue (A : Type w) := VCategory V A
abbrev VFunctorValue (A : Type w) [VCategory V A] (B : Type t) [VCategory V B] :=
  VFunctor V A B

def ofEnrichedType := ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
  [SymmetricCategory V] (A : Type w), EnrichedCategory V A → VCategory V A

@[instance_reducible] def ofEnriched (A : Type w) (E : EnrichedCategory V A) : VCategory V A where
  Hom := E.Hom
  id := E.id
  comp a b c := (β_ _ _).hom ≫ E.comp a b c
  left_unit a b := (EnrichedCategory.opposite V A).id_comp (op b) (op a)
  right_unit a b := (EnrichedCategory.opposite V A).comp_id (op b) (op a)
  assoc a b c d := (EnrichedCategory.opposite V A).assoc (op d) (op c) (op b) (op a)

def toEnrichedType := ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V]
  [SymmetricCategory V] (A : Type w), VCategory V A → EnrichedCategory V A

@[instance_reducible] def toEnriched (A : Type w) (P : VCategory V A) : EnrichedCategory V A :=
  letI : EnrichedCategory V Aᵒᵖ := {
    Hom := fun b a => P.Hom a.unop b.unop
    id := fun a => P.id a.unop
    comp := fun c b a => P.comp a.unop b.unop c.unop
    id_comp := fun b a => P.left_unit a.unop b.unop
    comp_id := fun b a => P.right_unit a.unop b.unop
    assoc := fun d c b a => P.assoc a.unop b.unop c.unop d.unop }
  let R := EnrichedCategory.opposite V Aᵒᵖ
  { Hom := P.Hom
    id := P.id
    comp := fun a b c => (β_ _ _).hom ≫ P.comp a b c
    id_comp := fun a b => R.id_comp (op (op a)) (op (op b))
    comp_id := fun a b => R.comp_id (op (op a)) (op (op b))
    assoc := fun a b c d => R.assoc (op (op a)) (op (op b)) (op (op c)) (op (op d)) }

def enrichedRoundTrips : Prop :=
  ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V] (A : Type w),
    Function.LeftInverse (toEnriched V A) (ofEnriched V A) ∧
    Function.LeftInverse (ofEnriched V A) (toEnriched V A)

def enrichedFunctorBridge : Prop :=
  ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
    (A : Type w) [P : VCategory V A] (B : Type t) [Q : VCategory V B],
    letI := toEnriched V A P
    letI := toEnriched V B Q
    ∃ e : VFunctor V A B ≃ EnrichedFunctor V A B,
      ∀ F, (e F).obj = F.obj ∧ HEq (e F).map F.map

end Specs.JointFoundations.FND08
