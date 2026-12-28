import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.EnrichedEnd

open CategoryTheory MonoidalCategory Limits
open Specs.JointFoundations.FND08.EnrichedEnd
noncomputable section
namespace Specs.JointFoundations.FND08.Yoneda
universe v u w
variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] {A : Type w} [Q : VCategory V V]
  (h : Q.Hom = InternalHom) [HasProducts.{w} V] [HasEqualizers V]

/-- Includes the enriched embedding of the opposite by covariant representables.
The object equalities just transport from the chosen representable's object field. -/
def conclusion (P : VCategory V A) : Prop :=
  letI := P
  ∃ (R : A → VFunctor V A V) (e : ∀ a b, P.Hom a b = (R a).obj b)
    (E : VCategory V (VFunctor V A V))
    (i : ∀ F : VFunctor V A V, 𝟙_ V ⟶ NatObj h F F)
    (m : ∀ F G H : VFunctor V A V, NatObj h G H ⊗ NatObj h F G ⟶ NatObj h F H)
    (y : ∀ a (G : VFunctor V A V), NatObj h (R a) G ≅ G.obj a),
    (∀ a b c, _ ◁ eqToHom (e a b) ≫ act h (R a) b c =
      P.comp a b c ≫ eqToHom (e a c)) ∧
    E.Hom = (fun F G => NatObj h F G) ∧ HEq E.id i ∧ HEq E.comp m ∧
    (∀ F b, i F ▷ _ ≫ component h F F b = (λ_ _).hom) ∧
    (∀ F G H b, m F G H ▷ _ ≫ component h F H b =
      (α_ _ _ _).hom ≫ _ ◁ component h F G b ≫ component h G H b) ∧
    (∀ a G, (y a G).hom = (ρ_ _).inv ≫ _ ◁ (P.id a ≫ eqToHom (e a a)) ≫
      component h (R a) G a) ∧
    (∀ a G (T : V) (t : T ⟶ G.obj a) b,
      (t ≫ (y a G).inv) ▷ _ ≫ _ ◁ eqToHom (e a b) ≫ component h (R a) G b =
        t ▷ _ ≫ (β_ _ _).hom ≫ act h G a b) ∧
    (∀ a G H, m (R a) G H ≫ (y a H).hom =
      _ ◁ (y a G).hom ≫ component h G H a) ∧
    let j := fun a b => eqToHom (e a b) ≫ (y b (R a)).inv
    (∀ a b G, _ ◁ j a b ≫ m (R b) (R a) G ≫ (y b G).hom =
      (y a G).hom ▷ _ ≫ (β_ _ _).hom ≫ act h G a b) ∧
    (∀ a b, IsIso (j a b)) ∧
    (∀ a, P.id a ≫ j a a = i (R a)) ∧
    (∀ a b c, (β_ _ _).hom ≫ P.comp a b c ≫ j a c =
      (j a b ⊗ₘ j b c) ≫ m (R c) (R b) (R a))

@[instance_reducible] def opposite (P : VCategory V A) : VCategory V A where
  Hom a b := P.Hom b a
  id := P.id
  comp a b c := (β_ _ _).hom ≫ P.comp c b a
  left_unit a b := (toEnriched V A P).id_comp b a
  right_unit a b := (toEnriched V A P).comp_id b a
  assoc a b c d := (toEnriched V A P).assoc d c b a

def enrichedYoneda : Prop :=
  ∀ (V : Type u) [Category.{v} V] [MonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V],
    ∃ (Q : VCategory V V) (h : Q.Hom = InternalHom),
      HEq Q.id (@selfUnit V _ _ _ _) ∧ HEq Q.comp (@selfComp V _ _ _ _) ∧
      ∀ (A : Type w) (P : VCategory V A) [HasProducts.{w} V] [HasEqualizers V],
        conclusion h P ∧ conclusion h (opposite P) ∧ opposite (opposite P) = P

end Specs.JointFoundations.FND08.Yoneda
