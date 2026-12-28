import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Stability

open FirstOrder FirstOrder.Language Cardinal
universe u v w
namespace Specs.JointFoundations.FND03

-- Each t in D specifies one conjunction of literals indexed by S.
def finiteTests_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)), ¬ HasOrderProperty_value T φ →
    ∀ (M : Theory.ModelType.{u,v,w} T) (P : Set (Fin n → (Set.univ : Set M))),
      P ∈ localTypes_value φ Set.univ →
      ∃ (S : Finset (Fin m → M)) (D : Finset (Finset (Fin m → M))),
        ∀ b, b ∈ P ↔ ∃ t ∈ D, ∀ a ∈ S,
          a ∈ t ↔ φ.Realize (Sum.elim a (fun i => (b i).val))

def card_localTypes_univ_type : Prop :=
  ∀ {L : Language.{u,v}} {T : L.Theory} {m n : ℕ}
    (φ : L.Formula (Fin m ⊕ Fin n)), ¬ HasOrderProperty_value T φ →
    ∀ (M : Theory.ModelType.{u,v,w} T) (κ : Cardinal.{w}),
      ℵ₀ ≤ κ → #M ≤ κ → #(localTypes_value φ (Set.univ : Set M)) ≤ κ

end Specs.JointFoundations.FND03
