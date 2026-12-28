import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.Mixing

universe w u
open JointFoundations.FND02 JointFoundations.FND02.Core
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Atomic JointFoundations.FND02.Core.ForcingSyntax
namespace JointFoundations.FND02.Core.MANameViews
variable {A F : Type w} [Nonempty A]

/-- A valuation into the extension, with the truth lemma and the valuation clause. -/
structure View (E : A → A → Prop) (C : Atomic.Codes) (P R : A)
    (G : Set A) (D : F → F → Prop) (v : A → F) : Prop where
  gen : genericOver E P R G
  onto : ∀ y, ∃ x, isName E P x ∧ v x = y
  eval : ∀ x, isName E P x → ∀ y, D y (v x) ↔
    ∃ p ∈ G, ∃ z, graphValue E x z p ∧ v z = y
  sound : ∀ {α : Type} {n} (a : α → A) (b : Fin n → A),
    (∀ i, isName E P (a i)) → (∀ i, isName E P (b i)) → ∀ φ : Tree α n,
    ForcingSyntax.truth D (v ∘ a) φ (v ∘ b) ↔
      ∃ p ∈ G, forces E C P R Set.univ a φ b p

end JointFoundations.FND02.Core.MANameViews

namespace Specs.JointFoundations.FND02.MANameViews

def through_type : Prop :=
  ∀ {A : Type w} [Nonempty A] [Countable A] (E : A → A → Prop),
    modelsZF E → satisfies E choiceAx default →
    ∀ (C : Atomic.Codes) (P R p : A), isPreorder E P R → greatest E P R p →
      Mixing.valid E C P R → ∀ a, E a P →
        ∃ (G : Set A) (Y : Type w) (J : Y → Y → Prop) (v : A → Y),
          a ∈ G ∧ MANameViews.View E C P R G J v

end Specs.JointFoundations.FND02.MANameViews
