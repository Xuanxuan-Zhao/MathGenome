import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.MAContinuum

universe w
open JointFoundations.FND02.Core JointFoundations.FND02.Core.Forcing
open JointFoundations.FND02.Core.Names JointFoundations.FND02.Core.ForcingSyntax
namespace Specs.JointFoundations.FND02.MAViewZF

def extension_type : Prop :=
  ∀ {A Y : Type w} [Nonempty A] [Countable A] [Nonempty Y]
    (E : A → A → Prop) (J : Y → Y → Prop) C N o l k, MACodes.Ground E C N o l k →
  ∀ U V t, isPreorder E U V → greatest E U V t → ccc E U V →
  ∀ (G : Set A) (v j : A → Y), genericOver E U V G →
  (∀ y, ∃ x, isName E U x ∧ v x = y) →
  (∀ x, isName E U x → ∀ y, J y (v x) ↔ ∃ p ∈ G, ∃ z, graphValue E x z p ∧ v z = y) →
  (∀ {α : Type} {n : ℕ} (a : α → A) (b : Fin n → A),
    (∀ i, isName E U (a i)) → (∀ i, isName E U (b i)) → ∀ φ : Tree α n,
    ForcingSyntax.truth J (v ∘ a) φ (v ∘ b) ↔
      ∃ p ∈ G, forces E C U V Set.univ a φ b p) →
  Function.Injective j → (∀ x y, J y (j x) ↔ ∃ z, E z x ∧ j z = y) →
  (∀ x a, check E N t x a → v a = j x) → modelsZF J

end Specs.JointFoundations.FND02.MAViewZF
