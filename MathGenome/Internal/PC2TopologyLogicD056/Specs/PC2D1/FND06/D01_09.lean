import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.ProjectiveGames
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.WoodinSize

universe u
namespace PC2D1.FND06.D01_09
open JointFoundations.FND02.Core ProjectiveGames InternalPlays.Meaning

def Chain {M : Type u} (E : M → M → Prop) {n : ℕ} (δ : Fin n → M) :=
  (∀ i, Woodin.IsWoodin E (δ i)) ∧ ∀ i j, i < j → E (δ i) (δ j)

def Level {M : Type u} (E : M → M → Prop) (w R : M) (l : ℕ) :=
  ∀ t A, fullTree E w w t →
    pi E w R l (streams E R) A ∨ sigma E w R l (streams E R) A →
    determined E w w t A

def Expected.finitePD : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (w R : M), Context E w R →
    ∀ n : ℕ, 1 ≤ n → ∀ δ : Fin n → M, Chain E δ →
      ∀ κ, measurableCardinal E κ → (∀ i, E (δ i) κ) → Level E w R (n+1)

def Expected.infinitePD : Prop :=
  ∀ {M : Type u} [Nonempty M] (E : M → M → Prop) (w R : M), Context E w R →
    (∀ n : ℕ, ∃ δ : Fin n → M, Chain E δ) → ∀ l : ℕ, Level E w R (l+1)
end PC2D1.FND06.D01_09
