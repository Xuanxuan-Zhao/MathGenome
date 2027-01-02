import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuSemantics
import Mathlib.Data.Set.Card
import Mathlib.Order.Iterate

namespace PC2D1.FND04.Mu.Expected

universe u

/-- Every strict change has index below the number of states. -/
def finite_iteration : Prop :=
  ∀ (W : Type u) [Finite W] (F : Set W →o Set W) (k : ℕ), Nat.card W ≤ k →
    F^[k] ∅ = F.lfp ∧ F^[k] Set.univ = F.gfp

def binder_iteration : Prop :=
  ∀ (M : Modal.Model.{u}) [Finite M.W] (A : Formula) (ρ : Env M) (x : Var)
    (k : ℕ), Nat.card M.W ≤ k →
    let F := fun S => den M A (update M ρ x S)
    F^[k] ∅ = den M (.mu x A) ρ ∧ F^[k] Set.univ = den M (.nu x A) ρ

def lfp_union : Prop :=
  ∀ (W : Type u) (F : Set W →o Set W),
    (∀ C : ℕ → Set W, Monotone C → F (⋃ i, C i) = ⋃ i, F (C i)) →
    F.lfp = ⋃ i : ℕ, F^[i] ∅

def mu_union : Prop :=
  ∀ (M : Modal.Model.{u}) (A : Formula) (ρ : Env M) (x : Var),
    let F := fun S => den M A (update M ρ x S)
    (∀ C : ℕ → Set M.W, Monotone C → F (⋃ i, C i) = ⋃ i, F (C i)) →
    den M (.mu x A) ρ = ⋃ i : ℕ, F^[i] ∅

end PC2D1.FND04.Mu.Expected
