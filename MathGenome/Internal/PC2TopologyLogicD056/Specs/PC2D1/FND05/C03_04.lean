import Mathlib.Computability.Partrec
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle

namespace PC2D1.FND05.C03_04
open Oracle FND04.PairData
noncomputable section

def computesTwo (d : ℕ) (X : Set ℕ) (g : ℕ → ℕ → ℕ) : Prop :=
  ∀ x s, g x s ∈ phi d X (pairT x s)

def converges (g : ℕ → ℕ → ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ x, ∃ N, ∀ s ≥ N, g x s = f x

def approx (X : Set ℕ) (s : ℕ) : Set ℕ :=
  {i | i ≤ s ∧ (phiStage i X i s).isSome = true}

def trial (e : ℕ) (X : Set ℕ) (x s : ℕ) : ℕ :=
  (phiStage e (approx X s) x s).getD 0

def Expected.limitLemma : Prop :=
  (∀ X f, functionReducible f (jump X) ↔
    ∃ g, (∃ d, computesTwo d X g) ∧ converges g f) ∧
  (∃ a : ℕ → ℕ, Computable a ∧ ∀ e X,
    computesTwo (a e) X (trial e X) ∧
    ∀ f, computes e (jump X) f → converges (trial e X) f) ∧
  (∃ b : ℕ → ℕ, Computable b ∧ ∀ d X g f,
    computesTwo d X g → converges g f → computes (b d) (jump X) f)

end
end PC2D1.FND05.C03_04
