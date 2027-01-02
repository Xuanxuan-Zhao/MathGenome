import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Hierarchy
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RelativeEnumeration

namespace PC2D1.FND05.C03_06
open Enumeration Hierarchy

def COF : Set ℕ := {e | (W e)ᶜ.Finite}

namespace Spec

def movingHoles : Prop :=
  ∀ {k : ℕ} (A : Set (Fin k → ℕ)), sigma 3 ∅ A →
    ∃ f : (Fin k → ℕ) → ℕ, Computable f ∧
      ∃ g : (Fin k → ℕ) → ℕ → ℕ, Computable₂ g ∧ ∀ x,
        Enumerates (g x) (W (f x)) ∧
        (x ∈ A → (W (f x))ᶜ.Finite) ∧ (x ∉ A → (W (f x))ᶜ.Infinite)

def complete : Prop :=
  sigma 3 ∅ (unary COF) ∧ ∀ A, sigma 3 ∅ (unary A) → ManyOne A COF

end Spec
end PC2D1.FND05.C03_06
