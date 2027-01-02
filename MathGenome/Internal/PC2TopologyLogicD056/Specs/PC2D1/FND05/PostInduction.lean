import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BlockClosure
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C03_02

namespace PC2D1.FND05.PostInduction.Expected
open Oracle Hierarchy

def lists : Prop := BlockClosure.Expected.closure

def sigmaEnumeration : Prop :=
  ∀ (X : Set ℕ) (n : ℕ), 0 < n → ∀ {k : ℕ} (A : Set (Fin k → ℕ)),
    sigma n X A ↔ enumerable (Enumeration.relationCode (fun x => x ∈ A)) (iterJump X (n-1))

def deltaDecision : Prop :=
  ∀ (X : Set ℕ) (n : ℕ), 0 < n → ∀ {k : ℕ} (A : Set (Fin k → ℕ)),
    delta n X A ↔ turingLE (Enumeration.relationCode (fun x => x ∈ A)) (iterJump X (n-1))

end PC2D1.FND05.PostInduction.Expected
