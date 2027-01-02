import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Hierarchy

namespace PC2D1.FND05.BoundedMatrix.Expected
open PC2D1.FND04.Arithmetic PC2D1.FND04.PairData Hierarchy

/-- A single existential block describes arbitrary outputs, in particular
the accepting and rejecting outputs 1 and 0. -/
def computation : Prop :=
  ∀ X : Set ℕ, arithSigma 1 X {v : Fin 3 → ℕ | v 2 ∈ Oracle.phi (v 0) X (v 1)}

def boundedDecision : Prop :=
  ∀ (X : Set ℕ) (k : ℕ) (A : Set (Fin k → ℕ)) (a : Fm [1]),
    Bounded a → defines X a A →
    ∃ D, Oracle.turingLE D X ∧ ∀ x, x ∈ A ↔ tupleT (List.ofFn x) ∈ D

def agreement : Prop :=
  ∀ (b : Bool) (n : ℕ) (X : Set ℕ) {k : ℕ} (A : Set (Fin k → ℕ)),
    alternating b n X A ↔ arithmetic b n X A

def finiteLevels : Prop :=
  ∀ (X : Set ℕ) {k : ℕ} (A : Set (Fin k → ℕ)),
    (∃ a : Fm [1], defines X a A) ↔ ∃ n, sigma n X A ∨ pi n X A

end PC2D1.FND05.BoundedMatrix.Expected
