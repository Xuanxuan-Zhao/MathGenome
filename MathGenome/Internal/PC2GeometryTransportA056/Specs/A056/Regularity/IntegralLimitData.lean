import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedData

open Filter TopologicalSpace
open scoped ENNReal

namespace A056

/-- Hypotheses for the geometric closure induction in Theorem 6.9.
The compact set controls the whole sequence. The limit is separately
required to have compact support. -/
def IntegralLimitHypotheses {N : ℕ} {m : ℤ}
    (S : ℕ → Current (⊤ : Opens (E N)) m) (T : Current (⊤ : Opens (E N)) m) : Prop :=
  (∀ j, IsIntegralCurrent (S j)) ∧
  (∃ K : Set (E N), IsCompact K ∧ ∀ j, currentSupport (S j) ⊆ K) ∧
  (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ j,
    currentMass (S j) ≤ C ∧ currentMass (currentBoundary (S j)) ≤ C) ∧
  currentWeaklyConverges atTop S T ∧ IsNormalCurrent T ∧ IsCompact (currentSupport T)

/-- The induction assertion, including the zero spaces outside [0,N]. -/
def ClosureInDegree (N : ℕ) (m : ℤ) : Prop :=
  ∀ (S : ℕ → Current (⊤ : Opens (E N)) m) (T : Current (⊤ : Opens (E N)) m),
    IntegralLimitHypotheses S T → IsIntegralCurrent T

/-- After subtracting cones, both the approximants and the normal limit
are cycles. Integer rectifiability of the limit remains to be proved. -/
def CycleLimitData {N : ℕ} {m : ℤ}
    (S : ℕ → Current (⊤ : Opens (E N)) m) (T : Current (⊤ : Opens (E N)) m) : Prop :=
  IntegralLimitHypotheses S T ∧ (∀ j, currentBoundary (S j) = 0) ∧ currentBoundary T = 0

namespace IntegralLimitDataSpec

def IntegralLimitHypothesesType :=
  {N : ℕ} → {m : ℤ} → (ℕ → Current (⊤ : Opens (E N)) m) →
    Current (⊤ : Opens (E N)) m → Prop
def IntegralLimitHypothesesValue : IntegralLimitHypothesesType := @A056.IntegralLimitHypotheses

def ClosureInDegreeType := ℕ → ℤ → Prop
def ClosureInDegreeValue : ClosureInDegreeType := A056.ClosureInDegree

def CycleLimitDataType :=
  {N : ℕ} → {m : ℤ} → (ℕ → Current (⊤ : Opens (E N)) m) →
    Current (⊤ : Opens (E N)) m → Prop
def CycleLimitDataValue : CycleLimitDataType := @A056.CycleLimitData

end IntegralLimitDataSpec
end A056
