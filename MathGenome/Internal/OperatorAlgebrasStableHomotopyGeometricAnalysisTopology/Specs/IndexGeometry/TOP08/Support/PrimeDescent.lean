import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Residue
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Signature

namespace IndexGeometry.TOP08.Witt
universe u

/-- Signed lengths with all prime factors strictly below n. -/
def Smooth (n : ℕ) (a : Line ℚ) : Prop :=
  ∃ z : ℤ, a.val = z ∧ ∀ q : ℕ, q.Prime → q ∣ z.natAbs → q < n

/-- Signs already include inverses, so finite sums suffice. -/
def Below (n : ℕ) (l : List (Line ℚ)) : Prop :=
  ∃ m, Stable l m ∧ ∀ a ∈ m, Smooth n a

def ZeroAt (p : ℕ) [Fact p.Prime] (l : List (Line ℚ)) : Prop :=
  if p = 2 then detParity l = 0 else
    ∀ r, ReducedUnits p r → Stable (residue p r l) []

def PrimeDescentSpec : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (l : List (Line ℚ)), Below (p+1) l →
    (ZeroAt p l ↔ Below p l)

def UnimodularZeroSpec : Prop :=
  ∀ {L : Type u} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    (B : LinearMap.BilinForm ℤ L), B.IsSymm → Function.Bijective B →
    integralSignature B = 0 → ∃ l, Diag (B.baseChange ℚ) ⊤ l ∧ Stable l []

end IndexGeometry.TOP08.Witt
