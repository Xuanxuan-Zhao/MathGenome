import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LazardRing
import Mathlib.Data.Nat.Choose.Lucas

namespace IndexGeometry.TOP05.Lazard
universe u

/-- The polynomial is the formal sum of c k times U^k V^(n-k) for 0 < k < n.
Pure terms vanish by construction. Only interior indices are read.
The second equation compares U^a V^(b-a) W^(n-b) for 0 < a < b < n.
At a zero exponent the normalized cocycle identity is automatic. -/
def IsCocycle {A : Type u} [AddCommGroup A] (n : ℕ) (c : ℕ → A) : Prop :=
  (∀ k, 0 < k → k < n → c k = c (n-k)) ∧
  ∀ a b, 0 < a → a < b → b < n →
    b.choose a • c b = (n-a).choose (b-a) • c a

def gcdChooseType : Prop :=
  ∀ i : ℕ, 0 < i → (Finset.Icc 1 i).gcd (Nat.choose (i+1)) = d i

def cocycleType : Prop :=
  ∀ {A : Type u} [AddCommGroup A] (i : ℕ), 0 < i → ∀ c : ℕ → A,
    IsCocycle (i+1) c ↔
      ∃! x : A, ∀ k, 0 < k → k < i+1 → c k = ((i+1).choose k / d i) • x

end IndexGeometry.TOP05.Lazard
