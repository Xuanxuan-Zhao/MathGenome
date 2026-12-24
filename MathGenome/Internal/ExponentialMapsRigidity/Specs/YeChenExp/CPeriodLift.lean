import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef

open Function Set

namespace Specs.YeChenExp.CPeriodLift

open CPuzzleDef Exp Geometry

/-- A least-period block covers the punctured target, and the next central
piece is the entire inverse of the next punctured target within the block. -/
def leastPeriod_block_cover_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {L d : ℕ}, PuzzleBoundary c Γ →
    1 ≤ d → d ≤ L → leastPeriod c Γ L = d →
    a c d ∈ centralPiece c Γ (L + 1 - d) →
    CentralPrefix c Γ (L + 1) ∧
    IsSimplyConnected (centralPiece c Γ L) ∧
    PlaneHolomorphicCover (centralPiece c Γ L) (centralPiece c Γ (L - d) \ {0})
      ((f c)^[d]) ∧
    centralPiece c Γ L ∩ ((f c)^[d]) ⁻¹' (centralPiece c Γ (L + 1 - d) \ {0}) =
      centralPiece c Γ (L + 1)

/-- Lifting the return at time `k * d` one block at a time gives a return
at time `d` into the central piece one level deeper. -/
def leastPeriod_return_lift_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n d s k : ℕ}, PuzzleBoundary c Γ →
    2 ≤ n → CentralPrefix c Γ (n - 1) →
    leastPeriod c Γ (n - 1) = d → leastPeriod c Γ n = s →
    d < s → d + s ≤ n → s = k * d → 2 ≤ k →
    (∀ j, 1 ≤ j → j < k → leastPeriod c Γ (n - 1 - j * d) = d) →
    a c d ∈ centralPiece c Γ (n - d)

end Specs.YeChenExp.CPeriodLift
