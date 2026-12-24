import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef
import Mathlib.Topology.Instances.ENat

open Filter

namespace Specs.YeChenExp.CReturnPeriod

open CPuzzleDef Exp

/-- The first-return times are ordered on each available central prefix. -/
def firstReturnTime_mono_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {m n : ℕ}, PuzzleBoundary c Γ →
    m ≤ n → CentralPrefix c Γ n → firstReturnTime c Γ m ≤ firstReturnTime c Γ n

def firstReturnTime_bounded_iff_fixed_return_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ}, PuzzleBoundary c Γ → CentralOrbitAvoids c Γ →
    ((∃ B : ℕ, ∀ m, firstReturnTime c Γ m ≤ (B : ℕ∞)) ↔
      ∃ s : ℕ, 1 ≤ s ∧ ∀ m, a c s ∈ centralPiece c Γ m)

def fixed_return_iff_leastPeriod_bounded_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ}, PuzzleBoundary c Γ → CentralOrbitAvoids c Γ →
    ((∃ s : ℕ, 1 ≤ s ∧ ∀ m, a c s ∈ centralPiece c Γ m) ↔
      ∃ B : ℕ, ∀ n, 1 ≤ n → leastPeriod c Γ n ≤ B)

def firstReturnTime_tendsto_top_iff_leastPeriod_tendsto_atTop_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ}, PuzzleBoundary c Γ → CentralOrbitAvoids c Γ →
    (Tendsto (firstReturnTime c Γ) atTop (nhds (⊤ : ℕ∞)) ↔
      Tendsto (leastPeriod c Γ) atTop atTop)

end Specs.YeChenExp.CReturnPeriod
