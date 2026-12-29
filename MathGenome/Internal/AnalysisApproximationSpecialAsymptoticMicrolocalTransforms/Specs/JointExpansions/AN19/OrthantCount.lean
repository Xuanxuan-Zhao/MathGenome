import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Filter MeasureTheory
open scoped Topology Real

noncomputable section
namespace JointExpansions.AN19

/-- Enumerate the positive orthant by shifting each natural index for Dirichlet. -/
def cubeFrequency {n : ℕ} (dirichlet : Bool) (d : ℝ) (k : Fin n → ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => d * ((k i : ℝ) + if dirichlet then 1 else 0)

def cubeModes (n : ℕ) (dirichlet inclusive : Bool) (d v E : ℝ) : Set (Fin n → ℕ) :=
  {k | let ev := v + ‖cubeFrequency dirichlet d k‖ ^ 2
       if inclusive then ev ≤ E else ev < E}

def unitBallVolume (n : ℕ) : ℝ :=
  volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

def orthantCountSpec : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (ℓ : ℝ), 0 < ℓ → ∀ (E v : ℝ) (dirichlet inclusive : Bool),
    Tendsto (fun h : ℝ => (2 * π * h)^n *
      ((cubeModes n dirichlet inclusive (π * h / ℓ) v E).ncard : ℝ))
      (𝓝[>] 0) (𝓝 (ℓ^n * unitBallVolume n * Real.sqrt (max (E - v) 0)^n))

end JointExpansions.AN19
