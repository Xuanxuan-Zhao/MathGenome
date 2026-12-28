import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Order.LiminfLimsup

open Filter Topology
open scoped RealInnerProductSpace

noncomputable section
namespace FourVolumeAnalysis.AN17

local notation "V" n:arg => EuclideanSpace ℝ (Fin n)

/-- Functions are represented by ambient maps, evaluated only on U. -/
def lowerSupportType : Type :=
  ∀ {n : ℕ} (U : Set (V n)), IsOpen U → (V n → EReal) → V n → Set (V n)

/-- Regular subgradients, with empty set at points outside the finite domain. -/
def regularSubdiff : lowerSupportType :=
  fun U _ f x =>
    {p | x ∈ U ∧ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      0 ≤ liminf (fun h => (f (x + h) - f x - (↑⟪p, h⟫ : EReal)) / (↑‖h‖ : EReal))
        (𝓝[{h | h ≠ 0 ∧ x + h ∈ U}] 0)}

/-- Regular membership enforces finiteness and domain membership along the sequence. -/
def limitingSubdiff : lowerSupportType :=
  fun U hU f x =>
    {p | x ∈ U ∧ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∃ a q : ℕ → _, (∀ j, q j ∈ regularSubdiff U hU f (a j)) ∧
        Tendsto a atTop (𝓝 x) ∧ Tendsto (fun j => f (a j)) atTop (𝓝 (f x)) ∧
        Tendsto q atTop (𝓝 p)}

def clarkeDerivativeType : Type :=
  ∀ {n : ℕ} (U : Set (V n)), IsOpen U → ∀ f : V n → ℝ,
    LocallyLipschitzOn U f → ∀ x : V n, x ∈ U → V n → ℝ

/-- Joint upper limit as the base point tends to x and the step tends to zero
from above. The base point may equal x. -/
def clarkeDerivative : clarkeDerivativeType :=
  fun U _ f _ x _ d =>
    limsup (fun z : _ × ℝ => (f (z.1 + z.2 • d) - f z.1) / z.2)
      (𝓝[{z | 0 < z.2 ∧ z.1 ∈ U ∧ z.1 + z.2 • d ∈ U}] (x, (0 : ℝ)))

def clarkeSubdiffType : Type :=
  ∀ {n : ℕ} (U : Set (V n)), IsOpen U → ∀ f : V n → ℝ,
    LocallyLipschitzOn U f → ∀ x : V n, x ∈ U → Set (V n)

/-- Intersection of the directional halfspaces. -/
def clarkeSubdiff : clarkeSubdiffType :=
  fun U hU f hf x hx => {p | ∀ d, ⟪p, d⟫ ≤ clarkeDerivative U hU f hf x hx d}

end FourVolumeAnalysis.AN17
