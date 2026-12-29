import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C04_03
import MathGenome.Internal.LinearPDE.P201Specs.Elliptic.HalfSpaceLift
import Mathlib.Topology.ContinuousMap.Bounded.Normed

noncomputable section
open MeasureTheory Filter P201 P201Specs.Elliptic.HalfSpaceLift
open scoped Topology
namespace FourVolumes.EQ01.HalfSpace.Spec

/-- The boundary has dimension m, the ambient space dimension m + 1. -/
def density {m : ℕ} (p : Space (m + 1)) (y : Space m) : ℝ :=
  2 * height p / (omega (m + 1) *
    (‖horizontal p - y‖ ^ 2 + height p ^ 2) ^ (((m : ℝ) + 1) / 2))

def extension {m : ℕ} (g : Space m → ℝ) (p : Space (m + 1)) : ℝ :=
  ∫ y, density p y * g y

def reflection : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ (x : Space m) (h : ℝ), 0 < h → ∀ y : Space m,
    let G := fun t : ℝ => fundamentalKernel (m+1) (point y t - point x h) -
      fundamentalKernel (m+1) (point y t - point x (-h))
    G 0 = 0 ∧ HasDerivAt G (density (point x h) y) 0

def mass : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ p ∈ openHalfSpace m,
    (∀ y, 0 < density p y) ∧ Integrable (density p) volume ∧ (∫ y, density p y) = 1

def dirichlet : Prop :=
  ∀ {m : ℕ}, 1 ≤ m → ∀ g : BoundedContinuousFunction (Space m) ℝ,
    (∀ p ∈ openHalfSpace m, Integrable (fun y => density p y * g y) volume ∧
      ‖extension g p‖ ≤ ‖g‖) ∧
    ContDiffOn ℝ 2 (extension g) (openHalfSpace m) ∧
    (∀ p ∈ openHalfSpace m, laplacian (extension g) p = 0) ∧
    ∀ a : Space m, Tendsto (extension g) (𝓝[openHalfSpace m] (point a 0)) (𝓝 (g a))

end FourVolumes.EQ01.HalfSpace.Spec
