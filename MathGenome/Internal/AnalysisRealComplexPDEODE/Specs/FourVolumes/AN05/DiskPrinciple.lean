import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Hull
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.UnitInterval

open Metric Set
namespace FourVolumes.AN05.Expected

/-- The family is jointly continuous up to the circle. Only the interior
of each slice is required to be holomorphic. -/
def diskPrinciple : Prop :=
  ∀ {n : ℕ} {D K : Set (Cn n)} {F : unitInterval → ℂ → Cn n},
    IsHolomorphicallyConvex D → K ⊆ D → IsCompact K →
    Continuous (fun p : unitInterval × closedBall (0 : ℂ) 1 => F p.1 p.2) →
    (∀ t, DifferentiableOn ℂ (F t) (ball 0 1)) →
    (∀ t, MapsTo (F t) (sphere 0 1) K) →
    MapsTo (F 0) (closedBall 0 1) D →
    ∀ t, MapsTo (F t) (closedBall 0 1) (holomorphicHull D K)

end FourVolumes.AN05.Expected
