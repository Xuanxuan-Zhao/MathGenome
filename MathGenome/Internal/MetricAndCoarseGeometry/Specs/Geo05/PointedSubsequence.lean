import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed
import Mathlib.Topology.MetricSpace.ProperSpace

namespace Specs.Geo05

universe u

/-- Uniform bounds on finite nets of the closed balls about the basepoints
give a convergent subsequence with a proper pointed metric limit. -/
def exists_proper_pointedApproxConverges_subsequence : Prop :=
  ∀ (X : ℕ → Type u) [∀ i, MetricSpace (X i)] [∀ i, ProperSpace (X i)]
    (o : ∀ i, X i),
    UniformLocalCovering X o →
    ∃ (φ : ℕ → ℕ) (Y : Type u) (_ : MetricSpace Y) (_ : ProperSpace Y) (p : Y),
      StrictMono φ ∧ PointedApproxConverges (fun n => X (φ n)) Y (fun n => o (φ n)) p

end Specs.Geo05
