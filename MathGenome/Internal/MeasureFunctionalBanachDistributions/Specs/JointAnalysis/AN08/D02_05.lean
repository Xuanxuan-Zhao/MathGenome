import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.Slices
import Mathlib.Analysis.Convex.Topology

namespace Specs.JointAnalysis.AN08

universe u

def DentableIffBall : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] (S : Set X),
    S.Nonempty → Bornology.IsBounded S →
    (Dentable S ↔ ∀ ε : ℝ, 0 < ε → ∃ x ∈ S,
      x ∉ closedConvexHull ℝ (S \ Metric.ball x ε))

def DentableOfClosedConvex : Prop :=
  ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X],
    (∀ C : Set X, C.Nonempty → Bornology.IsBounded C → IsClosed C →
      Convex ℝ C → Dentable C) →
    ∀ S : Set X, S.Nonempty → Bornology.IsBounded S → Dentable S

end Specs.JointAnalysis.AN08
