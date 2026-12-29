import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch06.HolomorphicDependence

open Metric Set D13Unified.Ch06.HolomorphicDependence D13Unified.Ch06.HolomorphicLimits

namespace JointExpansions.AN14

/-- Solutions remain in the prescribed neighborhood V, but uniqueness
compares with all local solutions in U. The parameter is fixed along each curve. -/
def SolvesOnDisk {n m : ℕ} (U V : Set (FieldPoint n m))
    (f : FieldPoint n m → State n) (q : ℂ × State n × State m) (r : ℝ) : Prop :=
  ∃ u : ℂ → State n, u q.1 = q.2.1 ∧
    (∀ z ∈ ball q.1 r, fieldPoint z (u z) q.2.2 ∈ U ∩ V ∧
      HasDerivAt u (f (fieldPoint z (u z) q.2.2)) z) ∧
    UniqueSolutionGerm U f q.1 q.2.1 q.2.2 u

end JointExpansions.AN14

open JointExpansions.AN14

namespace Specs.JointExpansions.AN14

def uniformExistenceType : Prop :=
  ∀ {n m : ℕ} {U : Set (FieldPoint n m)} {f : FieldPoint n m → State n},
    IsOpen U → CoordinateHolomorphicOn U f →
    ∀ {K : Set (ℂ × State n × State m)}, IsCompact K →
    (∀ q ∈ K, fieldPoint q.1 q.2.1 q.2.2 ∈ U) →
    ∀ {V : Set (FieldPoint n m)}, IsOpen V →
    (∀ q ∈ K, fieldPoint q.1 q.2.1 q.2.2 ∈ V) →
    ∃ r : ℝ, 0 < r ∧ ∃ N : Set (ℂ × State n × State m),
      IsOpen N ∧ K ⊆ N ∧ ∀ q ∈ N, SolvesOnDisk U V f q r

def localExistenceType : Prop :=
  ∀ {n m : ℕ} {U : Set (FieldPoint n m)} {f : FieldPoint n m → State n},
    IsOpen U → CoordinateHolomorphicOn U f →
    ∀ {η : ℂ} {ξ : State n} {p : State m}, fieldPoint η ξ p ∈ U →
    ∃ r : ℝ, 0 < r ∧ SolvesOnDisk U U f (η, ξ, p) r

end Specs.JointExpansions.AN14
