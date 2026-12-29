import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Holo
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section
open scoped ENNReal
namespace FourVolumes.AN05

variable {n : ℕ}

/-- On nonempty compact subsets of D the supremum is attained. -/
def holomorphicHull (D K : Set (Cn n)) : Set (Cn n) :=
  {z | z ∈ D ∧ ∀ h : Cn n → ℂ, HolomorphicOn h D →
    ‖h z‖ ≤ sSup ((fun w => ‖h w‖) '' K)}

def IsHolomorphicallyConvex (D : Set (Cn n)) : Prop :=
  IsDomain D ∧ ∀ K : Set (Cn n), K ⊆ D → K.Nonempty → IsCompact K →
    IsCompact (holomorphicHull D K)

def IsDomainOfHolomorphy (D : Set (Cn n)) : Prop :=
  IsDomain D ∧ ∃ f : Cn n → ℂ, HolomorphicOn f D ∧
    ∀ (a : Cn n) (r : ℝ), 0 < r → (euclideanBall a r ∩ frontier D).Nonempty →
      ∀ z ∈ euclideanBall a r ∩ D, ∀ g : Cn n → ℂ, HolomorphicOn g (euclideanBall a r) →
        ¬ Set.EqOn f g (connectedComponentIn (euclideanBall a r ∩ D) z)

def supComplementDistance (D : Set (Cn n)) (z : Cn n) : ℝ≥0∞ :=
  Metric.infEDist z Dᶜ

namespace Expected
def holomorphicHullType := {n : ℕ} → Set (Cn n) → Set (Cn n) → Set (Cn n)
def domainPredicateType := {n : ℕ} → Set (Cn n) → Prop
def supComplementDistanceType := {n : ℕ} → Set (Cn n) → Cn n → ℝ≥0∞

def distanceUniv : Prop :=
  ∀ {n : ℕ} (z : Cn n), supComplementDistance Set.univ z = ∞

def hullRelativelyClosed : Prop :=
  ∀ {n : ℕ} {D K : Set (Cn n)}, IsDomain D → K ⊆ D → K.Nonempty → IsCompact K →
    IsClosed ((Subtype.val : D → Cn n) ⁻¹' holomorphicHull D K)

def hullCoordinateBound : Prop :=
  ∀ {n : ℕ} {D K : Set (Cn n)}, IsDomain D → K ⊆ D → K.Nonempty → IsCompact K →
    ∀ z ∈ holomorphicHull D K, ∀ j : Fin n, ‖z j‖ ≤ sSup ((fun w : Cn n => ‖w j‖) '' K)

def hullBounded : Prop :=
  ∀ {n : ℕ} {D K : Set (Cn n)}, IsDomain D → K ⊆ D → K.Nonempty → IsCompact K →
    Bornology.IsBounded (holomorphicHull D K)

def hullIdempotent : Prop :=
  ∀ {n : ℕ} {D K : Set (Cn n)}, IsDomain D → K ⊆ D → K.Nonempty → IsCompact K →
    IsCompact (holomorphicHull D K) →
    holomorphicHull D (holomorphicHull D K) = holomorphicHull D K
end Expected
end FourVolumes.AN05
