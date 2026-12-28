import Mathlib.Topology.ContinuousMap.Compact

noncomputable section
namespace FourVolumeAnalysis.AN17

universe u v
variable {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X]

/-- Continuous extensions of the prescribed map on B. The subtype inherits
the uniform metric when K is compact. B is supplied by each application. -/
abbrev FixedBoundary (B : Set K) (g : C(↥B, X)) :=
  {γ : C(K, X) // ∀ b : B, γ b = g b}

variable {B : Set K} {g : C(↥B, X)}

/-- Maximum energy on a compact nonempty domain for continuous J. -/
def maxEnergy (J : X → ℝ) (γ : FixedBoundary B g) : ℝ :=
  ⨆ q : K, J (γ.val q)

/-- Minimax level for a nonempty extension class. A prescribed value at
any boundary point bounds all maxima from below. -/
def minimaxLevel (J : X → ℝ) (B : Set K) (g : C(↥B, X)) : ℝ :=
  ⨅ γ : FixedBoundary B g, maxEnergy J γ

namespace MinimaxSpec

def classType := ∀ {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X]
  (B : Set K), C(↥B, X) → Type (max u v)

def maximumType := ∀ {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X]
  {B : Set K} {g : C(↥B, X)}, (X → ℝ) → FixedBoundary B g → ℝ

def levelType := ∀ {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X],
  (X → ℝ) → (B : Set K) → C(↥B, X) → ℝ

def uniformDistance : Prop :=
  ∀ {K : Type u} {X : Type v} [MetricSpace K] [MetricSpace X] [CompactSpace K]
    {B : Set K} {g : C(↥B, X)} (γ η : FixedBoundary B g),
    dist γ η = ⨆ q : K, dist (γ.val q) (η.val q)

end MinimaxSpec
end FourVolumeAnalysis.AN17
