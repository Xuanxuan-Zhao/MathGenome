import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.AnalyticBoundary
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnGreen

open Set Filter
open scoped Topology ENNReal

namespace YeChenII.BranchSpec

open DiskSpec (S SphereHolomorphicOn)
open CoverdefsSpec (IsUniformlyThick)
open BranchdefsSpec
open DegreeDefsSpec (localDegree)
open GreenSpec (HasSphereGreen sphereGreen sphereGreenExtended)

def analyticBordered_thick_type : Prop :=
  ∀ {V : Set S}, IsAnalyticBorderedDomain V → IsUniformlyThick ({V} : Set (Set S))

def analyticBordered_green_type : Prop :=
  ∀ {V : Set S}, IsAnalyticBorderedDomain V → ∀ a ∈ V,
    HasSphereGreen V a ∧ ∀ b ∈ frontier V, Tendsto (sphereGreen V a) (𝓝 b) (𝓝 0)

/-- The Green kernel under proper pullback, including the infinite value on the fiber. -/
def proper_green_pullback_type : Prop :=
  ∀ {V W : Set S} {p : S → S}, IsProperAnalyticBoundaryMap V W p →
    ∀ a ∈ W, ∀ z ∈ V,
      sphereGreenExtended W (p z) a =
        ∑ᶠ b : {b ∈ V | p b = a}, (localDegree p b : ℝ≥0∞) * sphereGreenExtended V z b

def weightedRamification_comp_type : Prop :=
  ∀ {V W Y : Set S} {p q : S → S},
    IsProperAnalyticBoundaryMap V W p → IsProperAnalyticBoundaryMap W Y q →
    ∀ x ∈ V, weightedRamification V (q ∘ p) x =
      weightedRamification V p x + weightedRamification W q (p x)

/-- Only the conformal change on the target domain is relevant to the weight. -/
def weightedRamification_conformal_target_type : Prop :=
  ∀ {V W Y : Set S} {p q r : S → S},
    IsProperAnalyticBoundaryMap V W p →
    SphereHolomorphicOn W q → SphereHolomorphicOn Y r →
    MapsTo q W Y → MapsTo r Y W → LeftInvOn r q W → RightInvOn r q Y →
    ∀ x ∈ V, weightedRamification V (q ∘ p) x = weightedRamification V p x

end YeChenII.BranchSpec
