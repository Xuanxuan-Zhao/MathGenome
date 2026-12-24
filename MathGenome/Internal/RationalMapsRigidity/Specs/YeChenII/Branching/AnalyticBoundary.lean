import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.Branchdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Proper

open Set Function
open YeChenII.DiskSpec (S SphereHolomorphicOn)
open YeChenII.BranchdefsSpec
open YeChenII.DegreeDefsSpec (criticalSet)
open YeChenII.RatdefsSpec (Rat ratIterate)

namespace YeChenII.AnalyticBoundarySpec

/-- Every holomorphic extension sends the boundary into the target boundary. -/
def boundary_maps_to_type : Prop :=
  ∀ {V W U : Set S} {p q : S → S},
    IsProperAnalyticBoundaryMap V W p →
    closure V ⊆ U → SphereHolomorphicOn U q → EqOn q p V →
    MapsTo q (frontier V) (frontier W)

def finite_critical_set_type : Prop :=
  ∀ {V W : Set S} {p : S → S},
    IsProperAnalyticBoundaryMap V W p → (criticalSet V p).Finite

def comp_type : Prop :=
  ∀ {V W Y : Set S} {p q : S → S},
    IsProperAnalyticBoundaryMap V W p → IsProperAnalyticBoundaryMap W Y q →
    IsProperAnalyticBoundaryMap V Y (q ∘ p)

/-- A pullback of a domain with one analytic Jordan boundary. This applies to
every analytic Jordan disk on the sphere. -/
def pullback_type : Prop :=
  ∀ {d : ℕ} (r : Rat d) {D : Set S} {x : S},
    IsOpen D → IsConnected D → IsAnalyticJordanCurve (frontier D) →
    Disjoint (frontier D) (r.val '' criticalSet univ r.val) → r.val x ∈ D →
    IsProperAnalyticBoundaryMap (connectedComponentIn (r.val ⁻¹' D) x) D r.val

/-- Regular boundaries at the two indicated levels suffice for the arrow
between them, including the restriction to the original disk. -/
def iterate_arrow_type : Prop :=
  ∀ {d : ℕ} (r : Rat d) {D : Set S} {x : S} {j k : ℕ},
    IsOpen D → IsConnected D → IsAnalyticJordanCurve (frontier D) →
    j ≤ k → ratIterate r k x ∈ D →
    Disjoint (frontier D) (ratIterate r k '' criticalSet univ (ratIterate r k)) →
    Disjoint (frontier D) (ratIterate r (k - j) '' criticalSet univ (ratIterate r (k - j))) →
    IsProperAnalyticBoundaryMap
      (connectedComponentIn (ratIterate r k ⁻¹' D) x)
      (connectedComponentIn (ratIterate r (k - j) ⁻¹' D) (ratIterate r j x))
      (ratIterate r j)

end YeChenII.AnalyticBoundarySpec
