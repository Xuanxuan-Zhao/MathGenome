import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiAngleTransport
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRotations
import Mathlib.Order.Filter.Ultrafilter.Basic

open Set Filter MeasureTheory
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII.TrAngularSpec

universe u₀

open AngularSpec CoefficientSpec DegreeDefsSpec DiskSpec FieldsSpec RatdefsSpec

def trAngular_transport_type : Prop :=
  HiAngleTransportSpec.angularSingularity_transport_type.{u₀}

def trAngular_countable_type : Prop :=
  HiAngleTransportSpec.angularSingularities_countable_type.{u₀}

def trAngular_critical_center_type : Prop :=
  HiRotationsSpec.criticalField_not_angular_type.{u₀}

/-- A normalized regular limit at a critical point gives an angular singularity
in the physical chart at its critical value at every comparable square scale.
The ultrafilter is the same for the source and target limits. -/
def trAngular_critical_value_type : Prop :=
  ∀ {ι : Type*} (L : Ultrafilter ι) {d : ℕ} {hd : 2 ≤ d}
    {f : Rat d} {μ : SphereCoefficient univ} {p : S}
    {c k : SphereCoordinate} {u v : UnitPhase} {s t : ι → ℝ} {r : ℝ},
    NormalizedJuliaField hd f μ → 1 < localDegree f.val p →
    Tendsto s (L : Filter ι) (𝓝 0) →
    NormalizedRegularLimit (L : Filter ι) c u p s μ r →
    f.val p ∈ (sphereCoordinate k).source →
    (∃ b B : ℝ, 0 < b ∧ ∀ᶠ i in (L : Filter ι), b * (s i)^2 ≤ t i ∧ t i ≤ B * (s i)^2) →
    AngularSingularity (L : Filter ι) (fun _ => univ)
      (fun i => planeSphereBeltramiPull (A k v (f.val p) (t i)) μ) 0

end YeChenII.TrAngularSpec
