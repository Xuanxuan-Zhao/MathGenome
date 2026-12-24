import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Angular
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Fields
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs

open Filter MeasureTheory Set
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.HiRotationsSpec

open AngularSpec CoefficientSpec DegreeDefsSpec DiskSpec FieldsSpec RatdefsSpec

/-- Every local strong limit in shrinking charts at a critical point
is equivariant under the rotations of its local mapping degree. -/
def criticalField_rotation_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {d : ℕ} {hd : 2 ≤ d}
    {f : Rat d} {μ : SphereCoefficient univ} {p : S}
    {c : SphereCoordinate} {u : UnitPhase} {s : ι → ℝ} {r : ℝ} {ν : ℂ → ℂ},
    NormalizedJuliaField hd f μ → 1 < localDegree f.val p →
    p ∈ (sphereCoordinate c).source → (∀ᶠ i in l, 0 < s i) →
    Tendsto s l (𝓝 0) → 0 < r →
    CoefficientTendstoLocallyL1 l (fun _ => univ)
      (fun i => planeSphereBeltramiPull (A c u p (s i)) μ) (disk 0 r) ν →
    ∀ ξ : ℂ, ξ ^ localDegree f.val p = 1 →
      (fun z => ν (ξ * z)) =ᵐ[planeArea.restrict (disk 0 r)] (fun z => ξ ^ 2 * ν z)

/-- A critical center cannot be an angular singularity in its shrinking charts. -/
def criticalField_not_angular_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {d : ℕ} {hd : 2 ≤ d}
    {f : Rat d} {μ : SphereCoefficient univ} {p : S}
    {c : SphereCoordinate} {u : UnitPhase} {s : ι → ℝ},
    NormalizedJuliaField hd f μ → 1 < localDegree f.val p →
    p ∈ (sphereCoordinate c).source → (∀ᶠ i in l, 0 < s i) →
    Tendsto s l (𝓝 0) →
    ¬ AngularSingularity l (fun _ => univ)
      (fun i => planeSphereBeltramiPull (A c u p (s i)) μ) 0

/-- In the normalized regular case the degree is two and the regular limit
representative is even. -/
def criticalRegularField_degree_two_even_type : Prop :=
  ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {d : ℕ} {hd : 2 ≤ d}
    {f : Rat d} {μ : SphereCoefficient univ} {p : S}
    {c : SphereCoordinate} {u : UnitPhase} {s : ι → ℝ} {r : ℝ},
    NormalizedJuliaField hd f μ → 1 < localDegree f.val p →
    Tendsto s l (𝓝 0) → NormalizedRegularLimit l c u p s μ r →
    localDegree f.val p = 2 ∧
      ∀ (ω : UnitPhase) (G : ℂ → ℂ),
        UnivalentOn (disk 0 r) G → G 0 = 0 → deriv G 0 = 1 →
        CoefficientTendstoLocallyL1 l (fun _ => univ)
          (fun i => planeSphereBeltramiPull (A c u p (s i)) μ) (disk 0 r)
          (planeBeltramiPull G (fun _ => (ω : ℂ))) →
        ∀ z ∈ disk 0 r,
          planeBeltramiPull G (fun _ => (ω : ℂ)) (-z) =
            planeBeltramiPull G (fun _ => (ω : ℂ)) z

end YeChenII.HiRotationsSpec
