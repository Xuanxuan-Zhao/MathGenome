import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coefficient

open Filter MeasureTheory
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.AngularSpec

open DiskSpec CoefficientSpec

abbrev NormalizedRegularLimit_type :=
  ∀ {ι : Type*}, Filter ι → SphereCoordinate → UnitPhase → S → (ι → ℝ) →
    SphereCoefficient Set.univ → ℝ → Prop

/-- The limit in (tr:regular), in physical charts at a fixed center with a common
coordinate and rotation phase. The disk radius is fixed along the filter. -/
def NormalizedRegularLimit : NormalizedRegularLimit_type :=
  fun l c u p s μ θ =>
    p ∈ (sphereCoordinate c).source ∧ (∀ᶠ i in l, 0 < s i) ∧ 0 < θ ∧
      ∃ (ω : UnitPhase) (G : ℂ → ℂ),
        UnivalentOn (disk 0 θ) G ∧ G 0 = 0 ∧ deriv G 0 = 1 ∧
          CoefficientTendstoLocallyL1 l (fun _ => Set.univ)
            (fun i => planeSphereBeltramiPull (A c u p (s i)) μ) (disk 0 θ)
            (planeBeltramiPull G (fun _ => (ω : ℂ)))

abbrev AngularSingularity_type :=
  ∀ {ι : Type*}, Filter ι → (ι → Set ℂ) → (ι → ℂ → ℂ) → ℂ → Prop

/-- An angular singularity of a family of coefficients expressed in the given
charts. The continuous unit phase extends across the center. The limit is
regular on the punctured disk and convergence holds on the full disk.
The coefficient class on the punctured disk leaves the value at the center
free, since the singleton has plane area zero. -/
def AngularSingularity : AngularSingularity_type :=
  fun l domains field w =>
    ∃ r > 0, ∃ (τ : ℂ → ℂ) (ν : PlaneCoefficient (disk w r \ {w})),
      ContinuousOn τ (disk w r) ∧ (∀ z ∈ disk w r, ‖τ z‖ = 1) ∧
        PlaneCoefficientRegular ν ∧
        (ν : ℂ → ℂ) =ᵐ[planeArea.restrict (disk w r \ {w})]
          (fun z => (z - w) / (‖z - w‖ : ℂ) * τ z) ∧
        CoefficientTendstoLocallyL1 l domains field (disk w r) ν

end YeChenII.AngularSpec
