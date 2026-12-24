import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Superlevels
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch14.SubharmonicDefinition

noncomputable section

open Set MeasureTheory
open D12Complex (SphereCoordinate sphereCoordinate CircleSubmeanOn)
open P202Specs.PlanarRegionTopology (ParameterCircle)
open YeChenII.DiskSpec (S sphereInfty)
open YeChenII.GreenSpec (sphereChartRegion sphereGreen)
open YeChenII.EnergySpec
open YeChenII.SuperlevelsSpec

namespace YeChenII.ChargeRegularSpec

/-- Continuous subharmonicity in conformal coordinates. -/
def SphereSubharmonicOn (V : Set S) (h : S → ℝ) : Prop :=
  IsOpen V ∧ ContinuousOn h V ∧
    ∀ c : SphereCoordinate, CircleSubmeanOn (sphereChartRegion c V)
      (h ∘ (sphereCoordinate c).symm)

/-- The flux `-∂ₙG ds/(2π)` pulled back to a boundary parameter.
In a conformal coordinate the density factor in the normal derivative
cancels that in arc length. The Green kernel grows inward, so the
negative outward derivative is the Euclidean norm of its differential. -/
def fluxDensity (G : S → ℝ) (γ : C(ParameterCircle, S)) (s : ℝ) : ℝ := by
  classical
  let p := γ (s : ParameterCircle)
  let c : SphereCoordinate := if p = sphereInfty then .reciprocal else .finite
  let e := sphereCoordinate c
  exact ‖fderiv ℝ (G ∘ e.symm) (e p)‖ *
    ‖deriv (fun r : ℝ => e (γ (r : ParameterCircle))) s‖ / (2 * Real.pi)

def boundaryFluxMeasure (G : S → ℝ) {n : ℕ} (γ : Fin n → C(ParameterCircle, S)) :
    Measure S :=
  ∑ i, Measure.map (fun s : ℝ => γ i (s : ParameterCircle))
    ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun s => ENNReal.ofReal (fluxDensity G (γ i) s)))

def greenRegularCharge_type : Prop :=
  ∀ (U : Set S) (x : S) (t : ℝ), HasBoundaryVanishingGreen U x → 0 < t →
    t ∉ greenCriticalHeights U x →
    ∃ (μ : Measure S) (n : ℕ) (γ : Fin n → C(ParameterCircle, S)),
      (∀ i, SmoothRegularSphereLoop (γ i)) ∧
      Pairwise (fun i j => Disjoint (range (γ i)) (range (γ j))) ∧
      frontier (greenSuperlevel U x t) = ⋃ i, range (γ i) ∧
      μ = boundaryFluxMeasure (sphereGreen U x) γ ∧ IsGreenHarmonicMeasure U x t μ

def greenRegularSubmean_type : Prop :=
  ∀ (U : Set S) (x : S) (t : ℝ), HasBoundaryVanishingGreen U x → 0 < t →
    t ∉ greenCriticalHeights U x →
    ∀ (μ : Measure S), IsGreenHarmonicMeasure U x t μ →
      ∀ (V : Set S) (h : S → ℝ), closure (greenSuperlevel U x t) ⊆ V →
        SphereSubharmonicOn V h → h x ≤ ∫ p, h p ∂μ

end YeChenII.ChargeRegularSpec
