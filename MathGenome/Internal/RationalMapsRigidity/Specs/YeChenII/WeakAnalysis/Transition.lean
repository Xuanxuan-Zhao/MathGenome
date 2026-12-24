import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Weak

open Filter MeasureTheory Set
open scoped ENNReal Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII.TransitionSpec

open DiskSpec CoefficientSpec QcSpec WeakSpec SmoothSpec NormalizedCompactnessSpec

/-- The data used from the smooth approximation in weak normalized integration. -/
def TransitionApproximation (k : ℝ) (β : SphereCoefficient univ)
    (b : ℕ → ℂ → ℂ) (F : ℕ → S ≃ₜ S) (H : S ≃ₜ S) : Prop :=
  k < 1 ∧ SmoothCoefficientApproximation k β b ∧
    (∀ j, SmoothSphereBeltrami (b j) (F j) ∧ SphereSmooth (F j).symm) ∧
    SphericalUniformLimit (fun j => (F j).symm) H.symm

/-- The local transition in any valid pair of coordinates for the inverse.
The outer map is already expressed in an output coordinate. A single
compact source neighborhood works for all sufficiently small disks. -/
def local_conformal_transition_type : Prop :=
  ∀ {k β b F H}, TransitionApproximation k β b F H →
    ∀ (c d : SphereCoordinate) {V : Set ℂ} {g dx dy : ℂ → ℂ},
      ContinuousOn g V → HasW12Derivatives V g dx dy →
      (∀ᵐ z ∂planeArea.restrict V,
        wirtingerBar (dx z) (dy z) =
          sphereCoefficientIn c β z * wirtingerZ (dx z) (dy z)) →
      ∀ w ∈ (sphereCoordinate d).target,
        H.symm ((sphereCoordinate d).symm w) ∈ (sphereCoordinate c).source →
        sphereMapIn H.symm d c w ∈ V →
        ∃ R > (0 : ℝ), ∃ K : Set ℂ, IsCompact K ∧ K ⊆ V ∧
          let βj := fun j => sphereCoefficientIn c (fun x => OnePoint.elim x 0 (b j))
          let error := fun j => ∫⁻ z in K, ENNReal.ofReal
            (‖wirtingerZ (dx z) (dy z)‖ ^ 2 * ‖sphereCoefficientIn c β z - βj j z‖ ^ 2)
              ∂planeArea
          Tendsto error atTop (𝓝 0) ∧
          ∀ r, 0 < r → r ≤ R →
            let D := Metric.ball w r
            HolomorphicOn D (g ∘ sphereMapIn H.symm d c) ∧
              (∀ᶠ j in atTop, Metric.closedBall w r ⊆
                sphereMapCoordinateDomain univ (F j).symm d c ∧
                MapsTo (sphereMapIn (F j).symm d c) (Metric.closedBall w r) K ∧
                ∃ dx' dy', HasW12Derivatives D (g ∘ sphereMapIn (F j).symm d c) dx' dy' ∧
                  (∫⁻ z in D, ENNReal.ofReal (‖wirtingerBar (dx' z) (dy' z)‖ ^ 2) ∂planeArea) ≤
                    ENNReal.ofReal ((1 - k ^ 2)⁻¹) * error j)

/-- Restrict the area-a.e. coefficient to the open set of the outer solution. -/
def restrictCoefficient (β : SphereCoefficient univ) (U : Set S) : SphereCoefficient U :=
  AEEqFun.mk β (β.aestronglyMeasurable.mono_measure (Measure.restrict_mono (subset_univ U) le_rfl))

def sphere_conformal_transition_type : Prop :=
  ∀ {k β b F H}, TransitionApproximation k β b F H →
    ∀ {U : Set S} {g : S → S},
      SphereWeakBeltrami U (restrictCoefficient β U) g →
      SphereHolomorphicOn (H '' U) (g ∘ H.symm)

def plane_conformal_transition_type : Prop :=
  ∀ {k β b F H}, TransitionApproximation k β b F H →
    ∀ {U : Set S} {g : S → ℂ},
      ContinuousOn g U → SpherePlaneWeakBeltrami U (restrictCoefficient β U) g →
      SpherePlaneHolomorphicOn (H '' U) (g ∘ H.symm)

end YeChenII.TransitionSpec
