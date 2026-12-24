import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRectangle
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowStep
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal Topology

namespace YeChenII.AreaSpec

open RtFlowDataSpec RtFlowBoundsSpec FlowboxSpec FlowPeriodsSpec FlowStepSpec
open RtCompleteSpec Specs.YeChenII.FlowExist
open DiskSpec (planeArea HolomorphicOn)

/-- The one-step error pulled back to the time rectangle, and its area bound.
The half-open representatives carry the flat area of the cylinder. -/
def ReturnAreaEstimate (D : FlowDomain) (η C K : ℝ) (R : Set ℂ)
    (Φ : ℂ → ℂ) : Prop :=
  ∃ Λ : ℂ → ℂ,
    HolomorphicOn (D.omega ∪ D.filledPoints) Λ ∧
    (∀ z ∈ flowStepErrorDomain D, Λ (D.project z) = flowStepError η D.Δ z) ∧
    let pullbackError := Λ ∘ D.project ∘ Φ
    let W : ℂ → ℝ := fun w => D.derivativeWeight (Φ w) * ‖deriv Φ w‖ ^ 2
    let A := ∫ z in D.flatRepresentatives, D.derivativeWeight z ∂planeArea
    HolomorphicOn R pullbackError ∧ IntegrableOn (fun w => ‖pullbackError w‖) R planeArea ∧
    IntegrableOn W R planeArea ∧
    IntegrableOn D.derivativeWeight D.flatRepresentatives planeArea ∧
    (∫ w in R, ‖pullbackError w‖ ∂planeArea) ≤ C * η ^ 3 * D.τ * (∫ w in R, W w ∂planeArea) ∧
    C * η ^ 3 * D.τ * (∫ w in R, W w ∂planeArea) ≤ 2 * C * η ^ 3 * D.τ * A ∧
    A ≤ K ∧
    (∫ w in R, ‖pullbackError w‖ ∂planeArea) ≤ (2 * C * K * D.τ) * η ^ 3

/-- The area constants are uniform in the entire return, including its duration
and the choice of a lift. The vanishing coefficient gives little-oh of η³
uniformly over the extended rectangles. -/
def flowArea_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (D : ι → FlowDomain)
    (η : ι → ℝ) (M : ℝ) (σ : ι → ℂ) (p inverse : ι → ℂ → ℂ)
    (U : ι → Set ℂ),
    0 < M →
    positiveFlowSteps l η →
    FlowBounds l D η →
    (∃ c > 0, ∀ᶠ i in l, HasFlowStepExtension (D i) (η i) c) →
    (∀ᶠ i in l, FlowInitialSquare (D i) (η i) M (σ i) (p i) (U i) (inverse i) ∧
      InitialTrajectories (D i) (η i) M (flowInitialChart (σ i) (inverse i))) →
    FlowPeriodsAlong l D η →
    (∀ᶠ i in l, match D i with
      | .disk .. => True
      | .cylinder B =>
        B.heights.lower ≠ ⊤ ∧ B.heights.upper ≠ ⊥ ∧
        (∃ s : RtCylDataSpec.CylinderEnd, ∃ y : ℝ, B.heights.endpoint s = (y : EReal)) ∧
        B.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
        ((0 : ℝ) : EReal) < B.truncatedHeights.upper ∧
        (∃ m : ℝ, RtCylDataSpec.CylinderCaps B m) ∧
        RtCylDataSpec.CylinderLiftOnStrip B) →
    ∃ C > 0, ∃ K > 0,
      Tendsto (fun i => 2 * C * K * (D i).τ) l (𝓝 0) ∧
      (∀ᶠ i in l, ∀ a b T δ J Φ₀ Φ φ,
        FlowExtendedRectangle (D i) (η i) M a b T δ J Φ₀ Φ φ →
        ReturnAreaEstimate (D i) (η i) C K (flowRectangle M a b T) Φ) ∧
      ∃ a b, FlowReturnInterval M a b ∧
        ∃ (F : ι → Field) (T δ : ι → ℝ), Tendsto δ l (𝓝 0) ∧
          ∃ᶠ i in l,
            let Φ₀ := flowInitialChart (σ i) (inverse i)
            CompleteExtension (D i).compactification (flowCoordinateField (D i) (η i)) (F i) ∧
            |δ i| ≤ flowBoundaryLength (D i) (η i) ∧
            FlowFirstReturn (D i) (η i) M a b (T i) (δ i) Φ₀ (flow (F i)) ∧
            ∃ (J : ℤ) (Φ : ℂ → ℂ),
              FlowExtendedRectangle (D i) (η i) M a b (T i) (δ i) J Φ₀ Φ (flow (F i)) ∧
              ReturnAreaEstimate (D i) (η i) C K (flowRectangle M a b (T i)) Φ

end YeChenII.AreaSpec
