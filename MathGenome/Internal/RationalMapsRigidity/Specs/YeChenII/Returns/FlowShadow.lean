import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Area
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtSampling

noncomputable section

open Filter Set
open scoped Topology

namespace YeChenII.FlowShadowSpec

open RtFlowDataSpec RtFlowBoundsSpec FlowPeriodsSpec FlowStepSpec RtCompleteSpec FlowboxSpec
open Specs.YeChenII.FlowExist

/-- The time error and the lifted iterates through an entire first return.
The same bound holds for every offset and starting point in the sampling square. -/
def FlowShadowAt (D : FlowDomain) (η M a b T C : ℝ) (Φ : ℂ → ℂ) : Prop :=
  let B := flowSamplingSquare M a b
  let R := flowRectangle M a b T
  let q := RtSamplingSpec.timeOrbit η (flowStepError η D.Δ ∘ Φ)
  ∃ e : ℝ → ℂ → ℂ, ∀ s : ℝ, |s| < 2 →
    let m := ⌊(T + s) / η⌋₊
    DiskSpec.HolomorphicOn B (e s) ∧
    ∀ w ∈ B,
      ‖e s w‖ ≤ C * η ^ 2 * D.τ ∧
      (∀ j ≤ m, q j w ∈ R ∧ Φ (q j w) ∈ flowStepErrorDomain D ∧
        D.lift^[j] (Φ w) = Φ (q j w)) ∧
      let wEnd := w + (((m : ℝ) * η : ℝ) : ℂ) + e s w
      |wEnd.re - T| < M / 16 ∧ wEnd.im ∈ flowHalvedInterval a b ∧
      D.lift^[m] (Φ w) = Φ wEnd

/-- Lemma 7.6 in the setting of the extended first-return rectangle.
The analytic displacement hypothesis is on the domain of the original lifted
step, which includes the collar in both cases of Lemma 7.1.
The little-oh estimate is expressed by the single vanishing coefficient
multiplying η², uniformly over the offset, starting point and return. -/
def flowShadow_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (D : ι → FlowDomain)
    (η : ι → ℝ) (M : ℝ) (σ : ι → ℂ) (p inverse : ι → ℂ → ℂ)
    (U : ι → Set ℂ),
    10000 < M →
    positiveFlowSteps l η →
    FlowBounds l D η →
    (∀ᶠ i in l, AnalyticOnNhd ℂ (D i).Δ (D i).displacementDomain) →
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
    ∃ C > 0,
      Tendsto (fun i => C * (D i).τ) l (𝓝 0) ∧
      (∀ᶠ i in l, ∀ a b T δ J Φ φ,
        let Φ₀ := flowInitialChart (σ i) (inverse i)
        FlowFirstReturn (D i) (η i) M a b T δ Φ₀ φ →
        FlowExtendedRectangle (D i) (η i) M a b T δ J Φ₀ Φ φ →
        FlowShadowAt (D i) (η i) M a b T C Φ) ∧
      ∃ a b, FlowReturnInterval M a b ∧
        ∃ (F : ι → Field) (T δ : ι → ℝ), Tendsto δ l (𝓝 0) ∧
          ∃ᶠ i in l,
            let Φ₀ := flowInitialChart (σ i) (inverse i)
            CompleteExtension (D i).compactification (flowCoordinateField (D i) (η i)) (F i) ∧
            |δ i| ≤ flowBoundaryLength (D i) (η i) ∧
            FlowFirstReturn (D i) (η i) M a b (T i) (δ i) Φ₀ (flow (F i)) ∧
            ∃ (J : ℤ) (Φ : ℂ → ℂ),
              FlowExtendedRectangle (D i) (η i) M a b (T i) (δ i) J Φ₀ Φ (flow (F i)) ∧
              FlowShadowAt (D i) (η i) M a b (T i) C Φ

end YeChenII.FlowShadowSpec
