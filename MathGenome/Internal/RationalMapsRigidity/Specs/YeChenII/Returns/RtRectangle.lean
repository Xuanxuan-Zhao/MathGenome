import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowInterval

noncomputable section

open Filter Set
open scoped Topology

namespace YeChenII.RtRectangleSpec

open RtFlowDataSpec FlowboxSpec FlowPeriodsSpec RtCompleteSpec RtFirstSpec
open Specs.YeChenII.FlowExist

/-- The first-return rectangle on the concentric half of the fixed selected
interval, with a plane lift normalized by the initial chart. -/
def rtRectangle_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (D : ι → FlowDomain)
    (η : ι → ℝ) (M : ℝ) (σ : ι → ℂ) (p inverse : ι → ℂ → ℂ)
    (U : ι → Set ℂ),
    0 < M →
    (∀ᶠ i in l, FlowInitialSquare (D i) (η i) M (σ i) (p i) (U i) (inverse i) ∧
      InitialTrajectories (D i) (η i) M (flowInitialChart (σ i) (inverse i))) →
    FlowPeriodsAlong l D η →
    (∀ᶠ i in l, match D i with
      | .disk .. => True
      | .cylinder C =>
        C.heights.lower ≠ ⊤ ∧ C.heights.upper ≠ ⊥ ∧
        (∃ s : RtCylDataSpec.CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) ∧
        C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
        ((0 : ℝ) : EReal) < C.truncatedHeights.upper ∧
        (∃ m : ℝ, RtCylDataSpec.CylinderCaps C m) ∧
        RtCylDataSpec.CylinderLiftOnStrip C) →
    ∃ a b, FlowReturnInterval M a b ∧
      ∃ (F : ι → Field) (T δ : ι → ℝ),
        Tendsto δ l (𝓝 0) ∧
        ∃ᶠ i in l,
          let Φ₀ := flowInitialChart (σ i) (inverse i)
          CompleteExtension (D i).compactification (flowCoordinateField (D i) (η i)) (F i) ∧
          |δ i| ≤ flowBoundaryLength (D i) (η i) ∧
          FlowFirstReturn (D i) (η i) M a b (T i) (δ i) Φ₀ (flow (F i)) ∧
          ∃ (J : ℤ) (Φ : ℂ → ℂ),
            FlowExtendedRectangle (D i) (η i) M a b (T i) (δ i) J Φ₀ Φ (flow (F i))

end YeChenII.RtRectangleSpec
