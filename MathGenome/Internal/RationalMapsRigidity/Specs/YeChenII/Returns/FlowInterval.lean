import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtHits
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFirst

noncomputable section

open Filter Set
open scoped Topology

namespace YeChenII.FlowIntervalSpec

open RtFlowDataSpec FlowboxSpec FlowPeriodsSpec RtCompleteSpec RtFirstSpec
open Specs.YeChenII.FlowExist

/-- Lemma 7.5 after the initial square and the period estimate have been
constructed. Frequent validity implements selection in the adopted limit:
it gives a subsequence in the ordinary setting and a large set in the
ultrafilter setting. -/
def flowInterval_type : Prop :=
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
          let sectionMap := (D i).project ∘ flowTransversal Φ₀
          let P := returnMap (F i) sectionMap
          CompleteExtension (D i).compactification (flowCoordinateField (D i) (η i)) (F i) ∧
          |δ i| ≤ flowBoundaryLength (D i) (η i) ∧
          FlowFirstReturn (D i) (η i) M a b (T i) (δ i) Φ₀ (flow (F i)) ∧
          InjOn P (timeStrip (Ico 0 (T i)) (Ioo a b)) ∧
          ∀ w ∈ timeStrip (Icc 0 (T i)) (Ioo a b),
            HasDerivAt P (flowCoordinateField (D i) (η i) (P w)) w

end YeChenII.FlowIntervalSpec
