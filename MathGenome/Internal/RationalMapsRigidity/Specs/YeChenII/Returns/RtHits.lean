import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Flowbox
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowPeriods
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtComplete

noncomputable section

open Filter Set Metric
open scoped Topology

namespace YeChenII.RtHitsSpec

open RtFlowDataSpec FlowboxSpec FlowPeriodsSpec RtCompleteSpec
open Specs.YeChenII.FlowExist

/-- The individual cap in the compactifying plane coordinate. -/
def flowCap (D : FlowDomain) (c : D.capIndices) : Set ℂ :=
  (D.project ∘ D.capLift c.val) '' Icc 0 1

/-- Heights whose positive trajectory meets this cap before any other cap
or return. The path stays in the open region up to first contact. There
is no condition on the angle of contact at the endpoint. -/
def firstCapHeights (D : FlowDomain) (M : ℝ) (Φ₀ : ℂ → ℂ)
    (F : Field) (c : D.capIndices) : Set ℝ :=
  {v ∈ flowTransversalHeights M | ∃ T > 0,
    let γ := fun t => flow F t (D.project (flowTransversal Φ₀ v))
    MapsTo γ (Ico 0 T) (D.omega \ D.caps) ∧
    (∀ t ∈ Ioo 0 T, γ t ∉ flowTransversalSet D M Φ₀) ∧
    γ T ∈ flowCap D c ∧ γ T ∉ flowTransversalSet D M Φ₀ ∧
    ∀ c' : D.capIndices, c' ≠ c → γ T ∉ flowCap D c'}

/-- First positive return at time T, with no cap contact through T.
The starting and returning heights may coincide. -/
def FirstReturnBeforeCaps (D : FlowDomain) (M : ℝ) (Φ₀ : ℂ → ℂ)
    (F : Field) (v w T : ℝ) : Prop :=
  v ∈ flowTransversalHeights M ∧ w ∈ flowTransversalHeights M ∧ 0 < T ∧
    let γ := fun t => flow F t (D.project (flowTransversal Φ₀ v))
    MapsTo γ (Icc 0 T) (D.omega \ D.caps) ∧
    (∀ t ∈ Ioo 0 T, γ t ∉ flowTransversalSet D M Φ₀) ∧
    γ T = D.project (flowTransversal Φ₀ w)

abbrev flowCap_type := type_of% (@flowCap)
abbrev firstCapHeights_type := type_of% (@firstCapHeights)
abbrev FirstReturnBeforeCaps_type := type_of% (@FirstReturnBeforeCaps)

def firstCapHeights_diam_le_type : Prop :=
  ∀ (D : FlowDomain) (η M : ℝ) (σ : ℂ) (p : ℂ → ℂ) (U : Set ℂ)
    (inverse : ℂ → ℂ) (F : Field),
    FlowInitialSquare D η M σ p U inverse →
    InitialTrajectories D η M (flowInitialChart σ inverse) →
    FlowPeriodsAt D η →
    CompleteExtension D.compactification (flowCoordinateField D η) F →
    (match D with
     | .disk .. => True
     | .cylinder C =>
       C.heights.lower ≠ ⊤ ∧ C.heights.upper ≠ ⊥ ∧
       (∃ s : RtCylDataSpec.CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) ∧
       C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
       ((0 : ℝ) : EReal) < C.truncatedHeights.upper ∧
       (∃ m : ℝ, RtCylDataSpec.CylinderCaps C m) ∧
       RtCylDataSpec.CylinderLiftOnStrip C) →
    ∀ c : D.capIndices,
      diam (firstCapHeights D M (flowInitialChart σ inverse) F c) ≤
        2 * flowBoundaryLength D η

def firstReturnBeforeCaps_height_le_type : Prop :=
  ∀ (D : FlowDomain) (η M : ℝ) (σ : ℂ) (p : ℂ → ℂ) (U : Set ℂ)
    (inverse : ℂ → ℂ) (F : Field),
    FlowInitialSquare D η M σ p U inverse →
    InitialTrajectories D η M (flowInitialChart σ inverse) →
    FlowPeriodsAt D η →
    CompleteExtension D.compactification (flowCoordinateField D η) F →
    ∀ v w T : ℝ,
      FirstReturnBeforeCaps D M (flowInitialChart σ inverse) F v w T →
      |w - v| ≤ flowBoundaryLength D η

/-- At each index one of three fixed closed intervals works. -/
def exists_capFreeInterval_type : Prop :=
  ∀ (D : FlowDomain) (η M : ℝ) (Φ₀ : ℂ → ℂ) (F : Field),
    0 < M → 2 * flowBoundaryLength D η < M / 4 →
    (∀ c : D.capIndices,
      diam (firstCapHeights D M Φ₀ F c) ≤ 2 * flowBoundaryLength D η) →
    ∃ a b, FlowReturnInterval M a b ∧
      ∀ c : D.capIndices, Disjoint (Icc a b) (firstCapHeights D M Φ₀ F c)

/-- One fixed interval works after selection. Frequent validity gives a
subsequence in the ordinary limit and eventual validity in an ultrafilter. -/
def select_capFreeInterval_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (D : ι → FlowDomain) (η : ι → ℝ)
    (M : ℝ) (Φ₀ : ι → ℂ → ℂ) (F : ι → Field),
    0 < M → Tendsto (fun i => flowBoundaryLength (D i) (η i)) l (𝓝 0) →
    (∀ᶠ i in l, ∀ c : (D i).capIndices,
      diam (firstCapHeights (D i) M (Φ₀ i) (F i) c) ≤
        2 * flowBoundaryLength (D i) (η i)) →
    ∃ a b, FlowReturnInterval M a b ∧
      ∃ᶠ i in l, ∀ c : (D i).capIndices,
        Disjoint (Icc a b) (firstCapHeights (D i) M (Φ₀ i) (F i) c)

end YeChenII.RtHitsSpec
