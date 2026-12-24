import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Form
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtPeriodJordan

noncomputable section

open Filter Set
open scoped Topology

namespace YeChenII.FlowPeriodsSpec

open RtFlowDataSpec FormSpec D12Complex

/-- The pointwise part of Lemma 7.2. Paths are taken in the disk or the
compactifying exponential coordinate, including the cap circles. -/
def FlowPeriodsAt (D : FlowDomain) (η : ℝ) : Prop :=
  FlowFormAt D η ∧
  (∃ poles : Finset ℂ, (poles : Set ℂ) = flowPoleSet D ∧
    (∀ a ∈ poles, 0 ≤ (Residue.residue (flowCoordinateForm D η) a).re) ∧
    2 * Real.pi * (∑ a ∈ poles, (Residue.residue (flowCoordinateForm D η) a).re)
      ≤ flowBoundaryLength D η) ∧
  ∀ (γ : PiecewiseC1Path) (hγ : γ.IsClosed),
    SimpleIndexSpec.IsJordanLoop (WindingSpec.contourLoop γ hγ) →
    γ.trace ⊆ D.compactification →
    Disjoint γ.trace (flowPoleSet D) →
    |(γ.integral (flowCoordinateForm D η)).im| ≤ flowBoundaryLength D η

/-- Eventual validity in the adopted limit, with the uniform field estimate
and the boundary integral tending to zero. -/
def FlowPeriodsAlong {ι : Type*} (l : Filter ι) (D : ι → FlowDomain)
    (η : ι → ℝ) : Prop :=
  (∀ᶠ i in l, FlowPeriodsAt (D i) (η i)) ∧ FlowFormAsymptotics l D η

def diskFlowPeriods_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (f : ι → DiskSpec.S → DiskSpec.S)
    (h : ι → ℕ) (W Δ : ι → ℂ → ℂ) (η : ι → ℝ),
    DiskFlowInput l f h W Δ η →
    FlowPeriodsAlong l (fun i => .disk (W i) (Δ i)) η

def fixedCylinderFlowPeriods_type : Prop :=
  ∀ (f : RtTwoSpec.AffineReturnMap) (u : Option LimitSpec.FreeUltrafilter)
    (r : ℕ → RtCylDataSpec.CylinderReturn) (C : ℕ → RtCylDataSpec.CylinderData)
    (η : ℕ → ℝ) (mStar : ℝ → ℝ),
    FixedCylinderFlowInput f u r C η mStar →
    FlowPeriodsAlong (RtTwoSpec.fixedReturnFilter u) (fun i => .cylinder (C i)) η

def successiveCylinderFlowPeriods_type : Prop :=
  ∀ (f : ℕ → RtTwoSpec.AffineReturnMap) (outer inner : LimitSpec.FreeUltrafilter)
    (r : ℕ × ℕ → RtCylDataSpec.CylinderReturn) (C : ℕ × ℕ → RtCylDataSpec.CylinderData)
    (η : ℕ × ℕ → ℝ) (mStar : ℝ → ℝ),
    SuccessiveCylinderFlowInput f outer inner r C η mStar →
    FlowPeriodsAlong (RtTwoSpec.successiveReturnFilter outer inner)
      (fun i => .cylinder (C i)) η

end YeChenII.FlowPeriodsSpec
