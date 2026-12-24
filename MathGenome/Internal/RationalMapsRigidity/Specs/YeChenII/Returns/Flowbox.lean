import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.Form
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FlowExist

noncomputable section

open Filter Set Metric
open scoped Topology

namespace YeChenII.FlowboxSpec

open RtFlowDataSpec LimitSpec

/-- The differential in the microscopic plane coordinate. -/
def PulledForm {ι : Type*} (l : Filter ι) (D : ι → FlowDomain)
    (η : ι → ℝ) (σ : ι → ℂ) (v : ℂ) : Prop :=
  let Ω := fun i => {u | σ i * u ∈ (D i).omegaLift ∧ (D i).Δ (σ i * u) ≠ 0}
  let a := fun i u => σ i * flowTimeForm (η i) (D i).Δ (σ i * u)
  (∀ᶠ i in l, AnalyticOnNhd ℂ (a i) (Ω i)) ∧
    TendstoLocallyUniformlyOn l dist Ω a univ (fun _ => v⁻¹)

/-- Horizontal motion in the initial square is a real trajectory in the
compactifying coordinate. It stays off the caps and meets the transversal
only at time zero, throughout the stated initial time interval. -/
def InitialTrajectories (D : FlowDomain) (η M : ℝ) (Φ₀ : ℂ → ℂ) : Prop :=
  ∀ y ∈ flowTransversalHeights M,
    let c := fun t : ℝ => D.project (Φ₀ (flowPoint t y))
    c 0 = D.project (flowTransversal Φ₀ y) ∧
    (∀ t ∈ Ioo (-M) M, c t ∈ D.omega ∧ c t ∉ D.caps ∧
      HasDerivAt c (flowCoordinateField D η (c t)) t) ∧
    ∀ t ∈ Ioc 0 (M / 2), c t ∉ flowTransversalSet D M Φ₀

/-- Identification with the maximal real flow on any open state domain
carrying the same velocity on the initial trajectory. -/
def initialTrajectories_eq_flow_type : Prop :=
  ∀ (D : FlowDomain) (η M : ℝ) (Φ₀ : ℂ → ℂ), 0 < M →
    InitialTrajectories D η M Φ₀ →
    ∀ (X : Specs.YeChenII.FlowExist.Field), Specs.YeChenII.FlowExist.C1 X →
    ∀ y ∈ flowTransversalHeights M,
      let x := D.project (flowTransversal Φ₀ y)
      let c := fun t : ℝ => D.project (Φ₀ (flowPoint t y))
      MapsTo c (Ioo (-M) M) X.domain →
      (∀ t ∈ Ioo (-M) M,
        Specs.YeChenII.FlowExist.velocity X (c t) = flowCoordinateField D η (c t)) →
      Ioo (-M) M ⊆ (Specs.YeChenII.FlowExist.timeInterval X x).carrier ∧
      EqOn (fun t => Specs.YeChenII.FlowExist.flow X t x) c (Ioo (-M) M) ∧
      ∀ t ∈ Ioc 0 (M / 2),
        Specs.YeChenII.FlowExist.flow X t x ∉ D.caps ∧
        Specs.YeChenII.FlowExist.flow X t x ∉ flowTransversalSet D M Φ₀

def InitialFlowbox {ι : Type*} (l : Filter ι) (D : ι → FlowDomain)
    (η : ι → ℝ) (σ : ι → ℂ) (v : ℂ) (M : ℝ) : Prop :=
  PulledForm l D η σ v ∧
  ∃ (p inverse : ι → ℂ → ℂ) (U : ι → Set ℂ),
    (∀ᶠ i in l, FlowInitialSquare (D i) (η i) M (σ i) (p i) (U i) (inverse i) ∧
      InitialTrajectories (D i) (η i) M (flowInitialChart (σ i) (inverse i))) ∧
    FlowInverseConvergence l M U inverse v ∧
    ∃ V : Set ℂ, IsOpen V ∧ flowClosedSquare M ⊆ V ∧
      ∀ n : ℕ, TendstoLocallyUniformlyOn l dist U (fun i => iteratedDeriv n (inverse i))
        V (iteratedDeriv n (fun w => v * w))

def diskInitialFlowbox_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (f : ι → DiskSpec.S → DiskSpec.S)
    (h : ι → ℕ) (W Δ : ι → ℂ → ℂ) (η : ι → ℝ) (center scale σ : ι → ℂ)
    (v : ℂ) (R₁ M : ℝ),
    DiskFlowInput l f h W Δ η →
    FlowMicroscopic l (fun i => .disk (W i) (Δ i)) η center scale σ v →
    0 < R₁ → 10^4 * (1 + R₁) < M →
    InitialFlowbox l (fun i => .disk (W i) (Δ i)) η σ v M

def fixedCylinderInitialFlowbox_type : Prop :=
  ∀ (f : RtTwoSpec.AffineReturnMap) (u : Option LimitSpec.FreeUltrafilter)
    (r : ℕ → RtCylDataSpec.CylinderReturn) (C : ℕ → RtCylDataSpec.CylinderData)
    (η : ℕ → ℝ) (mStar : ℝ → ℝ) (center scale σ : ℕ → ℂ)
    (v : ℂ) (R₁ M : ℝ),
    let l := RtTwoSpec.fixedReturnFilter u
    FixedCylinderFlowInput f u r C η mStar →
    FlowMicroscopic l (fun i => .cylinder (C i)) η center scale σ v →
    0 < R₁ → 10^4 * (1 + R₁) < M →
    InitialFlowbox l (fun i => .cylinder (C i)) η σ v M

def successiveCylinderInitialFlowbox_type : Prop :=
  ∀ (f : ℕ → RtTwoSpec.AffineReturnMap) (outer inner : LimitSpec.FreeUltrafilter)
    (r : ℕ × ℕ → RtCylDataSpec.CylinderReturn) (C : ℕ × ℕ → RtCylDataSpec.CylinderData)
    (η : ℕ × ℕ → ℝ) (mStar : ℝ → ℝ) (center scale σ : ℕ × ℕ → ℂ)
    (v : ℂ) (R₁ M : ℝ),
    let l := RtTwoSpec.successiveReturnFilter outer inner
    SuccessiveCylinderFlowInput f outer inner r C η mStar →
    FlowMicroscopic l (fun i => .cylinder (C i)) η center scale σ v →
    0 < R₁ → 10^4 * (1 + R₁) < M →
    InitialFlowbox l (fun i => .cylinder (C i)) η σ v M

end YeChenII.FlowboxSpec
