import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFlowBounds
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCoeff
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.CylEnd

noncomputable section

open Filter Set Metric Asymptotics
open scoped Topology

namespace YeChenII.FormSpec

open RtFlowDataSpec RtFlowBoundsSpec

/-- All pole locations in the disk or exponential coordinate, with the interior
    displacements taken in the original lift. -/
def flowPoleSet (D : FlowDomain) : Set ℂ :=
  (D.project '' {z ∈ D.omegaLift | D.Δ z = 0}) ∪ D.filledPoints

/-- A local characterization of a simple pole with the specified residue, which
    imposes no condition on the assigned total-function value at the pole. -/
def FlowSimplePole (ω : ℂ → ℂ) (p r : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g p ∧ g p = r ∧ r ≠ 0 ∧
    (fun u => (u - p) * ω u) =ᶠ[𝓝[≠] p] g

/-- The local analytic and residue assertions in Section 7, at a single index. -/
def FlowFormAt (D : FlowDomain) (η : ℝ) : Prop :=
  let P := flowPoleSet D
  let ω := flowCoordinateForm D η
  let X := flowCoordinateField D η
  P.Finite ∧ Disjoint P D.caps ∧
  AnalyticOnNhd ℂ X D.compactification ∧
  AnalyticOnNhd ℂ ω (D.compactification \ P) ∧
  (∀ p ∈ D.compactification \ P, ω p ≠ 0 ∧ ω p * X p = 1) ∧
  (∀ z ∈ D.omegaLift, D.Δ z = 0 →
    let mult := deriv D.lift z
    mult ≠ 1 ∧ 1 ≤ ‖mult‖ ∧
    FlowSimplePole ω (D.project z) ((η : ℂ) / Complex.log mult) ∧
    0 ≤ ((η : ℂ) / Complex.log mult).re) ∧
  (∀ s ∈ D.filledEnds, ∃ A : ℂ,
    Tendsto D.Δ (comap (RtEndChartSpec.height (CylEndSpec.upperEnd s)) atTop) (𝓝 A) ∧
    A ≠ 0 ∧ FlowDomain.endSign s * A.im ≤ 0 ∧
    let r := (η : ℂ) / ((FlowDomain.endSign s : ℂ) *
      (2 * (Real.pi : ℂ) * Complex.I) * A)
    FlowSimplePole ω 0 r ∧ 0 ≤ r.re ∧
    (fun u : ℂ => X u - u / r) =O[𝓝 0] (fun u => u ^ 2)) ∧
  (∀ p ∈ D.compactification \ P, ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧
    ∃ Q : ℂ → ℂ, ∀ q ∈ U, HasDerivAt Q (ω q) q ∧ ω q * X q = 1)

/-- The same constants work throughout the fixed collar, including the caps. -/
def FlowFormAsymptotics {ι : Type*} (l : Filter ι) (D : ι → FlowDomain)
    (η : ι → ℝ) : Prop :=
  Tendsto (fun i => flowBoundaryLength (D i) (η i)) l (𝓝 0) ∧
  ∃ K > (0 : ℝ), ∀ᶠ i in l, ∀ z ∈ flowCollar (D i),
    (∃ e : ℂ, ‖e‖ ≤ K * (D i).τ ∧
      flowField (η i) (D i).Δ z = (1 + e) * ((D i).Δ z / (η i : ℂ))) ∧
    ((D i).Δ z ≠ 0 → ∃ e : ℂ, ‖e‖ ≤ K * (D i).τ ∧
      flowTimeForm (η i) (D i).Δ z = (1 + e) * ((η i : ℂ) / (D i).Δ z))

def diskTimeForm_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) (f : ι → DiskSpec.S → DiskSpec.S)
    (h : ι → ℕ) (W Δ : ι → ℂ → ℂ) (η : ι → ℝ),
    DiskFlowInput l f h W Δ η →
      (∀ᶠ i in l, FlowFormAt (.disk (W i) (Δ i)) (η i)) ∧
      FlowFormAsymptotics l (fun i => .disk (W i) (Δ i)) η

def fixedCylinderTimeForm_type : Prop :=
  ∀ (f : RtTwoSpec.AffineReturnMap) (u : Option LimitSpec.FreeUltrafilter)
    (r : ℕ → RtCylDataSpec.CylinderReturn) (C : ℕ → RtCylDataSpec.CylinderData)
    (η : ℕ → ℝ) (mStar : ℝ → ℝ),
    FixedCylinderFlowInput f u r C η mStar →
      (∀ᶠ i in RtTwoSpec.fixedReturnFilter u, FlowFormAt (.cylinder (C i)) (η i)) ∧
      FlowFormAsymptotics (RtTwoSpec.fixedReturnFilter u) (fun i => .cylinder (C i)) η

def successiveCylinderTimeForm_type : Prop :=
  ∀ (f : ℕ → RtTwoSpec.AffineReturnMap) (outer inner : LimitSpec.FreeUltrafilter)
    (r : ℕ × ℕ → RtCylDataSpec.CylinderReturn) (C : ℕ × ℕ → RtCylDataSpec.CylinderData)
    (η : ℕ × ℕ → ℝ) (mStar : ℝ → ℝ),
    SuccessiveCylinderFlowInput f outer inner r C η mStar →
      (∀ᶠ i in RtTwoSpec.successiveReturnFilter outer inner,
        FlowFormAt (.cylinder (C i)) (η i)) ∧
      FlowFormAsymptotics (RtTwoSpec.successiveReturnFilter outer inner)
        (fun i => .cylinder (C i)) η

abbrev flowPoleSet_type := type_of% (@flowPoleSet)
abbrev FlowSimplePole_type := type_of% (@FlowSimplePole)
abbrev FlowFormAt_type := type_of% (@FlowFormAt)
abbrev FlowFormAsymptotics_type := type_of% (@FlowFormAsymptotics)

end YeChenII.FormSpec
