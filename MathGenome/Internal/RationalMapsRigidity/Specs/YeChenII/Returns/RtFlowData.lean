import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section

open Filter Set Metric MeasureTheory
open scoped Topology

namespace YeChenII.RtFlowDataSpec

open DiskSpec (S disk unitDisk unitCircle sphereFinite HolomorphicOn UnivalentOn planeArea)
open RtCylDataSpec (CylinderData CylinderReturn CylinderEnd CylinderOutput CylinderInput)
open LimitSpec (ScaleIsLittleO TendstoLocallyUniformlyOn)

def flowLift (Δ : ℂ → ℂ) (z : ℂ) : ℂ := z + Δ z

def diskFlowSize (Δ : ℂ → ℂ) : ℝ :=
  sSup ((fun z => ‖Δ z‖) '' disk 0 (3 / 2))

def diskFlowCapMinimum (Δ : ℂ → ℂ) : ℝ :=
  sInf ((fun z => ‖Δ z‖) '' unitCircle)

def positiveFlowSteps {ι : Type*} (l : Filter ι) (η : ι → ℝ) : Prop :=
  (∀ᶠ i in l, 0 < η i) ∧ Tendsto η l (𝓝 0)

/-- The disk hypotheses of Lemma 7.1(i), with no condition on divergence of h. -/
def DiskFlowInput {ι : Type*} (l : Filter ι) (f : ι → S → S)
    (h : ι → ℕ) (W Δ : ι → ℂ → ℂ) (η : ι → ℝ) : Prop :=
  positiveFlowSteps l η ∧
  (∀ᶠ i in l, 0 < h i ∧ UnivalentOn (disk 0 2) (W i) ∧
    HolomorphicOn (disk 0 (3 / 2)) (flowLift (Δ i)) ∧
    (∀ z ∈ disk 0 (3 / 2), flowLift (Δ i) z ∈ disk 0 2 ∧
      ((f i)^[h i]) (sphereFinite (W i z)) = sphereFinite (W i (flowLift (Δ i) z))) ∧
    BddAbove ((fun z => ‖Δ i z‖) '' disk 0 (3 / 2)) ∧
    ∀ z ∈ unitDisk, Δ i z = 0 →
      deriv (flowLift (Δ i)) z ≠ 1 ∧ 1 ≤ ‖deriv (flowLift (Δ i)) z‖) ∧
  Tendsto (fun i => diskFlowSize (Δ i)) l (𝓝 0) ∧
  ScaleIsLittleO l η (fun i => diskFlowCapMinimum (Δ i))

/-- The bare cylinder alternative uses the actual Section 6 output at θ = η. -/
def CylinderFlowInput {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (C : ι → CylinderData) (η : ι → ℝ) (mStar : ℝ → ℝ) : Prop :=
  positiveFlowSteps l η ∧ CylinderOutput l r η mStar C

/-- Section 6's fixed-map setup, with its one-index limit. -/
def FixedCylinderFlowInput (f : RtTwoSpec.AffineReturnMap) (u : Option LimitSpec.FreeUltrafilter)
    (r : ℕ → CylinderReturn) (C : ℕ → CylinderData) (η : ℕ → ℝ)
    (mStar : ℝ → ℝ) : Prop :=
  let l := RtTwoSpec.fixedReturnFilter u
  (∀ i, (r i).affineMap = f) ∧ RtTwoSpec.FixedReturnSetup f u (fun i => (r i).h) ∧
    CylinderInput l r ∧ CylinderFlowInput l r C η mStar

/-- Section 6's successive limit. Long times diverge in the inner limit. -/
def SuccessiveCylinderFlowInput (f : ℕ → RtTwoSpec.AffineReturnMap)
    (outer inner : LimitSpec.FreeUltrafilter) (r : ℕ × ℕ → CylinderReturn)
    (C : ℕ × ℕ → CylinderData) (η : ℕ × ℕ → ℝ) (mStar : ℝ → ℝ) : Prop :=
  let l := RtTwoSpec.successiveReturnFilter outer inner
  (∀ i, (r i).affineMap = f i.1) ∧
    RtTwoSpec.SuccessiveReturnSetup f outer inner (fun j n => (r (j, n)).h) ∧
    CylinderInput l r ∧ CylinderFlowInput l r C η mStar

inductive FlowDomain
  | disk (W Δ : ℂ → ℂ)
  | cylinder (C : CylinderData)

namespace FlowDomain

def W : FlowDomain → ℂ → ℂ
  | .disk W _ => W
  | .cylinder C => C.W

def Δ : FlowDomain → ℂ → ℂ
  | .disk _ Δ => Δ
  | .cylinder C => C.Δ

def lift (D : FlowDomain) : ℂ → ℂ := flowLift D.Δ

def τ : FlowDomain → ℝ
  | .disk _ Δ => diskFlowSize Δ
  | .cylinder C => C.τ

/-- Domain of the physical chart W in the plane lift. -/
def chartDomain : FlowDomain → Set ℂ
  | .disk .. => DiskSpec.disk 0 2
  | .cylinder C => C.windowDomain

/-- The specified holomorphy domain of the displacement, including its collar. -/
def displacementDomain : FlowDomain → Set ℂ
  | .disk .. => DiskSpec.disk 0 (3 / 2)
  | .cylinder C => C.heights.strip 4

/-- The unit disk or the full retained open strip in the plane lift. -/
def omegaLift : FlowDomain → Set ℂ
  | .disk .. => unitDisk
  | .cylinder C => C.truncatedHeights.strip 0

def finiteEnds : FlowDomain → Set CylinderEnd
  | .disk .. => ∅
  | .cylinder C => {s | ∃ y : ℝ, C.heights.endpoint s = (y : EReal)}

def capHeights : FlowDomain → Set ℝ
  | .disk .. => ∅
  | .cylinder C => C.capHeight '' (FlowDomain.cylinder C).finiteEnds

def filledEnds : FlowDomain → Set CylinderEnd
  | .disk .. => ∅
  | .cylinder C => {s | C.heights.infinite s}

/-- The real sign of the filled-end coordinate, chosen toward the infinite end.
When both caps are finite the upper-end exponential can be used. -/
def endSign : CylinderEnd → ℝ
  | .lower => -1
  | .upper => 1

def coordinateSign : FlowDomain → ℝ
  | .disk .. => 1
  | .cylinder C => if C.heights.lower = ⊥ then endSign .lower else endSign .upper

def exponentialFactor (D : FlowDomain) : ℂ :=
  (D.coordinateSign : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)

/-- In the cylinder case this is the projection followed by the exponential
coordinate. The points differing by an integer project to the same point. -/
def project (D : FlowDomain) (z : ℂ) : ℂ :=
  match D with
  | .disk .. => z
  | .cylinder _ => Complex.exp (D.exponentialFactor * z)

/-- A plane representative of an unfilled point, using a logarithm in the cylinder. -/
def representative (D : FlowDomain) (u : ℂ) : ℂ :=
  match D with
  | .disk .. => u
  | .cylinder _ => Complex.log u / D.exponentialFactor

def omega (D : FlowDomain) : Set ℂ := D.project '' D.omegaLift

/-- The disk has one cap, and each finite cylinder end contributes one cap. -/
def capIndices : FlowDomain → Set (Option CylinderEnd)
  | .disk .. => {none}
  | .cylinder C => some '' (FlowDomain.cylinder C).finiteEnds

/-- Each cap is traced once over [0,1] in the plane lift. -/
def capLift : FlowDomain → Option CylinderEnd → ℝ → ℂ
  | .disk .., _, t => Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (t : ℂ))
  | .cylinder C, some s, t => (t : ℂ) + (C.capHeight s : ℂ) * Complex.I
  | .cylinder _, none, _ => 0

def caps (D : FlowDomain) : Set ℂ :=
  ⋃ c ∈ D.capIndices, (D.project ∘ D.capLift c) '' Icc 0 1

def filledPoints (D : FlowDomain) : Set ℂ := (fun _ => (0 : ℂ)) '' D.filledEnds

/-- Adjoin all cap circles and the exponential origin at an infinite end. -/
def compactification (D : FlowDomain) : Set ℂ := D.omega ∪ D.caps ∪ D.filledPoints

/-- The disk has no horizontal identifications. For the cylinder use a
half-open fundamental strip of width one. -/
def flatRepresentatives (D : FlowDomain) : Set ℂ :=
  match D with
  | .disk .. => D.omegaLift
  | .cylinder _ => D.omegaLift ∩ {z | z.re ∈ Ico 0 1}

/-- Flat area on Ω in the chosen plane coordinate. -/
def flatArea (D : FlowDomain) : Measure ℂ :=
  Measure.map D.project (planeArea.restrict D.flatRepresentatives)

/-- The weight D_* in the plane lift. -/
def derivativeWeight (D : FlowDomain) (z : ℂ) : ℝ :=
  match D with
  | .disk .. => 1
  | .cylinder _ => ((1 + infDist z.im D.capHeights) ^ 2)⁻¹

end FlowDomain

/-- The additional affine chart, nonzero microscopic scale and the two limits
of (7.2), with compact containment in the given domains. -/
def FlowMicroscopic {ι : Type*} (l : Filter ι) (D : ι → FlowDomain)
    (η : ι → ℝ) (center scale σ : ι → ℂ) (v : ℂ) : Prop :=
  ‖v‖ = 1 ∧ (∀ᶠ i in l, scale i ≠ 0 ∧ σ i ≠ 0) ∧ Tendsto σ l (𝓝 0) ∧
  TendstoLocallyUniformlyOn l dist
    (fun i => {u | σ i * u ∈ (D i).chartDomain ∧ scale i ≠ 0})
    (fun i u => ((D i).W (σ i * u) - center i) / scale i) univ id ∧
  TendstoLocallyUniformlyOn l dist
    (fun i => {u | σ i * u ∈ (D i).displacementDomain ∧ σ i ≠ 0 ∧ η i ≠ 0})
    (fun i u => (D i).Δ (σ i * u) / (σ i * (η i : ℂ))) univ (fun _ => v)

/-- The principal logarithm agrees with the small branch at 1. -/
def flowPhi (u : ℂ) : ℂ := if u = 0 then 1 else u / Complex.log (1 + u)

def flowPsi (u : ℂ) : ℂ :=
  -(∫ t : ℝ in (0 : ℝ)..1,
    (t : ℂ) * deriv flowPhi u / (1 + (t : ℂ) * u) -
      (t : ℂ)^2 * flowPhi u / (2 * (1 + (t : ℂ) * u)^2))

/-- The coefficient of ω in the disk coordinate or the cylinder lift. -/
def flowTimeForm (η : ℝ) (Δ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (η : ℂ) * (flowPhi (deriv Δ z) / Δ z + flowPsi (deriv Δ z) * iteratedDeriv 2 Δ z)

/-- The reciprocal vector field in the original coordinate. -/
def flowField (η : ℝ) (Δ : ℂ → ℂ) (z : ℂ) : ℂ :=
  if Δ z = 0 then 0 else (flowTimeForm η Δ z)⁻¹

/-- The vector field in the compactifying plane coordinate. The field at the
exponential origin, when adjoined, has value zero. -/
def flowCoordinateField (D : FlowDomain) (η : ℝ) (u : ℂ) : ℂ :=
  match D with
  | .disk .. => flowField η D.Δ u
  | .cylinder _ => D.exponentialFactor * u * flowField η D.Δ (D.representative u)

/-- The coefficient of ω in the compactifying coordinate, away from its poles. -/
def flowCoordinateForm (D : FlowDomain) (η : ℝ) (u : ℂ) : ℂ :=
  match D with
  | .disk .. => flowTimeForm η D.Δ u
  | .cylinder _ => flowTimeForm η D.Δ (D.representative u) / (D.exponentialFactor * u)

def flowFormArea (D : FlowDomain) (η : ℝ) : Measure ℂ :=
  Measure.map D.project ((planeArea.restrict D.flatRepresentatives).withDensity
    (fun z => ENNReal.ofReal (‖flowTimeForm η D.Δ z‖ ^ 2)))

def flowCapLength (ω : ℂ → ℂ) (γ : ℝ → ℂ) : ℝ :=
  ∫ t : ℝ in (0 : ℝ)..1, ‖ω (γ t)‖ * ‖deriv γ t‖

/-- E is the sum of the integrals of |ω| over the cap circles. -/
def flowBoundaryLength (D : FlowDomain) (η : ℝ) : ℝ :=
  ∑' c : D.capIndices, flowCapLength (flowTimeForm η D.Δ) (D.capLift c.val)

def flowSegment (Δ : ℂ → ℂ) (z : ℂ) (t : ℝ) : ℂ :=
  z + (t : ℂ) * Δ z

def flowStepErrorDomain (D : FlowDomain) : Set ℂ :=
  {z ∈ D.omegaLift | ∀ t ∈ Icc 0 1,
    flowSegment D.Δ z t ∈ D.displacementDomain ∧ D.Δ (flowSegment D.Δ z t) ≠ 0}

/-- The definition on the regular segment. Holomorphic extension is a
subsequent result. -/
def flowStepError (η : ℝ) (Δ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (∫ t : ℝ in (0 : ℝ)..1, flowTimeForm η Δ (flowSegment Δ z t) * Δ z) - (η : ℂ)

def flowPoint (t v : ℝ) : ℂ := (t : ℂ) + (v : ℂ) * Complex.I

def flowClosedSquare (M : ℝ) : Set ℂ := {w | |w.re| ≤ M ∧ |w.im| ≤ M}

def flowInitialChart (σ : ℂ) (inverse : ℂ → ℂ) (w : ℂ) : ℂ := σ * inverse w

def flowGraphOffset (D : FlowDomain) (z : ℂ) : Prop :=
  match D with
  | .disk .. => True
  | .cylinder C => |z.re - C.x₀ z.im| < 1 / 3

/-- A primitive at the microscopic scale and the inverse defined on an open
neighborhood of the closed square. The injectivity is in Ω itself. -/
def FlowInitialSquare (D : FlowDomain) (η M : ℝ) (σ : ℂ)
    (p : ℂ → ℂ) (U : Set ℂ) (inverse : ℂ → ℂ) : Prop :=
  let Φ₀ := flowInitialChart σ inverse
  0 < M ∧ σ ≠ 0 ∧ p 0 = 0 ∧ HolomorphicOn (disk 0 (4 * M)) p ∧
  (∀ u ∈ disk 0 (4 * M), σ * u ∈ D.omegaLift ∧ D.Δ (σ * u) ≠ 0 ∧
    HasDerivAt p (σ * flowTimeForm η D.Δ (σ * u)) u) ∧
  InjOn p (disk 0 (3 * M)) ∧ IsOpen U ∧ flowClosedSquare M ⊆ U ∧
  HolomorphicOn U inverse ∧ MapsTo inverse U (disk 0 (3 * M)) ∧
  (∀ w ∈ U, p (inverse w) = w) ∧
  MapsTo Φ₀ U D.omegaLift ∧ InjOn (D.project ∘ Φ₀) U ∧
  ∀ w ∈ U, HasDerivAt Φ₀ (flowField η D.Δ (Φ₀ w)) w ∧ flowGraphOffset D (Φ₀ w)

def FlowInverseConvergence {ι : Type*} (l : Filter ι) (M : ℝ)
    (U : ι → Set ℂ) (inverse : ι → ℂ → ℂ) (v : ℂ) : Prop :=
  ∀ n : ℕ, TendstoLocallyUniformlyOn l dist U (fun i => iteratedDeriv n (inverse i))
    (flowClosedSquare M) (iteratedDeriv n (fun w => v * w))

def flowTransversalHeights (M : ℝ) : Set ℝ := Icc (-M / 2) (M / 2)

def flowTransversal (Φ₀ : ℂ → ℂ) (v : ℝ) : ℂ := Φ₀ (flowPoint 0 v)

def flowTransversalSet (D : FlowDomain) (M : ℝ) (Φ₀ : ℂ → ℂ) : Set ℂ :=
  (D.project ∘ flowTransversal Φ₀) '' flowTransversalHeights M

/-- The pre-halving interval is open, of length M/10, with its endpoints
strictly inside the transversal. -/
def FlowReturnInterval (M a b : ℝ) : Prop :=
  -(M / 2) < a ∧ a < b ∧ b < M / 2 ∧ b - a = M / 10

/-- A first common return at one index. The flow is in the compactifying
coordinate, so equality and absence of earlier returns hold on the cylinder
itself in the cylinder case. -/
def FlowFirstReturn (D : FlowDomain) (η M a b T δ : ℝ) (Φ₀ : ℂ → ℂ)
    (φ : ℝ → ℂ → ℂ) : Prop :=
  FlowReturnInterval M a b ∧ M / 2 ≤ T ∧
  ∀ v ∈ Ioo a b,
    let c := fun t => φ t (D.project (flowTransversal Φ₀ v))
    c 0 = D.project (flowTransversal Φ₀ v) ∧
    MapsTo c (Icc 0 T) D.omega ∧
    (∀ t ∈ Icc 0 T, HasDerivWithinAt c (flowCoordinateField D η (c t)) (Icc 0 T) t) ∧
    (∀ t ∈ Ioo 0 T, c t ∉ flowTransversalSet D M Φ₀) ∧
    v + δ ∈ flowTransversalHeights M ∧ c T = D.project (flowTransversal Φ₀ (v + δ))

def flowHalvedInterval (a b : ℝ) : Set ℝ :=
  Ioo ((3 * a + b) / 4) ((a + 3 * b) / 4)

def flowRectangle (M a b T : ℝ) : Set ℂ :=
  {w | w.re ∈ Ioo (-(M / 16)) (T + M / 16) ∧ w.im ∈ flowHalvedInterval a b}

def flowSamplingSquare (M a b : ℝ) : Set ℂ :=
  {w | |w.re| < M / 200 ∧ |w.im - (a + b) / 2| < M / 200}

def FlowRectangleEdges (D : FlowDomain) (M a b T δ : ℝ) (J : ℤ)
    (Φ₀ Φ : ℂ → ℂ) : Prop :=
  (match D with | .disk .. => J = 0 | .cylinder _ => |J| ≤ 1) ∧
  (∀ w, |w.re| < M / 16 → w.im ∈ flowHalvedInterval a b → Φ w = Φ₀ w) ∧
  ∀ w, |w.re - T| < M / 16 → w.im ∈ flowHalvedInterval a b →
    Φ w = Φ₀ (w - (T : ℂ) + (δ : ℂ) * Complex.I) + (J : ℂ)

/-- The extended rectangle with the left-normalized lift and the two
injectivity pieces that give multiplicity at most two. -/
def FlowExtendedRectangle (D : FlowDomain) (η M a b T δ : ℝ) (J : ℤ)
    (Φ₀ Φ : ℂ → ℂ) (φ : ℝ → ℂ → ℂ) : Prop :=
  let R := flowRectangle M a b T
  let middle : Set ℂ := {w | w.re ∈ Ico 0 T}
  HolomorphicOn R Φ ∧ MapsTo Φ R D.omegaLift ∧
  (∀ w ∈ R, HasDerivAt Φ (flowField η D.Δ (Φ w)) w) ∧
  (∀ t ∈ Icc 0 T, ∀ v ∈ flowHalvedInterval a b,
    D.project (Φ (flowPoint t v)) = φ t (D.project (flowTransversal Φ₀ v))) ∧
  InjOn (D.project ∘ Φ) (R ∩ middle) ∧ InjOn (D.project ∘ Φ) (R \ middle) ∧
  FlowRectangleEdges D M a b T δ J Φ₀ Φ

section BindingTypes

abbrev flowLift_type := type_of% (@flowLift)
abbrev diskFlowSize_type := type_of% (@diskFlowSize)
abbrev diskFlowCapMinimum_type := type_of% (@diskFlowCapMinimum)
abbrev positiveFlowSteps_type := type_of% (@positiveFlowSteps)
abbrev DiskFlowInput_type := type_of% (@DiskFlowInput)
abbrev CylinderFlowInput_type := type_of% (@CylinderFlowInput)
abbrev FixedCylinderFlowInput_type := type_of% (@FixedCylinderFlowInput)
abbrev SuccessiveCylinderFlowInput_type := type_of% (@SuccessiveCylinderFlowInput)
abbrev FlowDomain_type := type_of% (@FlowDomain)
abbrev FlowDomain_value : FlowDomain_type := FlowDomain
abbrev FlowDomain.W_type := type_of% (@FlowDomain.W)
abbrev FlowDomain.Δ_type := type_of% (@FlowDomain.Δ)
abbrev FlowDomain.lift_type := type_of% (@FlowDomain.lift)
abbrev FlowDomain.τ_type := type_of% (@FlowDomain.τ)
abbrev FlowDomain.chartDomain_type := type_of% (@FlowDomain.chartDomain)
abbrev FlowDomain.displacementDomain_type := type_of% (@FlowDomain.displacementDomain)
abbrev FlowDomain.omegaLift_type := type_of% (@FlowDomain.omegaLift)
abbrev FlowDomain.finiteEnds_type := type_of% (@FlowDomain.finiteEnds)
abbrev FlowDomain.capHeights_type := type_of% (@FlowDomain.capHeights)
abbrev FlowDomain.filledEnds_type := type_of% (@FlowDomain.filledEnds)
abbrev FlowDomain.endSign_type := type_of% (@FlowDomain.endSign)
abbrev FlowDomain.coordinateSign_type := type_of% (@FlowDomain.coordinateSign)
abbrev FlowDomain.exponentialFactor_type := type_of% (@FlowDomain.exponentialFactor)
abbrev FlowDomain.project_type := type_of% (@FlowDomain.project)
abbrev FlowDomain.representative_type := type_of% (@FlowDomain.representative)
abbrev FlowDomain.omega_type := type_of% (@FlowDomain.omega)
abbrev FlowDomain.capIndices_type := type_of% (@FlowDomain.capIndices)
abbrev FlowDomain.capLift_type := type_of% (@FlowDomain.capLift)
abbrev FlowDomain.caps_type := type_of% (@FlowDomain.caps)
abbrev FlowDomain.filledPoints_type := type_of% (@FlowDomain.filledPoints)
abbrev FlowDomain.compactification_type := type_of% (@FlowDomain.compactification)
abbrev FlowDomain.flatRepresentatives_type := type_of% (@FlowDomain.flatRepresentatives)
abbrev FlowDomain.flatArea_type := type_of% (@FlowDomain.flatArea)
abbrev FlowDomain.derivativeWeight_type := type_of% (@FlowDomain.derivativeWeight)
abbrev FlowMicroscopic_type := type_of% (@FlowMicroscopic)
abbrev flowPhi_type := type_of% (@flowPhi)
abbrev flowPsi_type := type_of% (@flowPsi)
abbrev flowTimeForm_type := type_of% (@flowTimeForm)
abbrev flowField_type := type_of% (@flowField)
abbrev flowCoordinateField_type := type_of% (@flowCoordinateField)
abbrev flowCoordinateForm_type := type_of% (@flowCoordinateForm)
abbrev flowFormArea_type := type_of% (@flowFormArea)
abbrev flowCapLength_type := type_of% (@flowCapLength)
abbrev flowBoundaryLength_type := type_of% (@flowBoundaryLength)
abbrev flowSegment_type := type_of% (@flowSegment)
abbrev flowStepErrorDomain_type := type_of% (@flowStepErrorDomain)
abbrev flowStepError_type := type_of% (@flowStepError)
abbrev flowPoint_type := type_of% (@flowPoint)
abbrev flowClosedSquare_type := type_of% (@flowClosedSquare)
abbrev flowInitialChart_type := type_of% (@flowInitialChart)
abbrev flowGraphOffset_type := type_of% (@flowGraphOffset)
abbrev FlowInitialSquare_type := type_of% (@FlowInitialSquare)
abbrev FlowInverseConvergence_type := type_of% (@FlowInverseConvergence)
abbrev flowTransversalHeights_type := type_of% (@flowTransversalHeights)
abbrev flowTransversal_type := type_of% (@flowTransversal)
abbrev flowTransversalSet_type := type_of% (@flowTransversalSet)
abbrev FlowReturnInterval_type := type_of% (@FlowReturnInterval)
abbrev FlowFirstReturn_type := type_of% (@FlowFirstReturn)
abbrev flowHalvedInterval_type := type_of% (@flowHalvedInterval)
abbrev flowRectangle_type := type_of% (@flowRectangle)
abbrev flowSamplingSquare_type := type_of% (@flowSamplingSquare)
abbrev FlowRectangleEdges_type := type_of% (@FlowRectangleEdges)
abbrev FlowExtendedRectangle_type := type_of% (@FlowExtendedRectangle)

end BindingTypes

end YeChenII.RtFlowDataSpec
