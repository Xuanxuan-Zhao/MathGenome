import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.FlowShadow

noncomputable section

open Filter Set
open scoped Topology

namespace YeChenII.RtRealizeSpec

open RtFlowDataSpec RtFlowBoundsSpec FlowPeriodsSpec FlowStepSpec RtCompleteSpec FlowboxSpec
open FlowShadowSpec RtCylDataSpec Specs.YeChenII.FlowExist

/-- The two sources of the physical conjugacy, with the same displacement
and chart as the time rectangle. -/
def PhysicalReturnInput {ι : Type*} (l : Filter ι) (D : ι → FlowDomain)
    (η : ι → ℝ) (f : ι → DiskSpec.S → DiskSpec.S) (h k : ι → ℕ) : Prop :=
  (∃ W Δ : ι → ℂ → ℂ, D = (fun i => .disk (W i) (Δ i)) ∧
    DiskFlowInput l f h W Δ η) ∨
  (∃ (r : ι → CylinderReturn) (B : ι → CylinderData) (mStar : ℝ → ℝ),
    D = (fun i => .cylinder (B i)) ∧
    (∀ i, (r i).affineMap.map.val = f i ∧ (r i).h = h i ∧ (r i).k = k i) ∧
    CylinderFlowInput l r B η mStar)

/-- Realization of the lifted orbit by one positive physical iterate
for each offset, uniformly over the starting square. -/
def RealizedReturn (D : FlowDomain) (f : DiskSpec.S → DiskSpec.S) (h k : ℕ)
    (η M a b T δ C : ℝ) (J : ℤ) (Φ₀ Φ : ℂ → ℂ) : Prop :=
  let physicalChart := fun w => DiskSpec.sphereFinite (D.W (Φ₀ w))
  ∃ (e : ℝ → ℂ → ℂ) (j : ℝ → ℕ), ∀ s : ℝ, |s| < 2 →
    let m := ⌊(T + s) / η⌋₊
    0 < j s ∧ (j s : ℤ) = (m : ℤ) * h - J * k ∧
    DiskSpec.HolomorphicOn (flowSamplingSquare M a b) (e s) ∧
    ∀ w ∈ flowSamplingSquare M a b,
      let tEnd := w + (((m : ℝ) * η : ℝ) : ℂ) + e s w
      let wEnd := tEnd - (T : ℂ) + (δ : ℂ) * Complex.I
      ‖e s w‖ ≤ C * η ^ 2 * D.τ ∧
      D.lift^[m] (Φ w) = Φ tEnd ∧
      D.lift^[m] (Φ₀ w) = Φ₀ wEnd + (J : ℂ) ∧
      w ∈ flowClosedSquare (3 * M / 4) ∧ wEnd ∈ flowClosedSquare (3 * M / 4) ∧
      ‖wEnd - (w + (s : ℂ))‖ ≤ η + |δ| + C * η ^ 2 * D.τ ∧
      f^[j s] (physicalChart w) = physicalChart wEnd

def realizeFlowReturn_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (D : ι → FlowDomain)
    (f : ι → DiskSpec.S → DiskSpec.S) (h k : ι → ℕ)
    (η : ι → ℝ) (M : ℝ) (σ : ι → ℂ) (p inverse : ι → ℂ → ℂ) (U : ι → Set ℂ),
    10000 < M →
    PhysicalReturnInput l D η f h k →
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
        (∃ s : CylinderEnd, ∃ y : ℝ, B.heights.endpoint s = (y : EReal)) ∧
        B.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
        ((0 : ℝ) : EReal) < B.truncatedHeights.upper ∧
        (∃ m : ℝ, CylinderCaps B m) ∧ CylinderLiftOnStrip B) →
    ∃ C > 0, ∃ a b, FlowReturnInterval M a b ∧
      ∃ (F : ι → Field) (T δ : ι → ℝ),
        Tendsto δ l (𝓝 0) ∧
        Tendsto (fun i => η i + |δ i| + C * η i ^ 2 * (D i).τ) l (𝓝 0) ∧
        ∃ᶠ i in l,
          let Φ₀ := flowInitialChart (σ i) (inverse i)
          CompleteExtension (D i).compactification (flowCoordinateField (D i) (η i)) (F i) ∧
          |δ i| ≤ flowBoundaryLength (D i) (η i) ∧
          FlowFirstReturn (D i) (η i) M a b (T i) (δ i) Φ₀ (flow (F i)) ∧
          ∃ (J : ℤ) (Φ : ℂ → ℂ),
            FlowExtendedRectangle (D i) (η i) M a b (T i) (δ i) J Φ₀ Φ (flow (F i)) ∧
            RealizedReturn (D i) (f i) (h i) (k i) (η i) M a b (T i) (δ i) C J Φ₀ Φ

end YeChenII.RtRealizeSpec
