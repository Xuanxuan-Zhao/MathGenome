import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRealize

open Filter Metric Set

namespace YeChenII.FlowLocalSpec

open RtFlowDataSpec RtCylDataSpec RtTwoSpec LimitSpec

/-- A selected limit in which a single positive iterate at each index and offset
works uniformly on the closed disk. The finite representative specifies the
domain of the inverse affine chart in the conjugacy. -/
def LocalTranslations {ι : Type*} (l : Filter ι) (f : ι → DiskSpec.S → DiskSpec.S)
    (center scale : ι → ℂ) (v : ℂ) (R₁ : ℝ) : Prop :=
  ∃ (c : ℂ) (j : ι → ℝ → ℕ) (l' : Filter ι), l' ≤ l ∧ l'.NeBot ∧
    (∀ᶠ i in l', scale i ≠ 0 ∧ ∀ s : ℝ, |s| < 2 → 0 < j i s) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ i in l', ∀ s : ℝ, |s| < 2 →
      ∀ u ∈ closedBall c R₁, ∃ z : ℂ,
        (f i)^[j i s] (DiskSpec.sphereFinite (center i + scale i * u)) =
          DiskSpec.sphereFinite (center i + scale i * z) ∧
        ‖z - u - (s : ℂ) * v‖ < ε

/-- Lemma 7.1(i), with the affine chart given by its center and scale. -/
def flowLocalDisk_type : Prop :=
  ∀ {ι : Type*} (l : Filter ι) [l.NeBot] (f : ι → DiskSpec.S → DiskSpec.S)
    (h : ι → ℕ) (W Δ : ι → ℂ → ℂ) (η : ι → ℝ) (center scale σ : ι → ℂ)
    (v : ℂ) (R₁ : ℝ),
    DiskFlowInput l f h W Δ η →
    FlowMicroscopic l (fun i => .disk (W i) (Δ i)) η center scale σ v →
    0 < R₁ → LocalTranslations l f center scale v R₁

/-- Lemma 7.1(ii) for the fixed-map limit of Section 6, with θ = η. -/
def flowLocalFixedCylinder_type : Prop :=
  ∀ (f : AffineReturnMap) (u : Option FreeUltrafilter)
    (r : ℕ → CylinderReturn) (C : ℕ → CylinderData) (η : ℕ → ℝ)
    (mStar : ℝ → ℝ) (center scale σ : ℕ → ℂ) (v : ℂ) (R₁ : ℝ),
    let l := fixedReturnFilter u
    FixedCylinderFlowInput f u r C η mStar →
    FlowMicroscopic l (fun i => .cylinder (C i)) η center scale σ v →
    0 < R₁ → LocalTranslations l (fun _ => f.map.val) center scale v R₁

/-- Lemma 7.1(ii) for the successive limit of Section 6, with θ = η. -/
def flowLocalSuccessiveCylinder_type : Prop :=
  ∀ (f : ℕ → AffineReturnMap) (outer inner : FreeUltrafilter)
    (r : ℕ × ℕ → CylinderReturn) (C : ℕ × ℕ → CylinderData) (η : ℕ × ℕ → ℝ)
    (mStar : ℝ → ℝ) (center scale σ : ℕ × ℕ → ℂ) (v : ℂ) (R₁ : ℝ),
    let l := successiveReturnFilter outer inner
    SuccessiveCylinderFlowInput f outer inner r C η mStar →
    FlowMicroscopic l (fun i => .cylinder (C i)) η center scale σ v →
    0 < R₁ → LocalTranslations l (fun i => (f i.1).map.val) center scale v R₁

end YeChenII.FlowLocalSpec
