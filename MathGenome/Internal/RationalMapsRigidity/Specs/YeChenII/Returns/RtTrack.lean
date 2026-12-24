import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtCylData

noncomputable section

open Set Filter Metric
open scoped Topology

namespace YeChenII.RtTrackSpec

open RtCylDataSpec
open RtTwoSpec (TwoReturnConvergence normalizedReturn returnStep)
open DiskSpec (finiteChart)

/-- The two locally uniform limits in the initial displacement chart. -/
abbrev TwoReturnInput {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn) : Prop :=
  TwoReturnConvergence l (fun i => (r i).affineMap.map.val)
    (fun i => (r i).h) (fun i => (r i).k) (fun i => (r i).p)

/-- The normalized long displacement is little-o of the positive tolerance
on every fixed compact disk. -/
def SlowLongReturn {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (τ : ι → ℝ) : Prop :=
  Tendsto τ l (𝓝 0) ∧ (∀ᶠ i in l, 0 < τ i) ∧
    ∀ R : ℝ, ∀ ε > 0, ∀ᶠ i in l, ∀ u ∈ closedBall (0 : ℂ) R,
      ‖normalizedReturn (r i).affineMap.map.val (r i).h (r i).p
        (returnStep (r i).affineMap.map.val (r i).k (r i).p) u - u‖ ≤ ε * τ i

/-- The fixed-time statements in the initial displacement chart. -/
def TrackConvergence {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn)
    (T : ι → CylinderTrajectory) : Prop :=
  (∀ B > 0, ∀ᶠ i in l, Icc (-B) B ⊆ (T i).time.interior) ∧
    ∀ B > 0, ∀ ε > 0, ∀ᶠ i in l, ∀ t ∈ Icc (-B) B,
      ‖((T i).w t - (r i).p) / (r i).displacement (r i).p -
        Complex.I * (t : ℂ)‖ < ε ∧
      ‖(T i).d (r i) t / (r i).displacement (r i).p - 1‖ < ε

/-- The normalized velocity in the displacement chart at the current center. -/
def normalizedDisplacement (r : CylinderReturn) (w u : ℂ) : ℂ :=
  r.displacement (w + r.displacement w * u) / r.displacement w

/-- An absolute Koebe bound applies at every center satisfying the weak
radius and derivative tests, in particular along the curve and at its ends. -/
def Distortion : Prop :=
  ∃ C α₀ : ℝ, 0 < C ∧ 0 < α₀ ∧
    ∀ (r : CylinderReturn) (α : ℝ) (w : ℂ), 0 < α → α < α₀ →
      r.displacement w ≠ 0 →
      ‖r.displacement w‖ ≤ α * r.radius w →
      ‖deriv r.displacement w‖ ≤ α →
      ∀ u ∈ closedBall (0 : ℂ) 100,
        r.iterate r.k (w + r.displacement w * u) ∈ finiteChart.source ∧
        ‖normalizedDisplacement r w u - 1‖ ≤ C * α ∧
        ‖deriv (normalizedDisplacement r w) u‖ ≤ C * α

def StoppedTrack : Prop :=
  ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ {ι : Type*} (l : Filter ι) (r : ι → CylinderReturn) (τ : ι → ℝ),
      TwoReturnInput l r → SlowLongReturn l r τ →
      ∀ α : ℝ, 0 < α → α < α₀ →
        ∃ T : ι → CylinderTrajectory,
          (∀ᶠ i in l, StoppedCylinderCurve (r i) α (τ i) (T i) ∧
            CylinderStopEndpoints (r i) α (τ i) (T i)) ∧
          TrackConvergence l r T

end YeChenII.RtTrackSpec
