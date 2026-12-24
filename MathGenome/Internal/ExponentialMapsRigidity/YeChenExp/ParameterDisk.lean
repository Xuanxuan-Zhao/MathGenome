import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.RepellingDisk
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.JuliaPlane
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.VelocityField
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Standing

open Metric Set

namespace YeChenExp

/-- Each base parameter in a relatively compact disk free of hyperbolic
parameters has full Julia set, repelling cycles, and an invariant line field. -/
theorem standing_on_relatively_compact_disk
    (a : ℂ) (r : ℝ) (hr : 0 < r) (hclosed : closedBall a r ⊆ ({0} : Set ℂ)ᶜ)
    (hNoHyperbolic : ∀ c : Parameter, (c : ℂ) ∈ ball a r → ¬ Hyperbolic c)
    (c : ℂ) (hc : c ∈ ball a r) : ∃ μ : ℂ → ℂ, Standing c μ := by
  have hc₀ : c ≠ 0 := hclosed (ball_subset_closedBall hc)
  have hrep := periodicPoints_repelling_on_disk a r hr hclosed hNoHyperbolic
  have hJ := julia_eq_univ_of_all_periodic_repelling c hc₀ (hrep c hc)
  obtain ⟨h, _, hhol, hbij, _, horbit, _⟩ :=
    periodicMotion a r hr (closure_ball_subset_closedBall.trans hclosed) hrep c hc
  have hm : Specs.YeChenExp.MotionQuotients.IsPeriodicMotion (ball a r) c h :=
    ⟨hhol, hbij⟩
  obtain ⟨_, ν, _, _, _, _, _, _, _, hline⟩ :=
    motionVelocity_lineField a r c h hc hc₀ (hrep c hc) hm horbit
  exact ⟨fun z => ν z / (‖ν z‖ : ℂ), hc₀, hJ, hrep c hc, hline⟩

/-- Restricting to a smaller disk centered at the chosen parameter gives the
same conclusion on disks whose closure may meet zero. -/
theorem standing_on_disk
    (a : ℂ) (r : ℝ) (hsub : ball a r ⊆ ({0} : Set ℂ)ᶜ)
    (hNoHyperbolic : ∀ c : Parameter, (c : ℂ) ∈ ball a r → ¬ Hyperbolic c)
    (c : ℂ) (hc : c ∈ ball a r) : ∃ μ : ℂ → ℂ, Standing c μ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_ball c hc
  have hclosed : closedBall c (ε / 2) ⊆ ball a r :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  have hsmall : ball c (ε / 2) ⊆ ball a r := ball_subset_closedBall.trans hclosed
  have hr : 0 < ε / 2 := half_pos hε
  exact standing_on_relatively_compact_disk c (ε / 2) hr (hclosed.trans hsub)
    (fun d hd => hNoHyperbolic d (hsmall hd)) c (mem_ball_self hr)

end YeChenExp
