import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch14.SubharmonicDefinition
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.MeanComparison

open Metric D12Complex

namespace FourVolumeAnalysis.AN04.MeanComparison

variable {U : Set ℂ} {u : ℂ → ℝ}

theorem poissonDomination (hu : CircleSubmeanOn U u)
    {a : ℂ} {R : ℝ} (hR : 0 < R) (hU : closedBall a R ⊆ U) :
    ∀ z ∈ closedBall a R, u z ≤ diskPoissonExtension a R u z :=
  ((SubharmonicDefinition.subharmonicOn_iff_circleSubmeanOn U u).mpr hu).2.2 a R hR hU

theorem circleAverage_le (hu : CircleSubmeanOn U u)
    {a : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) (hU : closedBall a R ⊆ U) :
    Real.circleAverage u a r ≤ Real.circleAverage u a R := by
  rcases hrR.eq_or_lt with h | h
  · exact le_of_eq (congrArg (Real.circleAverage u a) h)
  have hR := hr.trans_lt h
  have hb := hu.2.1.mono (sphere_subset_closedBall.trans hU)
  obtain ⟨hc, hh, _⟩ := SubharmonicDefinition.diskPoissonExtension_solution a R u hR hb
  have hi : closedBall a r ⊆ ball a R := closedBall_subset_ball h
  have hs : sphere a r ⊆ closedBall a R :=
    (sphere_subset_closedBall.trans hi).trans ball_subset_closedBall
  calc
    Real.circleAverage u a r ≤ Real.circleAverage (diskPoissonExtension a R u) a r := by
      apply Real.circleAverage_mono ((hu.2.1.mono (hs.trans hU)).circleIntegrable hr)
        ((hc.mono hs).circleIntegrable hr)
      rw [abs_of_nonneg hr]
      exact fun z hz => poissonDomination hu hR hU z (hs hz)
    _ = diskPoissonExtension a R u a := MeanValueStrongPrinciple.circle_average_eq hh hr hi
    _ = Real.circleAverage u a R := SubharmonicDefinition.diskPoissonExtension_center a R u hR hb

theorem continuousOn_circleAverage (hu : ContinuousOn u U)
    {a : ℂ} {s : Set ℝ} (hs : ∀ r ∈ s, 0 ≤ r)
    (hU : ∀ r ∈ s, sphere a r ⊆ U) : ContinuousOn (Real.circleAverage u a) s := by
  refine Real.ContinuousOn.circleAverage (hu.mono ?_) hs
  intro z hz
  exact hU ‖z - a‖ hz (mem_sphere.mpr (dist_eq_norm z a))

end FourVolumeAnalysis.AN04.MeanComparison
