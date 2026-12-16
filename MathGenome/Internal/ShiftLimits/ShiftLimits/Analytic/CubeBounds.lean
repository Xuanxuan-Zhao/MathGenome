import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Analytic.CubeBounds
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeConductor
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CubeDistance
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SharpHeight

namespace ShiftLimits.Analytic.CubeBounds

open OrdinaryV89

theorem localBounds : CubeBoundsSpec.localBoundsStatement := by
  intro j hj δ hδ
  obtain ⟨Q, Nq, hQ, hconductor⟩ := CubeConductor.boundedConductor j hj δ hδ
  obtain ⟨D, hD, Nd, hNd, hdistance⟩ :=
    CubeDistance.small_prime_distance_bound j (by omega) δ hδ
  refine ⟨Q, max Nq Nd, D, hQ, hNd.trans_le (le_max_right ..), hD, ?_⟩
  intro N f R a hN hf hmul hq hmean
  have hlevel : ((a.xi.level : ℕ) : ℝ) ≤ R := by
    rwa [← a.xi.primitive]
  exact ⟨hconductor N ((le_max_left ..).trans hN) a.xi.character a.xi.primitive
      f hf hmul a.tau R hlevel (fun _ => 0) (by simp) hmean,
    hdistance N f R a (fun _ => 0) ((le_max_right ..).trans hN) hf hmul hmean⟩

theorem weightedLocalBounds : CubeBoundsSpec.weightedLocalBoundsStatement := by
  intro j hj δ hδ
  obtain ⟨Q, Nq, hQ, hconductor⟩ := CubeConductor.boundedConductorOfFactorProduct j hj δ hδ
  obtain ⟨D, hD, Nd, hNd, hdistance⟩ :=
    CubeDistance.weighted_small_prime_distance_bound j (by omega) δ hδ
  refine ⟨Q, max Nq Nd, D, hQ, hNd.trans_le (le_max_right ..), hD, ?_⟩
  intro N f X a hN hf hmul hX hq hmean
  exact ⟨hconductor N ((le_max_left ..).trans hN) f hf hmul X hX a hq
      (fun _ => 0) (by simp) hmean,
    hdistance N f X a (fun _ => 0) ((le_max_right ..).trans hN) hX hf hmul hmean⟩

theorem heightBound : CubeBoundsSpec.heightBoundStatement := by
  intro j hj δ hδ
  obtain ⟨K, H₀, hK, hH₀, hheight⟩ := SharpHeight.heightOfFactorProduct j hj δ hδ
  exact ⟨K, H₀, hK, hH₀, fun N f X H a hf _ hH hHX hclose hmean =>
    hheight f X H a N (fun _ => 0) hf hH hHX hclose (by simp) hmean⟩

theorem fullDistanceBound : CubeBoundsSpec.fullDistanceBoundStatement :=
  CubeDistance.full_distance_bound

end ShiftLimits.Analytic.CubeBounds
