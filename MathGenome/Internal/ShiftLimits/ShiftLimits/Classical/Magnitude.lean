import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Magnitude
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.SingleSign

open Filter
open scoped Topology

namespace ShiftLimits.Classical.Magnitude

open OrdinaryV89
open OrdinaryV89.MagnitudeSpec (RealPeriodicUnitInterval)
open ShiftLimits.Classical.MagnitudeSpec

universe u

private theorem prefixAverage_eq_zero {f : ℕ → ℝ} (h : ∀ n, 0 < n → f n = 0) (N : ℕ) :
    radialPrefixAverage f N = 0 := by
  unfold radialPrefixAverage
  rw [Finset.sum_eq_zero, zero_div]
  exact fun n hn => h n (Finset.mem_Icc.mp hn).1

private theorem zero_periodic : RealPeriodicUnitInterval (fun _ => 0) :=
  ⟨fun _ => ⟨le_rfl, zero_le_one⟩, 1, Nat.one_pos, fun _ => rfl⟩

theorem divergent : divergentStatement := by
  intro b hb hm hs
  rcases hm with hm | hz
  · exact OrdinaryV89.Magnitude.divergent b hb hm hs
  · rw [funext (prefixAverage_eq_zero (f := fun n => ‖b n‖)
      (fun n hn => by rw [hz n hn, norm_zero]))]
    exact tendsto_const_nhds

theorem affineDivergent : affineDivergentStatement := by
  intro b hb hm hs L
  rcases hm with hm | hz
  · exact OrdinaryV89.AffineRadialLoss.affineAbsoluteMean b hb hm hs L
  · rw [funext (prefixAverage_eq_zero (f := fun n => ‖zeroExtend b (L.eval n)‖)
      (fun n _ => by rw [zeroExtend_of_zeroOnPositive b hz, norm_zero]))]
    exact tendsto_const_nhds

theorem truncation : truncationStatement := by
  intro b hb hm hs P K _ _
  exact OrdinaryV89.Magnitude.truncation b hb hm hs P K

theorem affineBound : affineBoundStatement :=
  OrdinaryV89.Magnitude.affineBound

theorem approximation : approximationStatement := by
  intro b hb hm ε hε
  rcases hm with hm | hz
  · exact OrdinaryV89.Magnitude.approximation b hb hm ε hε
  · refine ⟨fun _ => 0, zero_periodic, Eventually.of_forall fun N => ?_⟩
    rwa [prefixAverage_eq_zero (fun n hn => by simp [hz n hn]) N]

theorem affineApproximation : affineApproximationStatement := by
  intro b hb hm L ε hε
  rcases hm with hm | hz
  · exact OrdinaryV89.Magnitude.affineApproximation b hb hm L ε hε
  · refine ⟨fun _ => 0, zero_periodic, Eventually.of_forall fun N => ?_⟩
    rwa [prefixAverage_eq_zero (fun n _ => by simp [zeroExtend_of_zeroOnPositive b hz]) N]

theorem magnitudePrediction : magnitudePredictionStatement.{u} := by
  intro b hb hm hE k F L hL Y _ _ _ T hT hzero Φ a ha partitions hpart
  rcases hm with hm | hz
  · exact OrdinaryV89.SingleSign.magnitudePrediction b hb hm hE k F L hL
      Y T hT hzero Φ a ha partitions hpart
  · simp [zeroExtend_of_zeroOnPositive b hz, piecewiseAverage]

end ShiftLimits.Classical.Magnitude
