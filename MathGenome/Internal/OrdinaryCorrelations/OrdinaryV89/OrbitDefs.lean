import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrbitDefs
import Mathlib.Topology.Order.Compact

open scoped BigOperators ENNReal

namespace OrdinaryV89.OrbitDefs

abbrev IntegerInterval := OrdinaryV89.IntegerInterval
abbrev intervalIndices := OrdinaryV89.IntegerInterval.indices
abbrev IntervalPartition := OrdinaryV89.IntervalPartition
abbrev SublinearPartitionCount := OrdinaryV89.SublinearPartitionCount
noncomputable abbrev orbitAverage := @OrdinaryV89.orbitAverage
noncomputable abbrev piecewiseAverageENNReal := @OrdinaryV89.piecewiseAverageENNReal
noncomputable abbrev piecewiseAverage := @OrdinaryV89.piecewiseAverage
universe u

abbrev O := OrdinaryV89.O.{u}
abbrev M := OrdinaryV89.M.{u}

end OrdinaryV89.OrbitDefs

namespace OrdinaryV89

theorem piecewiseAverageENNReal_agreement :
    OrbitDefsSpec.piecewiseAverageENNRealAgreementStatement := by
  intro Y T a G N P hN hbounded
  let term (I : IntegerInterval) (y : Y) : ℝ :=
    ‖∑ n ∈ I.indices, a n * G n ((T^[n - I.lower]) y)‖
  have hrow (I : IntegerInterval) (hI : I ∈ P.intervals) :
      (⨆ y : Y, ENNReal.ofReal (term I y)) ≠ ∞ := by
    obtain ⟨C, hC⟩ := hbounded I hI
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top <|
      iSup_le fun y => ENNReal.ofReal_le_ofReal (hC (Set.mem_range_self y))
  have hfinite : piecewiseAverageENNReal T a G P ≠ ∞ :=
    ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr hrow) (by exact_mod_cast hN.ne')
  have hreal : (piecewiseAverageENNReal T a G P).toReal = piecewiseAverage T a G P := by
    change ((∑ I ∈ P.intervals, ⨆ y : Y, ENNReal.ofReal (term I y)) / (N : ℝ≥0∞)).toReal =
      (∑ I ∈ P.intervals, ⨆ y : Y, term I y) / (N : ℝ)
    rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_sum hrow]
    congr 1
    apply Finset.sum_congr rfl
    intro I _
    rw [ENNReal.toReal_iSup (fun y : Y => ENNReal.ofReal_ne_top (r := term I y))]
    have hn (y : Y) : 0 ≤ term I y := norm_nonneg _
    simp only [ENNReal.toReal_ofReal (hn _)]
  rw [← hreal, ENNReal.ofReal_toReal hfinite]

theorem boundedOrbitRows_of_continuous : OrbitDefsSpec.boundedOrbitRowsOfContinuousStatement := by
  intro Y _ _ T hT a G hG I
  have hrow : Continuous (fun y : Y =>
      ∑ n ∈ I.indices, a n * G n ((T^[n - I.lower]) y)) := by
    exact continuous_finsetSum _ fun n _ =>
      continuous_const.mul ((hG n).comp (hT.iterate _))
  exact (isCompact_range hrow.norm).bddAbove

end OrdinaryV89
