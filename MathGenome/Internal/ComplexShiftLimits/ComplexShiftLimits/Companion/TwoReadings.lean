import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.TwoReadings
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineTwoReadings
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineThinning

open OrdinaryV89

namespace ComplexShiftLimits.Companion.TwoReadings

open AffineCentreSpec AffineGroupsSpec AffineRecordCodeSpec AffineRecordAccessSpec
open AffineTwoReadingsSpec (address)

theorem addresses : TwoReadingsSpec.addressesStatement :=
  AffineTwoReadings.addresses

theorem reports : TwoReadingsSpec.reportsStatement :=
  AffineTwoReadings.reports

theorem recorded : TwoReadingsSpec.recordedStatement := by
  classical
  intro k v A R hR lam Y T₀ n i hi partition e y hy l
  have he := (Finset.mem_filter.mp hy.1).1
  have he₁ := ((AffineCentre.mem_divisorSet _ _ _ _).mp he).1.2
  have he₂ : (e.val : ℝ) ≤ 2 * T₀.val := by linarith [T₀.property]
  have he₀ : (0 : ℝ) ≤ e.val := Nat.cast_nonneg _
  have hiₙ : (i : ℝ) ≤ n := by exact_mod_cast hi
  have hi₀ : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have hj : probePosition (R.forms l) e (i : ℤ) = address e (i : ℤ) l := by
    rw [hR]
    exact (AffineTwoReadings.addresses e _ (shiftedResidue A (i : ℤ) y) l).1
  constructor
  · rw [AffineRecordCode.mem_rowPositions, hR]
    fin_cases l <;>
      norm_num [address, AffineTwoReadingsSpec.forms] <;>
      constructor <;> linarith [T₀.property]
  · have hc := AffinePartition.countOfDivisionGate partition R.forms _ T₀.val e he
      (shiftedResidue A (i : ℤ) y) hy.2 l
    have ht : affineValue (R.forms l) e (shiftedResidue A (i : ℤ) y) =
        (R.forms l).slope.val * A.prefixModel.z y + (address e (i : ℤ) l : ProfiniteInt) := by
      rw [← hj]
      push_cast [affineValue, shiftedResidue, probePosition]
      ring
    rwa [ht] at hc

theorem factors : TwoReadingsSpec.factorsStatement :=
  AffineTwoReadings.factors

theorem residues : TwoReadingsSpec.residuesStatement :=
  AffineTwoReadings.residues

theorem twoHit : TwoReadingsSpec.twoHitStatement :=
  AffineTwoReadings.twoHit

theorem samplingLaws : TwoReadingsSpec.samplingLawsStatement := by
  intro η hη hηsmall
  obtain ⟨Λ, hΛ, hsample⟩ := AffineThinning.samplingLaws η hη hηsmall
  refine ⟨Λ, hΛ, ?_⟩
  intro lam hlam massConstant hmass Ω mΩ model repeatFirst partitions hgroups
  obtain ⟨hbad, hreal, hcomplex⟩ := hsample lam hlam massConstant hmass model 2 (by decide)
    (AffineTwoReadingsSpec.forms repeatFirst) partitions hgroups
  exact ⟨hbad, hreal, hcomplex⟩

theorem zeroIntercept : TwoReadingsSpec.zeroInterceptStatement := by
  intro a p z hlt hz
  have hreal : (a.val : ℝ) < p.val := by exact_mod_cast hlt
  let Y := ((a.val : ℝ) + p.val) / 2
  exact AffineTwoReadings.zeroIntercept a Y p z (by dsimp [Y]; linarith)
    (by dsimp [Y]; linarith) hz

end ComplexShiftLimits.Companion.TwoReadings
