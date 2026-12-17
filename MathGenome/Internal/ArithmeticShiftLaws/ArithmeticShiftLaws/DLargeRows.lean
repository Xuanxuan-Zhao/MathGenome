import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DLargeRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.LargePrimeRows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.LargePrimeBlocks

open scoped BigOperators ComplexConjugate

namespace ArithmeticShiftLaws.DLargeRows

open ComplexShiftLimits.Companion
open DLargeRowsSpec

noncomputable section

abbrev coefficient : coefficientType := @TwoScaleDataSpec.recoveryWeight
abbrev fullCorrelation : fullCorrelationType := @TwoScaleDataSpec.fullCorrelation
abbrev blockMoment : blockMomentType := @TwoScaleDataSpec.blockMoment

theorem coefficientPeriodOne : coefficientPeriodOneStatement := by
  intro k v A d hd q i y
  have hp : d.period.val = 1 := congrArg PNat.val hd
  let : NeZero d.period.val := ⟨d.period.property.ne'⟩
  have hrep (r : ZMod d.period.val) :
      OrdinaryV89.AffineRecords.positiveRepresentative d.period r = 1 := by
    have hr : r.val < 1 := hp ▸ ZMod.val_lt r
    simp [OrdinaryV89.AffineRecords.positiveRepresentative, show r.val = 0 by omega, hp]
  simp only [coefficientValue, hrep]

theorem periodicWeight : periodicWeightStatement := by
  intro k d₀ h ψ hinjective hzero
  let d : OrdinaryV89.AffineModelSpec.CorrelationData k :=
    { shifts := h
      distinct := hinjective
      first_zero := hzero
      weight := fun n => AArrayDataSpec.weightAt ψ (n : ℤ)
      oneBounded := fun n _ => by
        unfold AArrayDataSpec.weightAt ArrayDataSpec.weightAt
        exact (ψ _).property
      period := d₀
      periodic := fun n _ => by
        let : NeZero d₀.val := ⟨d₀.property.ne'⟩
        have hn : (((n + d₀.val : ℕ) : ℤ) : ZMod d₀.val) = ((n : ℤ) : ZMod d₀.val) := by
          simp
        unfold AArrayDataSpec.weightAt ArrayDataSpec.weightAt
        simp only [hn] }
  refine ⟨d, rfl, rfl, fun _ => rfl, ?_⟩
  intro z
  let : NeZero d₀.val := ⟨d₀.property.ne'⟩
  let r := OrdinaryV89.ProfiniteInt.residue d₀.val z
  change ArrayDataSpec.weightAt ψ ((OrdinaryV89.AffineRecords.positiveRepresentative d₀ r : ℕ) : ℤ) =
    ArrayDataSpec.weightAt ψ (r.val : ℤ)
  unfold OrdinaryV89.AffineRecords.positiveRepresentative
  split_ifs with hr
  · unfold ArrayDataSpec.weightAt
    simp [hr]
  · rfl

theorem backgroundMeasurable : backgroundMeasurableStatement :=
  RecoverArray.backgroundMeasurable

theorem recoverCorrelation : recoverCorrelationStatement :=
  RecoverArray.recoverCorrelation

theorem lowerCorrelation : lowerCorrelationStatement :=
  LargePrimeRows.lowerCorrelation

theorem largePrimeBlocks : largePrimeBlocksStatement :=
  LargePrimeBlocks.largePrimeBlocks

theorem dense : denseStatement := by
  intro k hk h d₀ hinjective hzero
  obtain ⟨C, P₀, hC, hblocks⟩ := largePrimeBlocks hk h d₀ hinjective hzero
  refine ⟨C, P₀, hC, ?_⟩
  intro v A d hshifts hperiod
  obtain ⟨hbound, hmoment⟩ := hblocks A d hshifts hperiod
  refine ⟨hbound, ?_⟩
  intro e B Aux _ P J ν D M γ hγ hne hsuccess
  exact hmoment D γ hne hsuccess.2.1 (lowerCorrelation e A d B Aux P J ν D M γ hγ hsuccess)

end

end ArithmeticShiftLaws.DLargeRows
