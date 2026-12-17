import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.AArrayData
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayData
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ArithDefs

namespace ArithmeticShiftLaws.AArrayData

open AArrayDataSpec
open ComplexShiftLimits.Companion

noncomputable section

abbrev PeriodicWeight := ArrayData.PeriodicWeight
abbrev weightAt := @ArrayData.weightAt
abbrev weightedCorrelation := @ArrayData.weightedCorrelation
abbrev dilationError := ArrayData.dilationError
abbrev ArrayHypothesis := @ArrayData.ArrayHypothesis
abbrev TransferHypotheses := @ArrayData.TransferHypotheses
abbrev firstSite := @ArrayData.firstSite
abbrev windowAverage := ArrayData.windowAverage
abbrev firstWindowAverage := @ArrayData.firstWindowAverage

theorem weightAt_periodic : weightAtPeriodicStatement :=
  ArrayData.weightAtPeriodic

theorem weightAt_zero : weightAtZeroStatement :=
  ArrayData.weightAtZero

/-- Reading back a letter at its positive representative recovers that letter. -/
theorem weightAt_representative : weightAtRepresentativeStatement := by
  intro d ψ r
  have hr : 0 < r.val := r.property.1
  rcases lt_or_eq_of_le r.property.2 with hlt | heq
  · have hval : (((r.val : ℤ) : ZMod (d : ℕ))).val = r.val := by
      rw [Int.cast_natCast, ZMod.val_natCast_of_lt hlt]
    unfold AArrayDataSpec.weightAt ArrayDataSpec.weightAt
    simp only [OrdinaryV89.AffineRecords.positiveRepresentative, hval,
      hr.ne', ite_false]
  · have hr' : r = ⟨(d : ℕ), d.property, le_rfl⟩ := Subtype.ext heq
    rw [hr', (weightAt_periodic ψ).eq, weightAt_zero]

theorem norm_weightAt_le_one : normWeightAtLeOneStatement := by
  intro d ψ n
  unfold AArrayDataSpec.weightAt ArrayDataSpec.weightAt
  exact (ψ _).property

/-- Every signed, disk-valued function of the prescribed period has a unique word. -/
theorem existsUnique_periodicWeight : existsUniquePeriodicWeightStatement := by
  intro d w hw hbound
  let ψ : PeriodicWeight d := fun r => ⟨w (r.val : ℤ), hbound _⟩
  refine ⟨ψ, ?_, ?_⟩
  · funext n
    let _ : NeZero (d : ℕ) := ⟨d.property.ne'⟩
    let r : ZMod (d : ℕ) := n
    let a := OrdinaryV89.AffineRecords.positiveRepresentative d r
    change w (a : ℤ) = w n
    have hcast : (a : ZMod (d : ℕ)) = r := by
      unfold a OrdinaryV89.AffineRecords.positiveRepresentative
      split
      · rename_i hr
        rw [ZMod.natCast_self, (ZMod.val_eq_zero r).mp hr]
      · exact ZMod.natCast_zmod_val r
    have hdiv : ((d : ℕ) : ℤ) ∣ n - (a : ℤ) :=
      (ZMod.intCast_eq_intCast_iff_dvd_sub (a : ℤ) n (d : ℕ)).mp (by simpa using hcast)
    obtain ⟨t, ht⟩ := hdiv
    have hn : n = (a : ℤ) + t * ((d : ℕ) : ℤ) := by
      rw [mul_comm, ← ht]
      omega
    exact ((congrArg w hn).trans ((hw.int_mul t) (a : ℤ))).symm
  · intro φ hφ
    funext r
    apply Subtype.ext
    change (φ r : ℂ) = w (r.val : ℤ)
    exact (weightAt_representative φ r).symm.trans (congrFun hφ _)

theorem mem_prefixIndices : memPrefixIndicesStatement :=
  OrdinaryV89.mem_prefixIndices

end

end ArithmeticShiftLaws.AArrayData
