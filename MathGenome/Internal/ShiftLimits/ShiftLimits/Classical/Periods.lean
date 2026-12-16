import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.Periods
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApWordPeriod

namespace ShiftLimits.Classical.Periods

open OrdinaryV89

theorem leftCosetsPartition : Specs.Classical.Periods.leftCosetsPartition :=
  fun H => ApGroupOrders.leftCosetsPartition H

theorem rightCosetsPartition : Specs.Classical.Periods.rightCosetsPartition :=
  fun H => ApGroupOrders.rightCosetsPartition H

theorem orderOfDvdCard : Specs.Classical.Periods.orderOfDvdCard :=
  fun g => ApGroupOrders.orderOfDvdCard g

theorem orderOfMulOfCoprime : Specs.Classical.Periods.orderOfMulOfCoprime :=
  ApGroupOrders.orderOfMulOfCoprime

theorem existsOrderOfEqLcm : Specs.Classical.Periods.existsOrderOfEqLcm := by
  intro G _ _
  let : Fintype G := Fintype.ofFinite G
  exact ApGroupOrders.existsOrderOfEqLcm

theorem fieldSubgroupCyclic : Specs.Classical.Periods.fieldSubgroupCyclic := by
  intro K _ H _
  let : Fintype H := Fintype.ofFinite H
  rw [Monoid.lcm_orderOf_eq_exponent]
  exact ApGroupOrders.fieldSubgroupCyclic H

theorem cardDvdChoose : Specs.Classical.Periods.cardDvdChoose :=
  ApWordPeriod.cardDvdChoose

theorem chooseNeg : Specs.Classical.Periods.chooseNeg :=
  ApWordPeriod.chooseNeg

theorem chooseModEq : Specs.Classical.Periods.chooseModEq := by
  intro G _ _ k j n hj
  by_cases h : j = 0
  · simp [h]
  rw [add_comm n]
  exact ApWordPeriod.chooseModEq (G := G) k j n (Nat.pos_of_ne_zero h) hj

theorem wordPeriodic : Specs.Classical.Periods.wordPeriodic :=
  ApWordPeriod.wordPeriodic

end ShiftLimits.Classical.Periods
