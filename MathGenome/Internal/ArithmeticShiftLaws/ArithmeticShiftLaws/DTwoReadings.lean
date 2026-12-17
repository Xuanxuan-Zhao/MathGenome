import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.DTwoReadings
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.TwoReadings

namespace ArithmeticShiftLaws.DTwoReadings

open OrdinaryV89 AffineGroupsSpec
open ComplexShiftLimits.Companion

theorem addresses : DTwoReadingsSpec.addressesStatement :=
  TwoReadings.addresses

theorem reports : DTwoReadingsSpec.reportsStatement :=
  TwoReadings.reports

theorem recorded : DTwoReadingsSpec.recordedStatement :=
  TwoReadings.recorded

theorem factors : DTwoReadingsSpec.factorsStatement :=
  TwoReadings.factors

theorem gatedArguments : DTwoReadingsSpec.gatedArgumentsStatement := by
  classical
  intro repeatFirst P K h T₀ partition e z he hgate
  have hhit : divisionHit partition (AffineTwoReadingsSpec.forms repeatFirst) e z := by
    by_contra hmiss
    simp [divisionGate, hmiss] at hgate
  choose p hpGroup hpCentre hpArgument using hhit.2
  refine ⟨⟨p, ?_, fun g => ⟨hpGroup g, hpCentre g, hpArgument g⟩⟩, ?_⟩
  · intro g g' heq
    by_contra hne
    exact Finset.disjoint_left.mp (partition.disjoint hne) (hpGroup g)
      (heq.symm ▸ hpGroup g')
  · exact AffinePartition.countOfDivisionGate partition _ K T₀ e he z hgate

theorem residues : DTwoReadingsSpec.residuesStatement :=
  TwoReadings.residues

theorem twoHit : DTwoReadingsSpec.twoHitStatement :=
  TwoReadings.twoHit

universe u

theorem samplingLaws : DTwoReadingsSpec.samplingLawsStatement.{u} :=
  TwoReadings.samplingLaws

theorem zeroIntercept : DTwoReadingsSpec.zeroInterceptStatement :=
  TwoReadings.zeroIntercept

end ArithmeticShiftLaws.DTwoReadings
