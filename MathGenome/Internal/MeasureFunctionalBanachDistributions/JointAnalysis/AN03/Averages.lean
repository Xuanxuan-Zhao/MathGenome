import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.Averages
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C01_06
import MathGenome.Internal.RealAnalysis.D11.Ch13.AveragesMaximalDefinition

noncomputable section
namespace JointAnalysis.AN03.Averages

theorem completion : Specs.JointAnalysis.AN03.Averages.completion := by
  intro d hd
  exact ⟨(C01_06.completion d).1, D11.Ch03.EuclideanRegularity.lebesgue_eq_volume d⟩

-- The total radius argument permits a right-hand limit at zero.
-- Only positive radii enter the supremum and the volume guarantee.

abbrev locallyIntegrable := @D11.Ch13.AveragesMaximalDefinition.locallyIntegrable

abbrev average := @D11.Ch13.AveragesMaximalDefinition.average

abbrev absoluteAverage := @D11.Ch13.AveragesMaximalDefinition.absoluteAverage

abbrev oscillationAverage := @D11.Ch13.AveragesMaximalDefinition.oscillationAverage

abbrev maximal := @D11.Ch13.AveragesMaximalDefinition.maximal

abbrev lebesguePoint := @D11.Ch13.AveragesMaximalDefinition.lebesguePoint

theorem locallyIntegrable_iff : Specs.JointAnalysis.AN03.Averages.locallyIntegrable_iff :=
  @D11.Ch13.AveragesMaximalDefinition.locallyIntegrable_iff

theorem ball_measurable : Specs.JointAnalysis.AN03.Averages.ball_measurable :=
  @D11.Ch13.AveragesMaximalDefinition.ball_measurable

theorem ball_measure : Specs.JointAnalysis.AN03.Averages.ball_measure :=
  @D11.Ch13.AveragesMaximalDefinition.ball_measure

theorem scalarIntegrable_ball : Specs.JointAnalysis.AN03.Averages.scalarIntegrable_ball :=
  @D11.Ch13.AveragesMaximalDefinition.scalarIntegrable_ball

theorem absoluteAverage_nonneg : Specs.JointAnalysis.AN03.Averages.absoluteAverage_nonneg :=
  @D11.Ch13.AveragesMaximalDefinition.absoluteAverage_nonneg

theorem maximal_formula : Specs.JointAnalysis.AN03.Averages.maximal_formula :=
  @D11.Ch13.AveragesMaximalDefinition.maximal_formula

theorem lebesguePoint_iff : Specs.JointAnalysis.AN03.Averages.lebesguePoint_iff :=
  @D11.Ch13.AveragesMaximalDefinition.lebesguePoint_iff

end JointAnalysis.AN03.Averages
