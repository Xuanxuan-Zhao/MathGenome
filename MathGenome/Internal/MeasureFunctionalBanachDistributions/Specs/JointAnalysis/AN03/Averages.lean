import MathGenome.Internal.RealAnalysis.Specs.D11.Ch13.AveragesMaximalDefinition

noncomputable section
open MeasureTheory
namespace Specs.JointAnalysis.AN03.Averages
open _root_.D11.Ch03
open Specs.D11.Ch03.LebesgueMeasures

/-- Identify the covering construction used by the averages with completed volume. -/
def completion : Prop :=
  ∀ (d : ℕ) [NeZero d],
    lebesgueSpace_value d =
      eventuallyMeasurableSpace inferInstance (ae (volume : Measure (Point d))) ∧
    ∀ E : Set (Point d), lebesgue_value d E = (volume : Measure (Point d)).completion E

-- Use the independent Euclidean formulas, with the compact-set integrability test.

def locallyIntegrableType := Specs.D11.Ch13.AveragesMaximalDefinition.locallyIntegrable_type
def locallyIntegrableValue : locallyIntegrableType := @Specs.D11.Ch13.AveragesMaximalDefinition.locallyIntegrable_value

def averageType := Specs.D11.Ch13.AveragesMaximalDefinition.average_type
def averageValue : averageType := @Specs.D11.Ch13.AveragesMaximalDefinition.average_value

def absoluteAverageType := Specs.D11.Ch13.AveragesMaximalDefinition.absoluteAverage_type
def absoluteAverageValue : absoluteAverageType := @Specs.D11.Ch13.AveragesMaximalDefinition.absoluteAverage_value

def oscillationAverageType := Specs.D11.Ch13.AveragesMaximalDefinition.oscillationAverage_type
def oscillationAverageValue : oscillationAverageType := @Specs.D11.Ch13.AveragesMaximalDefinition.oscillationAverage_value

def maximalType := Specs.D11.Ch13.AveragesMaximalDefinition.maximal_type
def maximalValue : maximalType := @Specs.D11.Ch13.AveragesMaximalDefinition.maximal_value

def lebesguePointType := Specs.D11.Ch13.AveragesMaximalDefinition.lebesguePoint_type
def lebesguePointValue : lebesguePointType := @Specs.D11.Ch13.AveragesMaximalDefinition.lebesguePoint_value

def locallyIntegrable_iff : Prop := Specs.D11.Ch13.AveragesMaximalDefinition.locallyIntegrable_iff
def ball_measurable : Prop := Specs.D11.Ch13.AveragesMaximalDefinition.ball_measurable
def ball_measure : Prop := Specs.D11.Ch13.AveragesMaximalDefinition.ball_measure
def scalarIntegrable_ball : Prop := Specs.D11.Ch13.AveragesMaximalDefinition.scalarIntegrable_ball
def absoluteAverage_nonneg : Prop := Specs.D11.Ch13.AveragesMaximalDefinition.absoluteAverage_nonneg
def maximal_formula : Prop := Specs.D11.Ch13.AveragesMaximalDefinition.maximal_formula
def lebesguePoint_iff : Prop := Specs.D11.Ch13.AveragesMaximalDefinition.lebesguePoint_iff

end Specs.JointAnalysis.AN03.Averages
