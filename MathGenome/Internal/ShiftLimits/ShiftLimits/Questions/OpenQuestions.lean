import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.OpenQuestions

namespace ShiftLimits.OpenQuestions

universe u v w

/-- The adaptive observation question from Section 46. -/
def adaptiveObservations : Prop := OpenQuestionsSpec.adaptiveObservations.{u, v, w}

/-- The uniform count question from Section 46. -/
def uniformCounts : Prop := OpenQuestionsSpec.uniformCounts

/-- The marked arrival and uniform integrability question from Section 46. -/
def randomCentreArrivals : Prop := OpenQuestionsSpec.randomCentreArrivals

/-- The Möbius entropy question from Section 46. -/
def moebiusEntropy : Prop := OpenQuestionsSpec.moebiusEntropy

end ShiftLimits.OpenQuestions
