import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Survival

noncomputable section
open D13Unified
namespace FourVolumes.EQ02.Survival

abbrev lifespan := @FourVolumes.EQ02.lifespan
abbrev lowerLifetime := @FourVolumes.EQ02.lowerLifetime
abbrev upperLifetime := @FourVolumes.EQ02.upperLifetime
abbrev solutionDomain := @FourVolumes.EQ02.solutionDomain
abbrev solutionValue := @FourVolumes.EQ02.solutionValue
abbrev solutionMap := @FourVolumes.EQ02.solutionMap
abbrev survivingStates := @FourVolumes.EQ02.survivingStates
abbrev timeMap := @FourVolumes.EQ02.timeMap
abbrev restrictedTimeMap := @FourVolumes.EQ02.restrictedTimeMap
abbrev odeSurvivingStates := @FourVolumes.EQ02.odeSurvivingStates
abbrev odeTimeMap := @FourVolumes.EQ02.odeTimeMap
abbrev autonomousInterval := @FourVolumes.EQ02.autonomousInterval
abbrev autonomousSurvivors := @FourVolumes.EQ02.autonomousSurvivors
abbrev autonomousTimeMap := @FourVolumes.EQ02.autonomousTimeMap
abbrev restrictedAutonomousTimeMap := @FourVolumes.EQ02.restrictedAutonomousTimeMap

variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

theorem mem_survivingStates (F : ParameterODE E P) (t s : ℝ) (ξ : E) (p : P) :
    ξ ∈ survivingStates F t s p ↔ ((s, ξ), p) ∈ F.domain ∧ t ∈ lifespan F s ξ p :=
  Iff.rfl

theorem timeMap_atParameter (F : ParameterODE E P) (t s : ℝ) (p : P) :
    timeMap F t s p = odeTimeMap (F.atParameter p) t s :=
  rfl

theorem mem_autonomousSurvivors (F : AutonomousODE E) (t : ℝ) (x : E) :
    x ∈ autonomousSurvivors F t ↔ x ∈ F.domain ∧ t ∈ autonomousInterval F x :=
  Iff.rfl

end FourVolumes.EQ02.Survival
