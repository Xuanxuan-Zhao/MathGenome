import MathGenome.ODEDynamics.Topics.D13Unified.Ch04
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Curves

/-! EQ02 survival sets and time maps. The Chapter 4 choices are used in
uniqueness regimes. Their correctness is a separate obligation. Ambient
values are representatives for differentiation and have meaning only
on the indicated domains. -/

noncomputable section
open D13Unified
namespace FourVolumes.EQ02
universe u v

def lifespan {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (s : ℝ) (ξ : E) (p : P) : Set ℝ :=
  (F.maximalInterval s ξ p).carrier

def lowerLifetime {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (s : ℝ) (ξ : E) (p : P) : EReal :=
  F.lowerEndpoint s ξ p

def upperLifetime {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (s : ℝ) (ξ : E) (p : P) : EReal :=
  F.upperEndpoint s ξ p

def solutionDomain {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) : Set (ℝ × ((ℝ × E) × P)) :=
  F.solutionDomain

def solutionValue {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (t : ℝ) (s : ℝ) (ξ : E) (p : P) : E :=
  F.solutionValue t s ξ p

def solutionMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) : solutionDomain F → E :=
  F.solutionMap

def survivingStates {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (t s : ℝ) (p : P) : Set E :=
  {ξ | (t, ((s, ξ), p)) ∈ solutionDomain F}

def timeMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (t s : ℝ) (p : P) : E → E :=
  fun ξ => solutionValue F t s ξ p

def restrictedTimeMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (t s : ℝ) (p : P) : survivingStates F t s p → E :=
  fun ξ => timeMap F t s p ξ.val

def odeSurvivingStates {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ODE E) (t s : ℝ) : Set E :=
  {ξ | (t, (s, ξ)) ∈ F.solutionDomain}

def odeTimeMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : ODE E) (t s : ℝ) : E → E :=
  fun ξ => F.solutionValue t s ξ

def autonomousInterval {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : AutonomousODE E) (x : E) : Set ℝ :=
  (F.toODE.maximalInterval 0 x).carrier

def autonomousSurvivors {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : AutonomousODE E) (t : ℝ) : Set E :=
  odeSurvivingStates F.toODE t 0

def autonomousTimeMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : AutonomousODE E) (t : ℝ) : E → E :=
  odeTimeMap F.toODE t 0

def restrictedAutonomousTimeMap {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : AutonomousODE E) (t : ℝ) : autonomousSurvivors F t → E :=
  fun x => autonomousTimeMap F t x.val

namespace SurvivalTypes

def lifespan := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (_F : ParameterODE E P) (_s : ℝ) (_ξ : E) (_p : P), Set ℝ

def lowerLifetime := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (_F : ParameterODE E P) (_s : ℝ) (_ξ : E) (_p : P), EReal

def upperLifetime := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (_F : ParameterODE E P) (_s : ℝ) (_ξ : E) (_p : P), EReal

def solutionDomain := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (_F : ParameterODE E P), Set (ℝ × ((ℝ × E) × P))

def solutionValue := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (_F : ParameterODE E P) (_t : ℝ) (_s : ℝ) (_ξ : E) (_p : P), E

def solutionMap := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P), FourVolumes.EQ02.solutionDomain F → E

def survivingStates := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (_F : ParameterODE E P) (_t _s : ℝ) (_p : P), Set E

def timeMap := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (_F : ParameterODE E P) (_t _s : ℝ) (_p : P), E → E

def restrictedTimeMap := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (t s : ℝ) (p : P), FourVolumes.EQ02.survivingStates F t s p → E

def odeSurvivingStates := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (_F : ODE E) (_t _s : ℝ), Set E

def odeTimeMap := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (_F : ODE E) (_t _s : ℝ), E → E

def autonomousInterval := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (_F : AutonomousODE E) (_x : E), Set ℝ

def autonomousSurvivors := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (_F : AutonomousODE E) (_t : ℝ), Set E

def autonomousTimeMap := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (_F : AutonomousODE E) (_t : ℝ), E → E

def restrictedAutonomousTimeMap := ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : AutonomousODE E) (t : ℝ), FourVolumes.EQ02.autonomousSurvivors F t → E

end SurvivalTypes
end FourVolumes.EQ02
