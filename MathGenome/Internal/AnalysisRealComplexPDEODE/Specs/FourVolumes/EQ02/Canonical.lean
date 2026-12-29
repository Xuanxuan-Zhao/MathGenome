import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Survival

open Set D13Unified
open Specs.D13Unified.Ch03.LocalLipschitz
open Specs.D13Unified.Ch04.MaximalSolution
namespace FourVolumes.EQ02.CanonicalTypes
universe u v

def eval_mem : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (s : ℝ) (ξ : E) (h : (s, ξ) ∈ F.domain),
    F.eval s ξ = F.field ⟨(s, ξ), h⟩

def parameter_eval_mem : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (s : ℝ) (ξ : E) (p : P) (h : ((s, ξ), p) ∈ F.domain),
    F.eval s ξ p = F.field ⟨((s, ξ), p), h⟩

def solution_iff : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (I : TimeInterval) (x : ℝ → E),
    ClassicalSolution F.domain F.eval I.carrier x ↔
      I.carrier.Nontrivial ∧ IsSolutionOn F I x

def open_solution_iff : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (I : OpenTimeInterval) (x : ℝ → E),
    ClassicalSolution F.domain F.eval I.carrier x ↔ IsClassicalSolutionOn F I x

def maximal_iff : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (x : Solution F),
    MaximalClassicalSolution F.domain F.eval x.interval.carrier x.representative ↔
      D13Unified.IsMaximal x

def maximalThrough : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (s : ℝ) (ξ : E),
    TwoSidedLocalUniqueness F.domain F.eval → (s, ξ) ∈ F.domain →
    MaximalThrough F s ξ

def canonical : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (s : ℝ) (ξ : E),
    TwoSidedLocalUniqueness F.domain F.eval → (s, ξ) ∈ F.domain →
    let I := (F.maximalInterval s ξ).carrier
    let x := F.solutionCurve s ξ
    MaximalClassicalSolution F.domain F.eval I x ∧ BasedAt I x s ξ ∧
    F.lowerEndpoint s ξ < (s : EReal) ∧ (s : EReal) < F.upperEndpoint s ξ ∧
    I = {t : ℝ | F.lowerEndpoint s ξ < (t : EReal) ∧ (t : EReal) < F.upperEndpoint s ξ} ∧
    (∀ J y, ClassicalIVP F.domain F.eval J y s ξ → ExtendsCurve J y I x) ∧
    (∀ J y, MaximalClassicalSolution F.domain F.eval J y → BasedAt J y s ξ →
      SameCurve I x J y) ∧
    ∀ t, (t, (s, ξ)) ∈ F.solutionDomain ↔ t ∈ I

def ode_eval : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E) (s : ℝ) (ξ : E) (t : ℝ),
    (t, (s, ξ)) ∈ F.solutionDomain →
    odeTimeMap F t s ξ = F.solutionCurve s ξ t

def parameter_canonical : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (s : ℝ) (ξ : E) (p : P),
    TwoSidedLocalUniqueness (DomainSlice F.domain p) (FieldSlice F.eval p) →
    ((s, ξ), p) ∈ F.domain →
    let I := lifespan F s ξ p
    let x := F.solutionCurve s ξ p
    let D := DomainSlice F.domain p
    let f := FieldSlice F.eval p
    MaximalThrough (F.atParameter p) s ξ ∧
    MaximalClassicalSolution D f I x ∧ BasedAt I x s ξ ∧
    lowerLifetime F s ξ p < (s : EReal) ∧ (s : EReal) < upperLifetime F s ξ p ∧
    I = {t : ℝ | lowerLifetime F s ξ p < (t : EReal) ∧ (t : EReal) < upperLifetime F s ξ p} ∧
    (∀ J y, ClassicalIVP D f J y s ξ → ExtendsCurve J y I x) ∧
    (∀ J y, MaximalClassicalSolution D f J y → BasedAt J y s ξ → SameCurve I x J y) ∧
    ∀ t, (t, ((s, ξ), p)) ∈ solutionDomain F ↔ t ∈ I

def parameter_eval : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P) (s : ℝ) (ξ : E) (p : P) (t : ℝ)
    (h : (t, ((s, ξ), p)) ∈ solutionDomain F),
    solutionValue F t s ξ p = F.solutionCurve s ξ p t ∧
    solutionMap F ⟨_, h⟩ = F.solutionCurve s ξ p t ∧
    restrictedTimeMap F t s p ⟨ξ, h⟩ = F.solutionCurve s ξ p t

def autonomous_canonical : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : AutonomousODE E) (ξ : E),
    TwoSidedLocalUniqueness F.toODE.domain F.toODE.eval → ξ ∈ F.domain →
    let I := autonomousInterval F ξ
    let x := F.toODE.solutionCurve 0 ξ
    MaximalClassicalSolution F.toODE.domain F.toODE.eval I x ∧ BasedAt I x 0 ξ ∧
    ∀ t, (ξ ∈ autonomousSurvivors F t ↔ t ∈ I) ∧
      (ξ ∈ autonomousSurvivors F t → autonomousTimeMap F t ξ = x t)

def lipschitz_iff : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : ODE E),
    LocalStateLipschitzOnTime univ F.domain F.eval ↔ locallyLipschitzInStateValue F

def parameter_lipschitz_iff : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : ParameterODE E P),
    LocalStateLipschitz F.domain F.eval ↔ parameterLocallyLipschitzInStateValue F

end FourVolumes.EQ02.CanonicalTypes
