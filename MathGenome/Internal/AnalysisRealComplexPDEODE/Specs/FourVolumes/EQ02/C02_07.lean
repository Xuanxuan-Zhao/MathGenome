import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Survival
import Mathlib.Topology.Semicontinuity.Defs

open Set D13Unified
namespace FourVolumes.EQ02.C02_07.Types
universe u v

def openDomain : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (F : ParameterODE E P), LocalStateLipschitz F.domain F.eval →
    IsOpen (solutionDomain F) ∧ Continuous (solutionMap F) ∧
    LowerSemicontinuous (fun q : F.domain => upperLifetime F q.val.1.1 q.val.1.2 q.val.2) ∧
    UpperSemicontinuous (fun q : F.domain => lowerLifetime F q.val.1.1 q.val.1.2 q.val.2) ∧
    ∀ s ξ p, ((s, ξ), p) ∈ F.domain →
      MaximalClassicalSolution (DomainSlice F.domain p) (FieldSlice F.eval p)
        (lifespan F s ξ p) (F.solutionCurve s ξ p) ∧
      BasedAt (lifespan F s ξ p) (F.solutionCurve s ξ p) s ξ ∧
      lifespan F s ξ p = {t : ℝ | lowerLifetime F s ξ p < (t : EReal) ∧
        (t : EReal) < upperLifetime F s ξ p} ∧
      ∀ t, (t, ((s, ξ), p)) ∈ solutionDomain F ↔ t ∈ lifespan F s ξ p

def punctured : Prop :=
  ∃ F : ODE ℝ, F.domain = ({((1, 0) : ℝ × ℝ)} : Set (ℝ × ℝ))ᶜ ∧
    (∀ t x, F.eval t x = 0) ∧ LocalStateLipschitzOnTime univ F.domain F.eval ∧
    F.upperEndpoint 0 0 = 1 ∧ ∀ ξ ≠ 0, F.upperEndpoint 0 ξ = ⊤

def relative : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Type v} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {T : Set ℝ} {U : Set ((ℝ × E) × P)} {f : ℝ → E → P → E},
    SolutionInterval T → RelativeParameterDomain T U →
    ContinuousOn (fun z : (ℝ × E) × P => f z.1.1 z.1.2 z.2) U →
    LocalStateLipschitzWithin T U f →
    IsOpen {q : T × ((T × E) × P) | ∃ I x,
      MaximalClassicalSolution (DomainSlice U q.2.2) (FieldSlice f q.2.2) I x ∧
      BasedAt I x q.2.1.1.val q.2.1.2 ∧ q.1.val ∈ I}

end FourVolumes.EQ02.C02_07.Types
