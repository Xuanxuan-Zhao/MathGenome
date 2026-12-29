import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Canonical
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch06.RealAnalytic
import MathGenome.Internal.ODEDynamics.Specs.D13Unified.Ch06.SmoothNonanalyticExample

open D13Unified D13Unified.Ch06.RealAnalytic Set
open Specs.D13Unified.Ch06.SmoothNonanalyticExample
open scoped ContDiff
namespace FourVolumes.EQ02.AnalyticTypes

def dependence : Prop :=
  ∀ (n m : ℕ) (F : ParameterODE (Fin n → ℝ) (Fin m → ℝ)),
    CoordinateRealAnalyticOn (fieldData ⁻¹' F.domain)
      (fun q => F.eval (fieldData q).1.1 (fieldData q).1.2 (fieldData q).2) →
    IsOpen (solutionDomain F) ∧
    CoordinateRealAnalyticOn
      {q : Fin (n + m + 2) → ℝ | (q 0, fieldData (Fin.tail q)) ∈ solutionDomain F}
      (fun q => solutionValue F (q 0) (fieldData (Fin.tail q)).1.1
        (fieldData (Fin.tail q)).1.2 (fieldData (Fin.tail q)).2)

def constantVelocity : Prop :=
  ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => gValue z.2) ∧
  (∀ p : ℝ,
    MaximalClassicalSolution univ (fun _ _ => gValue p) univ (fun t => t * gValue p) ∧
    BasedAt univ (fun t => t * gValue p) 0 0 ∧
    ∀ I y, ClassicalIVP univ (fun _ _ => gValue p) I y 0 0 →
      EqOn y (fun t => t * gValue p) I) ∧
  ∀ t : ℝ, t ≠ 0 →
    (∀ n : ℕ, iteratedDeriv n (fun p => t * gValue p) 0 = 0) ∧
    ¬ AnalyticAt ℝ (fun p => t * gValue p) 0

end FourVolumes.EQ02.AnalyticTypes
