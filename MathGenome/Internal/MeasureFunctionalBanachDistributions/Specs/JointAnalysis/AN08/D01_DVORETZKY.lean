import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C05_FINITE_REP
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace JointAnalysis.AN08.Specs
open Module

def dvoretzky : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {n : ℕ}, finrank ℝ X = n → 1 ≤ n →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    ∃ V : Submodule ℝ X,
      max 1 ⌊c * ε ^ 2 * Real.log ((n : ℝ) + 1) / Real.log (1 + 20 / ε)⌋₊ ≤
        finrank ℝ V ∧
      BM.Spec.distanceValue ℝ V (EuclideanSpace ℝ (Fin (finrank ℝ V))) ≤ 1 + ε

def ellTwoFiniteRep : Prop :=
  ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X],
    ¬ FiniteDimensional ℝ X →
    BM.Spec.finitelyRepresentableInValue ℝ (lp (fun _ : ℕ => ℝ) 2) X

end JointAnalysis.AN08.Specs
