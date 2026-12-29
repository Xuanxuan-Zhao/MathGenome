import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant

open Filter Topology ContDiff
noncomputable section
namespace JointExpansions.AN19.BolkerParameterMorse

variable {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

def normalD (F : P × W → ℝ) (x : P × W) : W →L[ℝ] ℝ :=
  fderiv ℝ (fun w => F (x.1, w)) x.2

def normalH (F : P × W → ℝ) (p : P) : W →L[ℝ] W →L[ℝ] ℝ :=
  fderiv ℝ (fun w : W => normalD F (p,w)) 0

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ W]

def regularChart (e : OpenPartialHomeomorph (P × W) (P × W)) : Prop :=
  ContDiffOn ℝ ∞ e e.source ∧
  ∀ x ∈ e.source, (e x).1 = x.1 ∧ (x.2 = 0 → e x = x) ∧
    LinearMap.det (fderiv ℝ (fun w => (e (x.1,w)).2) x.2).toLinearMap ≠ 0

def parameterMorseSpec : Prop :=
  ∀ (P W : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ P] [FiniteDimensional ℝ W]
    (F : P × W → ℝ) (p : P),
    (∀ᶠ x in 𝓝 (p,(0 : W)), ContDiffAt ℝ ∞ F x) →
    (∀ᶠ q in 𝓝 p, F (q,0) = 0 ∧ normalD F (q,0) = 0) →
    Function.Bijective (normalH F p) →
    (∀ u v, normalH F p u v = normalH F p v u) ∧
    ∃ e : OpenPartialHomeomorph (P × W) (P × W),
      (p,0) ∈ e.source ∧ (p,0) ∈ e.target ∧ regularChart e ∧ regularChart e.symm ∧
      ∀ x ∈ e.source, F x = normalH F p (e x).2 (e x).2 / 2

end JointExpansions.AN19.BolkerParameterMorse
