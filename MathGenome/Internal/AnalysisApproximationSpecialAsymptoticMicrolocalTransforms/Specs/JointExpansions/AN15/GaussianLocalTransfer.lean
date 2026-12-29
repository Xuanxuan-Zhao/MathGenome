import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianCrossing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianMinimumChart
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Defs

noncomputable section
open scoped ContDiff
open Set Metric MeasureTheory Real Topology
namespace AN15.Gaussian
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ℝ × E → ℝ} {m : E → ℝ} {K : Set E}

def localCut (m : E → ℝ) (w : ℝ → ℝ) (s : E) (x : ℝ) := w (x - m s)

def inverseAmp (c : MinimumChart p m K) (w : ℝ → ℝ) (a : E → ℝ → V)
    (s : E) (t : ℝ) : V :=
  ((fun x => c.t (x,s)) '' ball (m s) c.r).indicator
    (fun u => (localCut m w s (c.inv (u,s)) * deriv (fun v => c.inv (v,s)) u) •
      a s (c.inv (u,s))) t

def localized (p : ℝ × E → ℝ) (m : E → ℝ) (w : ℝ → ℝ) (a : E → ℝ → V)
    (s : E) (L b : ℝ) := ∫ x in Ioi b, (exp (-L * p (x,s)) * localCut m w s x) • a s x

def GaussianLocalTransfer.{u,v} : Prop :=
  ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {p : ℝ × F → ℝ} {m : F → ℝ} {K : Set F} (c : MinimumChart p m K),
    IsCompact K → (∀ s ∈ K, AnalyticAt ℝ m s) →
    ∀ R : ℝ, 0 ≤ R → R < c.r →
    ∃ (w : ℝ → ℝ) (ρ : ℝ), R < ρ ∧ ρ < c.r ∧ ContDiff ℝ ∞ w ∧
      (∀ x, w x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ ball (0 : ℝ) ρ, w x = 1) ∧
      tsupport w ⊆ ball (0 : ℝ) c.r ∧
    ∀ N : ℕ, 1 ≤ N → ∀ (a : F → ℝ → V),
      (∀ s ∈ K, ∀ x ∈ ball (m s) c.r, ContDiffAt ℝ (2*N : ℕ) (a s) x) →
      (∃ B : ℝ, ∀ s ∈ K, ∀ x ∈ ball (m s) c.r, ∀ k ≤ 2*N, ‖iteratedDeriv k (a s) x‖ ≤ B) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ K,
      let f := inverseAmp c w a s
      Regular (2*N) f ∧ (∀ k ≤ 2*N, ∀ t, ‖iteratedDeriv k f t‖ ≤ C) ∧
      ∀ b ∈ closedBall (m s) R, ∀ L : ℝ, 1 ≤ L →
      let β := c.t (b,s)
      localized p m w a s L b = exp (-L * p (m s,s)) • tail L β f ∧
      ∃ e : V, ‖e‖ ≤ C * L⁻¹^N * mass L β ∧
        localized p m w a s L b = exp (-L * p (m s,s)) •
          (mass L β • (∑ j ∈ Finset.range N, L⁻¹^j • amplitude f j 0) +
           weight L β • (∑ j ∈ Finset.range N, L⁻¹^(j+1) • divided (amplitude f j) β) + e)
end AN15.Gaussian
