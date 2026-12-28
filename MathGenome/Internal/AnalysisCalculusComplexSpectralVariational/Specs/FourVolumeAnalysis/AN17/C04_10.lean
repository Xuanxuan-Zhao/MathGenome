import Mathlib.Analysis.Calculus.ContDiff.Deriv

open Set
namespace Specs.FourVolumeAnalysis.AN17

local notation "J" => Icc (0 : ℝ) 1

def dirichlet : Prop :=
  ∀ f : J × ℝ → ℝ, Continuous f → ∀ M : ℝ, (∀ p, |f p| ≤ M) →
    ∃ u : ℝ → ℝ, ContDiffOn ℝ 2 u J ∧ u 0 = 0 ∧ u 1 = 0 ∧
      (∀ t : J, -derivWithin (derivWithin u J) J t = f (t, u t)) ∧
      ∀ t ∈ J, |u t| ≤ M / 8

end Specs.FourVolumeAnalysis.AN17
