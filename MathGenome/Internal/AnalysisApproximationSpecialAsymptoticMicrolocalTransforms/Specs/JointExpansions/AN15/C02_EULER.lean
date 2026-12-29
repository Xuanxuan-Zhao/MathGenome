import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

open MeasureTheory Set Filter Topology

namespace Specs.JointExpansions.AN15

def eulerExpansion : Prop :=
  ∀ h : ℝ, 0 < h →
    IntegrableOn (fun s : ℝ => Real.exp (-s) / (1 + h * s)) (Ioi 0) ∧
    ∀ N : ℕ, ∃ R : ℝ,
      (∫ s : ℝ in Ioi 0, Real.exp (-s) / (1 + h * s)) =
        (∑ j ∈ Finset.range N, (-1 : ℝ)^j * j.factorial * h^j) + R ∧
      0 ≤ (-1 : ℝ)^N * R ∧ (-1 : ℝ)^N * R ≤ N.factorial * h^N

def eulerDivergence : Prop :=
  ∀ (K : Type) [RCLike K] (h : K), h ≠ 0 →
    ∀ a : K, ¬ Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, (-1 : K)^j * j.factorial * h^j) atTop (𝓝 a)

end Specs.JointExpansions.AN15
