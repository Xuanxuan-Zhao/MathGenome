import Mathlib.Analysis.SpecialFunctions.Pow.Complex

open Filter Topology

def Specs.JointExpansions.AN14.boundaryOne : Prop :=
  ∀ (σ : ℂ), -1 < σ.re → σ.re ≤ 0 → ∀ L : ℂ,
    ¬ Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, ((n : ℂ) + 1) ^ (-1 - σ))
      atTop (𝓝 L)
