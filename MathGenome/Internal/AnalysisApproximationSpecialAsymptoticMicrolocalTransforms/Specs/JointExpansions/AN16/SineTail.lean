import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Filter MeasureTheory Topology
namespace JointExpansions.AN16

def sineTailSpec : Prop :=
  ∀ s : ℂ,
    ((∃ L : ℂ, Tendsto (fun R : ℝ =>
      ∫ u in (1 : ℝ)..R, (u : ℂ) ^ (-s - 1) * (Real.sin u : ℂ))
      atTop (𝓝 L)) ↔ -1 < s.re) ∧
    (IntegrableOn (fun u : ℝ => (u : ℂ) ^ (-s - 1) * (Real.sin u : ℂ))
      (Set.Ioi 1) ↔ 0 < s.re)

end JointExpansions.AN16
