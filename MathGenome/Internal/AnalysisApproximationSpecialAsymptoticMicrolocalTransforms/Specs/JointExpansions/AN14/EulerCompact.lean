import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

open Filter Complex
namespace JointExpansions.AN14.Specs

/-- Euler's factorial limit on arbitrary compact subsets of the right half-plane. -/
def GammaSeq_uniformOn_compact : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ {z : ℂ | 0 < z.re} →
    TendstoUniformlyOn (fun n z => GammaSeq z n) Gamma atTop K

end JointExpansions.AN14.Specs
