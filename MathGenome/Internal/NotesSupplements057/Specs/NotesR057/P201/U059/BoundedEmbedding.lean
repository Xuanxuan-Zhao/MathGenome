import MathGenome.Internal.LinearPDE.P201.Common.SpatialInterfaces
import Mathlib.Analysis.Normed.Operator.Compact.Basic

namespace Specs.NotesR057.P201.U059
open _root_.P201

/-- R057-P2-01-059. Complex Dirichlet inclusion on any bounded open set. -/
def boundedEmbedding : Prop :=
  ∀ (m : ℕ) (Ω : Domain (m + 1)), Bornology.IsBounded (Ω : Set (Space (m + 1))) →
    Function.Injective (hZeroUnderlying (𝕜 := ℂ) Ω) ∧
    DenseRange (hZeroUnderlying (𝕜 := ℂ) Ω) ∧
    IsCompactOperator (hZeroUnderlying (𝕜 := ℂ) Ω)

end Specs.NotesR057.P201.U059
