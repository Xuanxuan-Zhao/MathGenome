import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Blocks
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ParamCircle

namespace FourVolumes.AN05.Expected

/-- The last coordinate is the cutting coordinate. The compact parameter set
may in particular be any planar block. The finite index can enumerate matrix entries. -/
def slabPolynomials : Prop :=
  ∀ {n : ℕ} {ι : Type} [Fintype ι] {P : Set (Cn n)} {K : Set ℂ}
    {W : Set (Cn n × ℂ)} {f : ι → Cn n × ℂ → ℂ},
    IsCompact P → IsCompact K → Convex ℝ K → IsOpen W → P ×ˢ K ⊆ W →
    (∀ i, DifferentiableOn ℂ (f i) W) →
    ∃ V : Set (Cn n), IsOpen V ∧ P ⊆ V ∧ V ×ˢ K ⊆ W ∧
      ∀ ε : ℝ, 0 < ε → ∃ (a : ℂ) (N : ℕ) (c : Fin N → ι → Cn n → ℂ),
        (∀ j i, HolomorphicOn (c j i) V) ∧
        ∀ i x, x ∈ P → ∀ z ∈ K,
          ‖f i (x,z) - ∑ j : Fin N, c j i x * (z - a) ^ (j : ℕ)‖ < ε

end FourVolumes.AN05.Expected
