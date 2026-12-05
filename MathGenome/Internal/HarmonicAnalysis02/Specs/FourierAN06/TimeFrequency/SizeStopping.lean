import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

/-! The size stopping assertion of the mass and size stopping lemma in §8.4. -/

open MeasureTheory

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

/-- For a fixed profile and initial size factor, the stopping trees have a
uniform packing bound and their removal lowers the size to the threshold. -/
def SizeStopping : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ →
    ∀ C₀ : ℝ, ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset Tile) (f : ℝ → ℂ), MemLp f 2 volume →
        ∀ σ : ℝ, 0 < σ → size P φ f ≤ C₀ * σ →
          ∃ (J : Finset Tile) (T : Tile → Finset Tile),
            (∀ Q ∈ J, T Q ⊆ P ∧ IsTree (T Q) Q) ∧
            size (P \ J.biUnion T) φ f ≤ σ ∧
            (∑ Q ∈ J, Q.length) ≤ C * (eLpNorm f 2 volume).toReal ^ 2 / σ ^ 2

end Specs.FourierAN06.TimeFrequency
