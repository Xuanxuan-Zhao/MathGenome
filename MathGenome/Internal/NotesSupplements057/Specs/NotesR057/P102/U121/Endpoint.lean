import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.TrudingerMoserBound

open MeasureTheory P102.U4 P102.Sobolev.TrudingerMoser
open scoped ENNReal NNReal
namespace NotesR057.P102.U121

/-- R057-P1-02-121. Failure of the critical whole-space estimate for complex functions. -/
def EndpointStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    letI : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
    ∀ r : ℝ≥0∞, 1 ≤ r → r < ⊤ →
      ¬ ∃ C : ℝ≥0, ∀ u : Sobolev (d := d) ℂ ⊤ 1 (d : ℝ≥0∞),
        MemLp (sobolevUnderlying u) r volume →
        eLpNorm (sobolevUnderlying u) ⊤ volume ≤
          C * (eLpNorm (weakGradient u) (d : ℝ≥0∞) volume +
            eLpNorm (sobolevUnderlying u) r volume)

end NotesR057.P102.U121
