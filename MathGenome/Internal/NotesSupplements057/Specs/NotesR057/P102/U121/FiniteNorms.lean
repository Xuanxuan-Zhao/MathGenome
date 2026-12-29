import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.TrudingerMoserBound

open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev.TrudingerMoser
open scoped ENNReal

namespace Specs.NotesR057.P102.U121

/-- R057-P1-02-121, Chapter 5, lines 891–894. -/
def complexFiniteNorms : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    letI : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
    ∀ Ω : Opens (Space d), (Ω : Set (Space d)).Nonempty →
      Bornology.IsBounded (Ω : Set (Space d)) →
      ∀ r : ℝ≥0∞, 0 < r → r < ⊤ →
        ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ u : SobolevZero ℂ Ω 1 (d : ℝ≥0∞),
          eLpNorm (weakGradient u.val) (d : ℝ≥0∞) (volume.restrict (Ω : Set (Space d))) ≤ 1 →
          MemLp (sobolevUnderlying u.val) r (volume.restrict (Ω : Set (Space d))) ∧
          eLpNorm (sobolevUnderlying u.val) r (volume.restrict (Ω : Set (Space d))) ≤ B

end Specs.NotesR057.P102.U121
