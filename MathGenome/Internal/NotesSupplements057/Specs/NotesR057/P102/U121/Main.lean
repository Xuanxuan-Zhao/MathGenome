import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U121.Embedding
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U121.Concentration
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U121.FiniteNorms
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P102.U121.Endpoint
import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.TrudingerMoser

open TopologicalSpace MeasureTheory P102.U4 P102.Sobolev P102.Sobolev.TrudingerMoser
open scoped ENNReal

namespace NotesR057.P102.U121

/-- R057-P1-02-121. Supercritical divergence on the complex gradient unit ball. -/
def ComplexSharpness : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    letI : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
    ∀ Ω : Opens (Space d), (Ω : Set (Space d)).Nonempty →
      Bornology.IsBounded (Ω : Set (Space d)) →
      ∀ α : ℝ, sharpCoefficient d < α →
        (⨆ (u : SobolevZero ℂ Ω 1 (d : ℝ≥0∞))
          (_ : eLpNorm (weakGradient u.val) (d : ℝ≥0∞)
            (volume.restrict (Ω : Set (Space d))) ≤ 1),
          exponentialIntegral Ω α (sobolevUnderlying u.val)) = ⊤

/-- R057-P1-02-121. Sharp threshold, scalar transport and norm corollaries. -/
def SharpThreshold : Prop :=
  TrudingerMoserExpected.UpperBound ∧ TrudingerMoserExpected.Sharpness ∧
  EmbeddingStatement ∧ ComplexProfileStatement ∧ ConcentrationStatement ∧
  ComplexSharpness ∧ Specs.NotesR057.P102.U121.complexFiniteNorms ∧ EndpointStatement

end NotesR057.P102.U121
