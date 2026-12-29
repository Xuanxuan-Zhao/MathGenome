import MathGenome.Internal.FourierSobolev.Specs.P102.Sobolev.MoserProfiles

open TopologicalSpace MeasureTheory P102.U4 P102.Sobolev.TrudingerMoser
open scoped ENNReal
namespace NotesR057.P102.U121

/-- R057-P1-02-121. The same embedding works for every exponent and coefficient. -/
def EmbeddingStatement : Prop :=
  ∀ (d : ℕ) (hd : 2 ≤ d),
    letI : Fact (1 ≤ (d : ℝ≥0∞)) := ⟨by exact_mod_cast (by omega : 1 ≤ d)⟩
    ∀ Ω : Opens (Space d),
      ∃ J : SobolevZero ℝ Ω 1 d →ₗᵢ[ℝ] SobolevZero ℂ Ω 1 d,
        ∀ u : SobolevZero ℝ Ω 1 d,
          (∀ i : SobolevIndex d 1, ∀ᵐ x ∂volume.restrict (Ω : Set (Space d)),
            sobolevDerivative (J u).val i x = (sobolevDerivative u.val i x : ℂ)) ∧
          (∀ᵐ x ∂volume.restrict (Ω : Set (Space d)),
            ‖weakGradient (J u).val x‖ = ‖weakGradient u.val x‖) ∧
          (∀ r : ℝ≥0∞, eLpNorm (sobolevUnderlying (J u).val) r
            (volume.restrict (Ω : Set (Space d))) =
            eLpNorm (sobolevUnderlying u.val) r (volume.restrict (Ω : Set (Space d)))) ∧
          (∀ α : ℝ, exponentialIntegral Ω α (sobolevUnderlying (J u).val) =
            exponentialIntegral Ω α (sobolevUnderlying u.val))

end NotesR057.P102.U121
