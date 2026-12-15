import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CharacterTest

open Filter
open scoped RealInnerProductSpace

namespace OrdinaryV89.SpectralCharacterSpec

open LocalUniformity
open SpGaussianSpec SpGapsSpec CharacterTestSpec

universe u

/-- The quantitative character test for the Gram error at the adopted width. -/
def characterTestStatement : Prop :=
  ∀ d : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (m D : ℕ) (b C K H : ℝ),
    1 ≤ D → 1 ≤ b → C₀ ≤ C → 1 ≤ K → 0 ≤ H →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ {ι : Type u} (l : Filter ι) (N T r c ε U : ι → ℝ)
        (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
        (E : (i : ι) → Finset (Record (n i)))
        (A : ι → Mat d) (W : ι → Space d) (M : ι → Space d →L[ℝ] Space m)
        (latticeIndex : (i : ι) → Record (n i) → Indices d),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D OrdinaryV89.delta0 (fun i => Real.log (N i)) T →
      (∀ᶠ i in l, IsCharacterTestList D K (N i) (T i) (r i) (z i) (c i) (ε i) (U i)
        (E i) ∧
        (A i).det ≠ 0 ∧
        ‖(A i).toEuclideanLin.toContinuousLinearMap‖ ≤ Real.log (N i) ^ b ∧
        ‖(A i)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.log (N i) ^ b ∧
        ‖W i‖ ≤ N i ^ H ∧ ‖M i‖ ≤ N i ^ H ∧
        ∀ e ∈ E i,
          let v := defect (N i) (z i) (c i) (ε i) (U i) (A i) (W i) (latticeIndex i) e
          ‖v‖ + ‖M i v‖ ≤ Real.log (N i) ^ b) →
      ∀ᶠ i in l,
        let s := Real.log (N i)
        let Q₀ := s ^ (C * (1 + b + (SpScaleSpec.a0 D : ℝ) + (SpScaleSpec.A1 D : ℝ)))
        ‖M i‖ ≤ Q₀ ∨
          ∃ χ : Space d, χ ≠ 0 ∧ IsCharacter (A i) χ ∧ ‖χ‖ ≤ Q₀ ∧
            |inner ℝ χ (W i)| ≤ K₁ * (U i / r i) ∧
            ∀ e ∈ E i,
              |inner ℝ χ (defect (N i) (z i) (c i) (ε i) (U i) (A i) (W i) (latticeIndex i) e)| ≤
                K₂ * Real.sqrt (Real.log s)

end OrdinaryV89.SpectralCharacterSpec
