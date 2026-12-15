import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.KernelDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CharacterGroup

open Filter

namespace OrdinaryV89.SpectralGroupSpec

open LocalUniformity CharacterGroupSpec SpGapsSpec

universe u v w

/-- The group character test at the width adopted in Section 28. -/
def characterGroupStatement : Prop :=
  ∀ d s k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (D : ℕ) (b K H : ℝ),
      1 ≤ D → 1 ≤ b → 1 ≤ K → 0 ≤ H →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type u} (l : Filter ι) (N T r c ε U : ι → ℝ)
      (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
      (E : (i : ι) → Finset (Record (n i)))
      (G : ι → NilpotentLieGroup.{v,w}) (X : (i : ι) → FilteredNilmanifold (G i) k)
      (B : (i : ι) → AdaptedIntegralBasis (X i) d)
      (W : (i : ι) → (G i).Algebra) (γ : (i : ι) → Record (n i) → (G i).G),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D OrdinaryV89.delta0 (fun i => Real.log (N i)) T →
      (∀ᶠ i in l,
        IsCharacterTestList D K (N i) (T i) (r i) (z i) (c i) (ε i) (U i) (E i) ∧
        (G i).lowerCentral (s + 1) = ⊥ ∧
        (∃ M : ℕ, 1 ≤ M ∧ (M : ℝ) ≤ Real.log (N i) ^ b ∧
          ChartSpec.RationalBasis (B i).basis M) ∧
        coordinateNorm (B i).basis (W i) ≤ N i ^ H ∧
        ∀ e ∈ E i, γ i e ∈ (X i).lattice ∧
          let x := logDefect (N i) (z i) (c i) (ε i) (U i) (W i) (γ i) e
          coordinateNorm (B i).basis x +
            coordinateNorm (B i).basis ⁅W i, x⁆ ≤ Real.log (N i) ^ b) →
      ∀ᶠ i in l,
        let S := Real.log (N i)
        let a := C * (1 + b + (SpScaleSpec.a0 D : ℝ) + (SpScaleSpec.A1 D : ℝ))
        (∃ V : (G i).Algebra, (∀ x : (G i).Algebra, ⁅V, x⁆ = 0) ∧
          coordinateNorm (B i).basis (W i - V) ≤ S ^ a) ∨
        ∃ χ : (G i).Algebra →ₗ[ℝ] ℝ, χ ≠ 0 ∧ IsHorizontalCharacter (X i).lattice χ ∧
          (∀ j : Fin d, ∃ q : ℚ, (q : ℝ) = χ ((B i).basis j) ∧
            (RationalOpsSpec.height q : ℝ) ≤ S ^ a) ∧
          |χ (W i)| ≤ K₁ * (U i / r i) ∧
          ∀ e ∈ E i,
            |χ (logDefect (N i) (z i) (c i) (ε i) (U i) (W i) (γ i) e)| ≤
              K₂ * Real.sqrt (Real.log S)

end OrdinaryV89.SpectralGroupSpec
