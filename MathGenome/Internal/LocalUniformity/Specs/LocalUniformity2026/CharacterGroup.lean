import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CharacterTest
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Grids

open Filter

namespace LocalUniformity.CharacterGroupSpec

open SpGapsSpec
universe u v w

/-- The Euclidean norm in the adapted integral coordinates. -/
noncomputable def coordinateNorm {N : NilpotentLieGroup.{v,w}} {d : ℕ}
    (B : Module.Basis (Fin d) ℝ N.Algebra) (x : N.Algebra) : ℝ :=
  ‖(EuclideanSpace.equiv (Fin d) ℝ).symm (B.equivFun x)‖

/-- The functional descends to the abelianization and is integer-valued
on the logarithms of the actual group lattice. -/
def IsHorizontalCharacter {N : NilpotentLieGroup.{v,w}} (Γ : Subgroup N.G)
    (χ : N.Algebra →ₗ[ℝ] ℝ) : Prop :=
  (∀ x y : N.Algebra, χ ⁅x, y⁆ = 0) ∧
  ∀ γ ∈ Γ, ∃ a : ℤ, χ (N.log γ) = (a : ℝ)

/-- The logarithm of the defect on a retained record. -/
noncomputable def logDefect {N : NilpotentLieGroup.{v,w}} {n : ℕ}
    (N₀ : ℝ) (z : Fin n → ℝ) (c ε U : ℝ) (W : N.Algebra)
    (γ : Record n → N.G) (e : Record n) : N.Algebra :=
  N.log (N.exp (normalizedGap N₀ z c ε U e • W) * (γ e)⁻¹)

/-- Corollary F.2, with group complexity and character height measured in the
adapted integral basis. The bound is uniform when the group, lattice and
direction vary with the scale. -/
def characterGroupStatement : Prop :=
  ∀ d s k : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (D : ℕ) (Δ b K H : ℝ),
      1 ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta → 1 ≤ b → 1 ≤ K → 0 ≤ H →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
    ∀ {ι : Type u} (l : Filter ι) (N T r c ε U : ι → ℝ)
      (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
      (E : (i : ι) → Finset (Record (n i)))
      (G : ι → NilpotentLieGroup.{v,w}) (X : (i : ι) → FilteredNilmanifold (G i) k)
      (B : (i : ι) → AdaptedIntegralBasis (X i) d)
      (W : (i : ι) → (G i).Algebra) (γ : (i : ι) → Record (n i) → (G i).G),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T →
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

end LocalUniformity.CharacterGroupSpec
