import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpGaps
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpGaussian
import Mathlib.Analysis.Normed.Operator.Basic

open Filter
open scoped RealInnerProductSpace

namespace LocalUniformity.CharacterTestSpec

open SpGaussianSpec SpGapsSpec

universe u

/-- The defect after subtracting the lattice point with index `latticeIndex e`. -/
noncomputable def defect {n d : ℕ} (N : ℝ) (z : Fin n → ℝ) (c ε U : ℝ)
    (A : Mat d) (W : Space d) (latticeIndex : Record n → Indices d) (e : Record n) : Space d :=
  normalizedGap N z c ε U e • W - latticePoint A (latticeIndex e)

/-- The integral dual is specified by testing against all lattice points.
The real inner product identifies a character with its representing vector. -/
def IsCharacter {d : ℕ} (A : Mat d) (χ : Space d) : Prop :=
  ∀ k : Indices d, ∃ a : ℤ, inner ℝ χ (latticePoint A k) = (a : ℝ)

/-- Lemma F.1, uniformly in the moving data at divergent scales.
The large exponent multiplier depends only on the domain dimension. The constants
in the two character evaluations may depend on the fixed list bounds and exponents. -/
def characterTestStatement : Prop :=
  ∀ d : ℕ, ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ (m D : ℕ) (Δ b C K H : ℝ),
    1 ≤ D → 0 < Δ → Δ ≤ WidthSpec.delta → 1 ≤ b → C₀ ≤ C → 1 ≤ K → 0 ≤ H →
    ∃ K₁ K₂ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧
      ∀ {ι : Type u} (l : Filter ι) (N T r c ε U : ι → ℝ)
        (n : ι → ℕ) (z : (i : ι) → Fin (n i) → ℝ)
        (E : (i : ι) → Finset (Record (n i)))
        (A : ι → Mat d) (W : ι → Space d) (M : ι → Space d →L[ℝ] Space m)
        (latticeIndex : (i : ι) → Record (n i) → Indices d),
      Tendsto N l atTop →
      SpScaleSpec.GramRequirement l D Δ (fun i => Real.log (N i)) T →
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

end LocalUniformity.CharacterTestSpec
