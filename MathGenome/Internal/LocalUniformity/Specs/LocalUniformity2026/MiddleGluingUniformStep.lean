import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluingLocalStep

open Filter

namespace LocalUniformity.MiddleGluingUniformStepSpec

open MiddleGluingSpec MiddleGluingLocalStepSpec BchSpec

universe u v

/-- A common polynomial and its two grid factors belong to the current stage. -/
def stageRelationValue {k : ℕ} (M : Model.{u,v} k) (L : LieFiltration M.group k)
    (m : ℕ) (H Q : ℝ) (S : Finset ℕ) (r : ℕ → ℕ) (g : ℝ → M.group.G)
    (e b ρ : ℕ → ℝ → M.group.G) : Prop :=
  InStage M.middle L m g ∧
    ∀ p ∈ S, InStage M.middle L m (e p) ∧ InStage M.middle L m (ρ p) ∧
      M.middle.Contains (b p) ∧ M.basis.smoothOn (e p) (gridInterval H) Q ∧
      M.basis.denominatorAtMost (ρ p) Q ∧ restrictGrid p (r p) g = e p * b p * ρ p

def stageRelationType := type_of% @stageRelationValue.{u,v}

/-- One uniform transition, leaving the middle factor and the residue unchanged
on every retained label. The Lie filtration represents the model's own layers. -/
def uniformStepStatement : Prop :=
  ∀ (k j m : ℕ), 1 ≤ j →
  ∀ (c d A : ℝ), 0 < c → c ≤ d → 0 < A →
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι : Type} (l : Filter ι) (t h P V : ι → ℝ)
      (M : ι → Model.{u,v} k) (L : (x : ι) → LieFiltration (M x).group k)
      (S : ι → Finset ℕ) (r : ι → ℕ → ℕ) (g : (x : ι) → ℝ → (M x).group.G)
      (e b ρ : (x : ι) → ℕ → ℝ → (M x).group.G),
      QuantSpec.GrowthRegime l t h P →
      (∀ᶠ x in l, c * (h x * P x ^ j) ≤ V x ∧ V x ≤ d * (h x * P x ^ j)) →
      (∀ᶠ x in l,
        let Q := Real.exp (t x ^ A)
        (∀ i, ((L x).layer i : Set (M x).group.Algebra) = (M x).manifold.lieLayer i) ∧
        ((M x).dim : ℝ) ≤ t x ^ A ∧
        (M x).basis.structureConstantsHeightAtMost Q ∧
        (M x).middle.HeightAtMost (M x).basis.basis Q ∧
        P x / Q ≤ ((S x).card : ℝ) ∧
        (∀ p ∈ S x, p.Prime ∧ P x ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P x ∧
          1 ≤ r x p ∧ r x p ≤ p) ∧
        stageRelationValue (M x) (L x) m (V x / P x) Q (S x) (r x) (g x) (e x) (b x) (ρ x)) →
      ∀ᶠ x in l,
        let Q := Real.exp (t x ^ C)
        ∃ (U : Finset ℕ) (g₂ : ℝ → (M x).group.G) (e₂ ρ₂ : ℕ → ℝ → (M x).group.G),
          U ⊆ S x ∧ P x / Q ≤ (U.card : ℝ) ∧
          stageRelationValue (M x) (L x) (m + 1) (V x / P x) Q U (r x) g₂ e₂ (b x) ρ₂

end LocalUniformity.MiddleGluingUniformStepSpec
