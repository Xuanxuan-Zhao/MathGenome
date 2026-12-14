import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Graded
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMulti

open scoped BigOperators

namespace LocalUniformity.SplittingSpec

open InvSizeSpec InvPolySpec InvMultidegreeDataSpec

noncomputable section

universe u v

/-- A controlled factor realized on a nilmanifold in finite-dimensional real coordinates. -/
def IsMultidegreeFactor {r : ℕ} (D : DegreeSet r) (S : LowerSet (Fin r → ℕ))
    (A : ℝ) (C : ℕ) (f : (Fin r → ℝ) → ℂ) : Prop :=
  ∃ (N : NilpotentLieGroup.{0,0}) (D' : DegreeSet r)
    (M : FilteredNilmanifold N D.bound) (d : ℕ) (B : AdaptedIntegralBasis M d)
    (L : Filtration N D') (F : ScalarTest L M),
    D'.indices = D.indices ∩ (S : Set (Fin r → ℕ)) ∧ D'.bound = D.bound ∧
    N.lowerCentral (D.bound + 1) = ⊥ ∧ F.IsControlled B A C ∧ F.eval = f

/-- One-variable ordinary degree, with controlled model and observable. -/
def IsOrdinaryFactor (k : ℕ) (A : ℝ) (C : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ (N : NilpotentLieGroup.{0,0}) (M : FilteredNilmanifold N k) (d : ℕ)
    (B : AdaptedIntegralBasis M d) (p : AdaptedPolynomial M.toFilteredLieGroup 1)
    (F : M.Quotient → ℂ),
    ControlledCount A C d ∧ B.structureConstantsHeightAtMost (Q A C) ∧
    ControlledObservable B A C F ∧
    ∀ x : ℝ, F (QuotientGroup.mk (p.eval (fun _ => x))) = f x

/-- The output exponent controls the number and complexity of the summands at the
independently prescribed precision. The estimate holds on the entire parameter space. -/
def splittingStatement : Prop :=
  ∀ r K s k m C p : ℕ, ∃ C' : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ} {D : DegreeSet r}
      (M : FilteredNilmanifold N k) (B : AdaptedIntegralBasis M d)
      (L : Filtration N D) (F : ScalarTest L M) (S : Fin (m + 1) → LowerSet (Fin r → ℕ))
      (A : ℝ),
      2 ≤ A → D.bound ≤ K → N.lowerCentral (s + 1) = ⊥ → F.IsControlled B A C →
      (∀ α ∈ D.indices, ∃ j, α ∈ S j) →
      ∃ (l : ℕ) (f : Fin l → Fin (m + 1) → (Fin r → ℝ) → ℂ),
        (l : ℝ) ≤ Q A C' ∧ (∀ i j, IsMultidegreeFactor D (S j) A C' (f i j)) ∧
        ∀ x, ‖F.eval x - ∑ i, ∏ j, f i j x‖ ≤ precision A p

/-- In total degree, the first factor is independent of the shift and the
second has uniformly controlled degree at most t - 1 after fixing the shift. -/
def ordinarySplittingStatement : Prop :=
  ∀ t s C p : ℕ, 1 ≤ t → ∃ C' : ℕ,
    ∀ {N : NilpotentLieGroup.{u,v}} {d : ℕ}
      (M : FilteredNilmanifold N t) (B : AdaptedIntegralBasis M d)
      (g : AdaptedPolynomial M.toFilteredLieGroup 2) (F : M.Quotient → ℂ) (A : ℝ),
      2 ≤ A → N.lowerCentral (s + 1) = ⊥ → ControlledCount A C d →
      B.structureConstantsHeightAtMost (Q A C) → ControlledObservable B A C F →
      ∃ (l : ℕ) (b : Fin l → ℝ → ℂ) (c : Fin l → ℝ → ℝ → ℂ),
        (l : ℝ) ≤ Q A C' ∧
        (∀ i, IsOrdinaryFactor t A C' (b i)) ∧
        (∀ i h, IsOrdinaryFactor (t - 1) A C' (c i h)) ∧
        (t = 1 → ∀ i h n, c i h n = c i h 0) ∧
        ∀ h n : ℝ, ‖F (QuotientGroup.mk (g.eval ![h, n])) -
          ∑ i, b i n * c i h n‖ ≤ precision A p

end

end LocalUniformity.SplittingSpec
