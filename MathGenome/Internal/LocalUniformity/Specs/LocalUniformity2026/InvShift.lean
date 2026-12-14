import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvUnit
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvVertical

open scoped BigOperators

namespace LocalUniformity.InvShiftSpec

open InvSizeSpec InvExtensionSpec InvMultidegreeDataSpec InvPolySpec

noncomputable section

universe u v

/-- The actual top Lie layer, expressed as a submodule using the adapted flag. -/
def topLayer {N : NilpotentLieGroup.{u,v}} {t d : ℕ}
    {M : FilteredNilmanifold N t} (B : AdaptedIntegralBasis M d) :
    Submodule ℝ N.Algebra :=
  basisTail (fun i => B.basis i) (B.adapted_tail t).choose

/-- An ordinary one-variable controlled test on integer arguments.
Degree zero has the constant-test convention. -/
def ControlledTest.{a,b} (A : ℝ) (C t : ℕ) (f : ℤ → ℂ) : Prop :=
  if t = 0 then
    ∃ z : ℂ, ‖z‖ ≤ Q A C ∧ ∀ n, f n = z
  else
    ∃ (N : NilpotentLieGroup.{a,b}) (d : ℕ) (M : FilteredNilmanifold N t)
      (B : AdaptedIntegralBasis M d) (g : M.AdaptedPolynomial) (F : M.Quotient → ℂ),
      ControlledModel B A C ∧ ControlledObservable B A C F ∧
      ∀ n, f n = F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ)))

/-- The equal-frequency shifted product loses one degree uniformly in the shift. -/
def shiftStatement.{a,b} : Prop :=
  ∀ s t C : ℕ, 0 < t → ∃ D : ℕ,
  ∀ (A : ℝ) (N : NilpotentLieGroup.{a,b}) (d : ℕ) (M : FilteredNilmanifold N t)
    (B : AdaptedIntegralBasis M d) (g : M.AdaptedPolynomial)
    (η : topLayer B →ₗ[ℝ] ℝ) (F F' : M.Quotient → ℂ),
    2 ≤ A → N.lowerCentral (s + 1) = ⊥ → ControlledModel B A C →
    ControlledObservable B A C F → ControlledObservable B A C F' →
    HasVerticalFrequency M η F → HasVerticalFrequency M η F' →
    ∀ x : ℤ, ControlledTest.{a,b} A D (t - 1) (fun n =>
      F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g ((n + x : ℤ) : ℝ))) *
        conjugate (F' (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ)))))

/-- The unshifted factors are chosen once, with a common term count for all shifts.
The bounds use exponents independent of the input test, hence uniform in families. -/
def splitShiftStatement.{a,b} : Prop :=
  ∀ s t C P : ℕ, 0 < t → ∃ D : ℕ,
  ∀ (A : ℝ) (N : NilpotentLieGroup.{a,b}) (d : ℕ) (M : FilteredNilmanifold N t)
    (B : AdaptedIntegralBasis M d) (g : M.AdaptedPolynomial) (F : M.Quotient → ℂ),
    2 ≤ A → N.lowerCentral (s + 1) = ⊥ → ControlledModel B A C →
    ControlledObservable B A C F →
    ∃ (m : ℕ) (b : Fin m → ℤ → ℂ) (c : Fin m → ℤ → ℤ → ℂ),
      (m : ℝ) ≤ Q A D ∧
      (∀ i, ControlledTest.{a,b} A D t (b i)) ∧
      (∀ i x, ControlledTest.{a,b} A D (t - 1) (c i x)) ∧
      ∀ x n : ℤ,
        ‖F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g ((n + x : ℤ) : ℝ))) -
          ∑ i, b i n * c i x n‖ ≤ precision A P

end

end LocalUniformity.InvShiftSpec
