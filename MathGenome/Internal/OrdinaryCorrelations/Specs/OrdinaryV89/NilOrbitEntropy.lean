import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NilDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShiftClosure

open Set LocalUniformity
open OrdinaryV89.ShiftClosure

namespace OrdinaryV89.NilOrbitEntropy

noncomputable section
set_option linter.checkUnivs false

/-- The nonnegative word of an adapted polynomial in the fixed observable. -/
def nilWord {N : NilpotentLieGroup.{u,v}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (hF : ∀ x, ‖F x‖ ≤ 1) (g : M.AdaptedPolynomial) : Word :=
  fun j => ⟨AtomSpec.nilsequence F g (j : ℤ), hF _⟩

namespace Spec

def nilWordType.{u,v} := type_of% @nilWord.{u,v}
def nilWordValue.{u,v} : nilWordType.{u,v} := @nilWord.{u,v}

def translationStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (_B : AdaptedIntegralBasis M d) (g : M.AdaptedPolynomial) (r : ℝ),
      ∃ q : M.AdaptedPolynomial, ∀ t : ℝ, FilteredNilmanifold.AdaptedPolynomial.eval M q t =
        FilteredNilmanifold.AdaptedPolynomial.eval M g (t + r)

def polynomialCoversStatement.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (hF : AtomSpec.IsFixedObservable B F),
    ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, ∀ n : ℕ,
      ∃ L : Finset (Fin n → ℂ),
        PrefixCover (closure (range (nilWord F hF.2.2))) δ n L ∧
          (L.card : ℝ) ≤ A * (1 + (n : ℝ)) ^ C

def orbitEntropyStatement.{u,v} : Prop :=
  ∃ m : MetricSpace Word,
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Word) ∧
    (∀ x y : Word, @dist Word m.toDist x y = wordDistance x y) ∧
    letI : MetricSpace Word := m
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (hF : AtomSpec.IsFixedObservable B F),
      let Y := ClosedWords (range (nilWord F hF.2.2))
      Nonempty Y ∧ CompactSpace Y ∧
      ∃ T : Y → Y, (∀ x : Y, leftShift x.val = (T x).val) ∧
        Continuous T ∧ HasZeroOrbitBallEntropy T ∧
        Continuous (fun x : Y => (x.val 0 : ℂ)) ∧
        ∀ g : M.AdaptedPolynomial, ∃ x : Y, ∀ j : ℕ,
          (((T^[j] x).val 0 : K) : ℂ) = AtomSpec.nilsequence F g (j : ℤ)

end Spec
end
end OrdinaryV89.NilOrbitEntropy
