import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FiniteInverse
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NilOrbitEntropy

open Set LocalUniformity
open LocalUniformity.AtomSpec (IsFixedObservable nilsequence)
open OrdinaryV89 OrdinaryV89.FiniteInverse OrdinaryV89.NilOrbitEntropy
open OrdinaryV89.ShiftClosure
open scoped BigOperators

namespace ShiftLimits.Classical.NilWords.Spec

/-- The list, the positive correlation threshold and the minimum length are
chosen before the word and its integer offset. -/
def detection : Prop :=
  ∀ (s : ℕ), 2 ≤ s → ∀ δ : ℝ, 0 < δ → δ < 1 / 2 →
    ∃ (c : ℝ) (m₀ : ℕ), 0 < c ∧ 0 < m₀ ∧
      ∃ (L : ℕ) (tests : Fin L → FixedTest (s - 1)) (R : ℝ), 2 ≤ R ∧
        (∀ i, ((tests i).dim : ℝ) ≤ R ∧
          (tests i).basis.structureConstantsHeightAtMost R ∧
          (tests i).basis.lipschitzNorm (tests i).observable ≤ R) ∧
        ∀ (m : ℕ), m₀ ≤ m → ∀ f : OrdinaryV89.IntegerSequence,
          (∀ n ∈ (blockInterval m).integers, ‖f n‖ ≤ 1) →
          δ ≤ blockGowers s m f →
          ∀ a : ℤ, ∃ (i : Fin L) (g : (tests i).space.AdaptedPolynomial),
            c * (m : ℝ) ≤
              ‖∑ n ∈ (blockInterval m).integers, f n * nilsequence (tests i).observable g (n + a)‖

/-- Translation preserves the real adapted polynomial family. -/
def translation.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (_B : AdaptedIntegralBasis M d) (g : M.AdaptedPolynomial) (a : ℝ),
    ∃ q : M.AdaptedPolynomial, FilteredLieGroup.AdaptedPolynomial.eval q =
      fun t => FilteredLieGroup.AdaptedPolynomial.eval g (t + a)

/-- The polynomial word family and its product closure are invariant under the
one-sided left shift. -/
def shiftInvariance.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (hF : IsFixedObservable B F),
      let S := range (nilWord F hF.2.2)
      leftShift '' S = S ∧ leftShift '' closure S = closure S

/-- A polynomial bound for closed sup-norm prefix covers of the shift closure. -/
def polynomialCovers.{u,v} : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (hF : IsFixedObservable B F),
    ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∃ C : ℕ, ∀ n : ℕ,
      ∃ L : Finset (Fin n → ℂ),
        PrefixCover (closure (range (nilWord F hF.2.2))) ε n L ∧
          (L.card : ℝ) ≤ A * (1 + (n : ℝ)) ^ C

/-- The one-sided word closure is a compact zero-entropy shift system. Each
polynomial word is realized by the orbit of a point under evaluation at zero. -/
def orbitEntropy.{u,v} : Prop :=
  ∃ m : MetricSpace Word,
    m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Word) ∧
    (∀ x y : Word, @dist Word m.toDist x y = wordDistance x y) ∧
    letI : MetricSpace Word := m
    ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ} {M : FilteredNilmanifold N k}
      (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (hF : IsFixedObservable B F),
      let Y := ClosedWords (range (nilWord F hF.2.2))
      Nonempty Y ∧ CompactSpace Y ∧
      ∃ T : Y → Y, (∀ x : Y, leftShift x.val = (T x).val) ∧
        Continuous T ∧ HasZeroOrbitBallEntropy T ∧
        Dynamics.coverEntropy T univ = 0 ∧
        Continuous (fun x : Y => (x.val 0 : ℂ)) ∧
        ∀ g : M.AdaptedPolynomial, ∃ x : Y, ∀ j : ℕ,
          ((T^[j] x).val 0 : ℂ) = nilsequence F g (j : ℤ)

end ShiftLimits.Classical.NilWords.Spec
