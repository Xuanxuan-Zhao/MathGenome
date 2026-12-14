import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Geom
import Mathlib.Analysis.Convex.Topology
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory
open scoped BigOperators

namespace LocalUniformity

noncomputable section

universe u v
set_option linter.checkUnivs false

/-- The finite space of complex values on the integer points of the window. -/
abbrev IntervalSample (I : ShortInterval) := (↑I.integers : Type) → ℂ

def sampleOn (I : ShortInterval) (a : IntegerSequence) : IntervalSample I :=
  fun n => a n

namespace AtomSpec

variable {N : NilpotentLieGroup.{u, v}} {k d : ℕ}
variable {M : FilteredNilmanifold N k}

/-- The fixed test data of §1, with degree bounded by the positive parameter k. -/
def IsFixedObservable (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) : Prop :=
  1 ≤ k ∧ B.LipschitzObservable F ∧ ∀ x, ‖F x‖ ≤ 1

/-- The nilsequence of an adapted real polynomial, using the cosets g(n)Γ. -/
def nilsequence (F : M.Quotient → ℂ) (g : M.AdaptedPolynomial) : IntegerSequence :=
  fun n => F (QuotientGroup.mk (FilteredLieGroup.AdaptedPolynomial.eval g (n : ℝ)))

def conjugateObservable (F : M.Quotient → ℂ) : M.Quotient → ℂ :=
  fun x => conjugate (F x)

def normalizeObservable (F : M.Quotient → ℂ) (C : ℝ) : M.Quotient → ℂ :=
  fun x => F x / ((max 1 C : ℝ) : ℂ)

/-- The zero sample and the restrictions of c F(g(n)Γ) for c in the closed unit disc. -/
def atomSet (F : M.Quotient → ℂ) (I : ShortInterval) : Set (IntervalSample I) :=
  {0} ∪ {a | ∃ (c : ℂ) (g : M.AdaptedPolynomial), ‖c‖ ≤ 1 ∧
    a = sampleOn I (fun n => c * nilsequence F g n)}

def atomConvexHull (F : M.Quotient → ℂ) (I : ShortInterval) : Set (IntervalSample I) :=
  convexHull ℝ (atomSet F I)

/-- The paper's 𝒜_I in the topology of the finite sample space. -/
def closedAtomHull (F : M.Quotient → ℂ) (I : ShortInterval) : Set (IntervalSample I) :=
  closure (atomConvexHull F I)

/-- The pointwise supremum, with a fresh unrestricted polynomial at each centre x. -/
def localCorrelation (F : M.Quotient → ℂ) (f : ArithmeticSequence) (x H : ℝ) : ℝ :=
  ⨆ g : M.AdaptedPolynomial,
    ‖∑ n ∈ (ShortInterval.mk x H).integers, zeroExtend f n * nilsequence F g n‖

/-- The unnormalized short-interval integral from §1, on 0 < H ≤ X. -/
def localUniformity (F : M.Quotient → ℂ) (f : ArithmeticSequence) (X H : ℝ) : ℝ :=
  ∫ x in Set.Icc X (2 * X), localCorrelation F f x H

def intervalSampleType := type_of% @IntervalSample
def intervalSampleValue : intervalSampleType := @IntervalSample
def sampleOnType := type_of% @sampleOn
def isFixedObservableType.{a, b} := type_of% @IsFixedObservable.{a, b}
def nilsequenceType.{a, b} := type_of% @nilsequence.{a, b}
def conjugateObservableType.{a, b} := type_of% @conjugateObservable.{a, b}
def normalizeObservableType.{a, b} := type_of% @normalizeObservable.{a, b}
def atomSetType.{a, b} := type_of% @atomSet.{a, b}
def atomConvexHullType.{a, b} := type_of% @atomConvexHull.{a, b}
def closedAtomHullType.{a, b} := type_of% @closedAtomHull.{a, b}
def localCorrelationType.{a, b} := type_of% @localCorrelation.{a, b}
def localUniformityType.{a, b} := type_of% @localUniformity.{a, b}

def zeroAtomStatement.{a, b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a, b}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (I : ShortInterval), 0 ∈ atomSet F I

def rotateAtomStatement.{a, b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a, b}} {k : ℕ} {M : FilteredNilmanifold N k}
    (F : M.Quotient → ℂ) (I : ShortInterval) (a : IntervalSample I) (c : ℂ),
    ‖c‖ ≤ 1 → a ∈ atomSet F I → (fun n => c * a n) ∈ atomSet F I

def conjugateObservableStatement.{a, b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a, b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ),
    IsFixedObservable B F → IsFixedObservable B (conjugateObservable F)

def normalizeObservableStatement.{a, b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a, b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (C : ℝ),
    1 ≤ k → B.LipschitzObservable F → (∀ x, ‖F x‖ ≤ C) →
    IsFixedObservable B (normalizeObservable F C) ∧
      ∀ x, ((max 1 C : ℝ) : ℂ) * normalizeObservable F C x = F x

def closedAtomHullUnitBoundStatement.{a, b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a, b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (I : ShortInterval),
    IsFixedObservable B F → ∀ a ∈ closedAtomHull F I, ∀ n, ‖a n‖ ≤ 1

end AtomSpec

end

end LocalUniformity
