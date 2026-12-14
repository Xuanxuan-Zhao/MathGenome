import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Atoms
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.Order.Compact

open Set MeasureTheory
open scoped BigOperators

namespace LocalUniformity.SelSpec

noncomputable section

universe u v
set_option linter.checkUnivs false

def rationalDisc : Set ℂ :=
  Metric.closedBall 0 1 ∩ Set.range
    (fun q : ℚ × ℚ => Complex.equivRealProdCLM.symm ((q.1 : ℝ), (q.2 : ℝ)))

def RationalPolynomial {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (p : M.AdaptedPolynomial) : Prop :=
  ∀ i j, ∃ q : ℚ, (q : ℝ) = B.basis.repr (p.coefficient i) j

def rationalAtoms {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (F : M.Quotient → ℂ) (I : ShortInterval) : Set (IntervalSample I) :=
  {0} ∪ {a | ∃ (c : ℂ) (p : M.AdaptedPolynomial), c ∈ rationalDisc ∧
    RationalPolynomial B p ∧ a = sampleOn I (fun n => c * AtomSpec.nilsequence F p n)}

def rationalDiscType := type_of% @rationalDisc
def rationalPolynomialType.{a,b} := type_of% @RationalPolynomial.{a,b}
def rationalAtomsType.{a,b} := type_of% @rationalAtoms.{a,b}

def rationalDiscStatement : Prop :=
  rationalDisc.Countable ∧ closure rationalDisc = Metric.closedBall 0 1

def rationalAtomsStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ) (I : ShortInterval),
    B.LipschitzObservable F →
    (rationalAtoms B F I).Countable ∧
      closure (rationalAtoms B F I) = closure (AtomSpec.atomSet F I)

def rationalConvexHullStatement.{a} : Prop :=
  ∀ {E : Type a} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module ℚ E] [IsScalarTower ℚ ℝ E] {S T : Set E},
    S.Countable → closure S = closure T →
    (convexHull ℚ S).Countable ∧ closure (convexHull ℚ S) = closure (convexHull ℝ T)

def atomHullListStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (_hF : AtomSpec.IsFixedObservable B F)
    (ι : Type) [Fintype ι] (I : ι → ShortInterval),
    let T := Set.pi Set.univ (fun p => AtomSpec.closedAtomHull F (I p))
    IsCompact T ∧
      ∃ a : ℕ → (∀ p, IntervalSample (I p)),
        (∀ i p, a i p ∈ convexHull ℚ (rationalAtoms B F (I p))) ∧
        closure (Set.range a) = T

def measurableWindowsStatement.{a,b} : Prop :=
  ∀ {Z : Type a} [MeasurableSpace Z] {ι : Type b} [Countable ι]
    (I : Z → ι → ShortInterval),
    (∀ i, Measurable fun z => (I z i).v) →
    (∀ i, Measurable fun z => (I z i).length) →
    Measurable (fun z i => (I z i).integers)

def windowAverageStatement.{a} : Prop :=
  ∀ {Z : Type a} [MeasurableSpace Z] (I : Z → ShortInterval)
    (w : Z → ℤ → ℝ) (f : Z → IntegerSequence),
    Measurable (fun z => (I z).v) → Measurable (fun z => (I z).length) →
    (∀ n, Measurable fun z => w z n) → (∀ n, Measurable fun z => f z n) →
    Measurable (fun z => (I z).average (f z) (w z))

/-- Measurability on every cell of a countable measurable partition. -/
def fiberMeasurableStatement.{a,b,c} : Prop :=
  ∀ {Z : Type a} {J : Type b} {B : Type c} [MeasurableSpace Z] [Countable J]
    [MeasurableSpace J] [MeasurableSingletonClass J] [MeasurableSpace B]
    (j : Z → J) (f : Z → B), Measurable j →
    (∀ s : J, Measurable (fun z : {z // j z = s} => f z)) → Measurable f

/-- Uniformly bounded finite-window averages on a finite-measure location range.
The finite envelope may contain the integer points of several windows. -/
def windowAverageIntegrableStatement.{a} : Prop :=
  ∀ {Z : Type a} [MeasurableSpace Z] (μ : Measure Z) (S : Set Z)
    (I : Z → ShortInterval) (w : Z → ℤ → ℝ) (f : Z → IntegerSequence)
    (J : Finset ℤ) (L C : ℝ),
    MeasurableSet S → μ S < ⊤ →
    Measurable (fun z => (I z).v) → Measurable (fun z => (I z).length) →
    (∀ n, Measurable fun z => w z n) → (∀ n, Measurable fun z => f z n) →
    0 < L → 0 ≤ C →
    (∀ z ∈ S, (I z).integers ⊆ J ∧ L ≤ (I z).length ∧
      ∀ n ∈ (I z).integers, ‖(w z n : ℂ) * f z n‖ ≤ C) →
    IntegrableOn (fun z => (I z).average (f z) (w z)) S μ

/-- A family of tests on each fixed finite projection, including products
restricted to that projection. -/
def windowSupStatement.{a} : Prop :=
  ∀ {Z : Type a} [MeasurableSpace Z] (J : Z → Finset ℤ)
    (T : (s : Finset ℤ) → Set (s → ℂ))
    (f : (s : Finset ℤ) → {z // J z = s} → (s → ℂ) → ℝ),
    Measurable J →
    (∀ s, (T s).Nonempty) →
    (∀ s, IsCompact (closure (T s))) →
    (∀ s x, Continuous (f s x)) →
    (∀ s t, Measurable fun x => f s x t) →
    Measurable (fun z => ⨆ t : T (J z), f (J z) ⟨z, rfl⟩ t)

/-- Near-maximizing samples are measurable on moving windows. The selected
sample can be extended by zero to a common integer sequence space. -/
def windowSupSelectionStatement.{a} : Prop :=
  ∀ {Z : Type a} [MeasurableSpace Z] (J : Z → Finset ℤ)
    (T : (s : Finset ℤ) → Set (s → ℂ))
    (f : (s : Finset ℤ) → {z // J z = s} → (s → ℂ) → ℝ),
    Measurable J →
    (∀ s, (T s).Nonempty) →
    (∀ s, IsCompact (closure (T s))) →
    (∀ s x, Continuous (f s x)) →
    (∀ s t, Measurable fun x => f s x t) →
    ∀ ε : ℝ, 0 < ε →
      ∃ a : Z → IntegerSequence, Measurable a ∧
        (∀ z n, n ∉ J z → a z n = 0) ∧
        ∀ z, (fun n : J z => a z n) ∈ T (J z) ∧
          (⨆ t : T (J z), f (J z) ⟨z, rfl⟩ t) - ε <
            f (J z) ⟨z, rfl⟩ (fun n : J z => a z n)

def discrepancyStatement.{a,b,c} : Prop :=
  ∀ {Z : Type a} [MeasurableSpace Z]
    {P : Type b} [TopologicalSpace P] [MeasurableSpace P]
    {T : Type c} [TopologicalSpace T] [SecondCountableTopology T] [CompactSpace T] [Nonempty T]
    (f : Z → P → T → ℝ),
    (∀ z, Continuous (fun p : P × T => f z p.1 p.2)) →
    (∀ t, Measurable (fun p : Z × P => f p.1 p.2 t)) →
    (∀ z, Continuous (fun p => ⨆ t, f z p t)) ∧
      Measurable (fun p : Z × P => ⨆ t, f p.1 p.2 t)

/-- The common optimal error and the first admissible list entry. The override
permits the actual zero output whenever it attains the optimum on zero input. -/
def selectionStatement.{a,b,c} : Prop :=
  ∀ {Z : Type a} [MeasurableSpace Z]
    {A : Type b} [TopologicalSpace A] [CompactSpace A] [MeasurableSpace A]
    {U : Type c} [TopologicalSpace U] [CompactSpace U] [MeasurableSpace U]
    (a₀ : ℕ → A) (u₀ : ℕ → U) (D : Z → A → U → ℝ),
    DenseRange a₀ → DenseRange u₀ →
    (∀ z, Continuous (fun p : A × U => D z p.1 p.2)) →
    (∀ j, Measurable (fun p : Z × A => D p.1 p.2 (u₀ j))) →
    let m := fun z a => ⨅ u, D z a u
    let e := fun z => ⨆ a, m z a
    (∀ z a, m z a = ⨅ j, D z a (u₀ j)) ∧
    (∀ z, e z = ⨆ i, ⨅ j, D z (a₀ i) (u₀ j)) ∧
    Measurable (fun p : Z × A => m p.1 p.2) ∧ Measurable e ∧
    ∀ (a : Z → A), Measurable a →
      ∀ (ε : ℝ), 0 < ε →
        ∀ (S : Set Z) (uZero : U), MeasurableSet S →
          (∀ z ∈ S, D z (a z) uZero = m z (a z)) →
          ∃ (j : Z → ℕ) (u : Z → U), Measurable j ∧ Measurable u ∧
            (∀ z, D z (a z) (u₀ (j z)) < m z (a z) + ε ∧
              ∀ i < j z, m z (a z) + ε ≤ D z (a z) (u₀ i)) ∧
            (∀ z ∈ S, u z = uZero) ∧ (∀ z ∉ S, u z = u₀ (j z)) ∧
            (∀ z, D z (a z) (u z) < m z (a z) + ε ∧
              D z (a z) (u z) < e z + ε)

def localCorrelationStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k d : ℕ} {M : FilteredNilmanifold N k}
    (B : AdaptedIntegralBasis M d) (F : M.Quotient → ℂ)
    (_hF : AtomSpec.IsFixedObservable B F) (f : ArithmeticSequence)
    (h : OneBounded f),
    (∀ H, Measurable fun x => AtomSpec.localCorrelation F f x H) ∧
    (∀ X H : ℝ, 0 < H → H ≤ X →
      IntegrableOn (fun x => AtomSpec.localCorrelation F f x H) (Set.Icc X (2 * X)))

end

end LocalUniformity.SelSpec
