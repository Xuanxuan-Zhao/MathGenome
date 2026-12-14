import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvPoly
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

namespace LocalUniformity.InvMultidegreeDataSpec

noncomputable section

universe u v w

/-- A lower set of multi-indices with a fixed total-degree bound. -/
structure DegreeSet (r : ℕ) where
  indices : Set (Fin r → ℕ)
  downwardClosed : IsLowerSet indices
  bound : ℕ
  totalDegree_le : ∀ α ∈ indices, InvPolySpec.totalDegree α ≤ bound

/-- The multidegree bound specified by a tuple is its coordinatewise downward closure. -/
def tupleDegreeSet {r : ℕ} (b : Fin r → ℕ) : DegreeSet r where
  indices := Set.Iic b
  downwardClosed := fun _ _ hab hb => hab.trans hb
  bound := InvPolySpec.totalDegree b
  totalDegree_le := fun _ h => Finset.sum_le_sum fun i _ => h i

/-- Lie layers indexed by every multi-index, with the zero subspace off the allowed set. -/
structure Filtration (N : NilpotentLieGroup.{u, v}) {r : ℕ} (D : DegreeSet r) where
  layer : (Fin r → ℕ) → Submodule ℝ N.Algebra
  layer_zero : layer 0 = ⊤
  decreasing : Antitone layer
  trivial : ∀ α ∉ D.indices, layer α = ⊥
  bracket_mem : ∀ {α β} {X Y : N.Algebra}, X ∈ layer α → Y ∈ layer β →
    ⁅X, Y⁆ ∈ layer (α + β)

variable {N : NilpotentLieGroup.{u, v}} {k r d m : ℕ} {D : DegreeSet r}
  {M : FilteredNilmanifold N k} {L : Filtration N D}

/-- The ambient group and all layers are controlled in the same lattice coordinates. -/
def ControlledFiltration (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ)
    (L : Filtration N D) : Prop :=
  InvSizeSpec.ControlledCount A C d ∧
  B.structureConstantsHeightAtMost (InvSizeSpec.Q A C) ∧
  ∀ α ∈ D.indices,
    InvSizeSpec.ControlledSubspace A C ((L.layer α).map B.basis.equivFun.toLinearMap)

/-- Adapted log coefficients are unrestricted real vectors in the indicated layers. -/
structure Trajectory (L : Filtration N D) where
  coefficient : InvPolySpec.MultiIndex r D.bound → N.Algebra
  mem_layer : ∀ α, coefficient α ∈ L.layer α.val

def Trajectory.logPolynomial (p : Trajectory L) (x : Fin r → ℝ) : N.Algebra :=
  ∑ α : InvPolySpec.MultiIndex r D.bound, InvPolySpec.monomial α.val x • p.coefficient α

def Trajectory.eval (p : Trajectory L) (x : Fin r → ℝ) : N.G :=
  N.exp (p.logPolynomial x)

/-- The supremum norm plus the Lipschitz constant in the shared quotient distance. -/
def ControlledObservable {E : Type w} [NormedAddCommGroup E]
    (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ) (f : M.Quotient → E) : Prop :=
  ∃ s l : ℝ, 0 ≤ s ∧ 0 ≤ l ∧ s + l ≤ InvSizeSpec.Q A C ∧
    (∀ x, ‖f x‖ ≤ s) ∧
    ∀ x y, ‖f x - f y‖ ≤ l * B.quotientDistance x y

/-- A test is an observable evaluated along an adapted trajectory on one nilmanifold. -/
structure Test (L : Filtration N D) (M : FilteredNilmanifold N k) (E : Type w) where
  trajectory : Trajectory L
  observable : M.Quotient → E

def Test.eval {E : Type w} (f : Test L M E) (x : Fin r → ℝ) : E :=
  f.observable (QuotientGroup.mk (f.trajectory.eval x))

def Test.IsControlled {E : Type w} [NormedAddCommGroup E]
    (f : Test L M E) (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ) : Prop :=
  ControlledFiltration B A C L ∧ ControlledObservable B A C f.observable

abbrev ScalarTest (L : Filtration N D) (M : FilteredNilmanifold N k) :=
  Test L M ℂ

def ScalarTest.conj (f : ScalarTest L M) : ScalarTest L M :=
  ⟨f.trajectory, fun x => LocalUniformity.conjugate (f.observable x)⟩

/-- All components have the same trajectory and quotient. The target uses the Euclidean norm. -/
abbrev VectorTest (L : Filtration N D) (M : FilteredNilmanifold N k) (m : ℕ) :=
  Test L M (EuclideanSpace ℂ (Fin m))

def ControlledVectorObservable (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ)
    (f : M.Quotient → EuclideanSpace ℂ (Fin m)) : Prop :=
  (m : ℝ) ≤ InvSizeSpec.Q A C ∧ ControlledObservable B A C f

def VectorTest.IsControlled (f : VectorTest L M m) (B : AdaptedIntegralBasis M d)
    (A : ℝ) (C : ℕ) : Prop :=
  ControlledFiltration B A C L ∧ ControlledVectorObservable B A C f.observable

/-- A unit vector observable has Euclidean length one everywhere on the quotient. -/
def IsUnitVectorObservable (f : M.Quotient → EuclideanSpace ℂ (Fin m)) : Prop :=
  ∀ x, ‖f x‖ = 1

def VectorTest.IsUnit (f : VectorTest L M m) : Prop :=
  IsUnitVectorObservable f.observable

/-- Every component transforms under the same integral central frequency. -/
def HasVectorVerticalFrequency {T : Submodule ℝ N.Algebra} (η : T →ₗ[ℝ] ℝ)
    (f : M.Quotient → EuclideanSpace ℂ (Fin m)) : Prop :=
  (∀ (Z : T) (X : N.Algebra), ⁅(Z : N.Algebra), X⁆ = 0) ∧
  InvPolySpec.IntegralFrequency M η ∧
  ∀ (Z : T) (x : M.Quotient) (j : Fin m),
    f (N.exp (Z : N.Algebra) • x) j = additivePhase (η Z) * f x j

/-- A test with no nonconstant indices is constant, for either target. -/
def evalDegreeZeroStatement.{a, b, c} : Prop :=
  ∀ {N : NilpotentLieGroup.{a, b}} {k r : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {M : FilteredNilmanifold N k} {E : Type c}
    (f : Test L M E), D.indices ⊆ ({0} : Set (Fin r → ℕ)) →
      ∀ x, f.eval x = f.eval 0

/-- Scalar conjugation preserves the quantitative control at the same exponent. -/
def conjControlledStatement.{a, b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a, b}} {k r d : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {M : FilteredNilmanifold N k} (f : ScalarTest L M)
    (B : AdaptedIntegralBasis M d) (A : ℝ) (C : ℕ),
    f.IsControlled B A C → f.conj.IsControlled B A C

/-- Scalar conjugation of a test agrees with conjugation of its values. -/
def conjEvalStatement.{a, b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a, b}} {k r : ℕ} {D : DegreeSet r}
    {L : Filtration N D} {M : FilteredNilmanifold N k} (f : ScalarTest L M) x,
    f.conj.eval x = LocalUniformity.conjugate (f.eval x)

namespace Types

set_option linter.checkUnivs false

def DegreeSetType := type_of% @DegreeSet
def DegreeSetValue : DegreeSetType := @DegreeSet
def tupleDegreeSetType := type_of% @tupleDegreeSet
def FiltrationType := type_of% @Filtration
def FiltrationValue : FiltrationType := @Filtration
def ControlledFiltrationType := type_of% @ControlledFiltration
def TrajectoryType := type_of% @Trajectory
def TrajectoryValue : TrajectoryType := @Trajectory
def Trajectory_logPolynomialType := type_of% @Trajectory.logPolynomial
def Trajectory_evalType := type_of% @Trajectory.eval
def ControlledObservableType := type_of% @ControlledObservable
def TestType := type_of% @Test
def TestValue : TestType := @Test
def Test_evalType := type_of% @Test.eval
def Test_IsControlledType := type_of% @Test.IsControlled
def ScalarTestType := type_of% @ScalarTest
def ScalarTest_conjType := type_of% @ScalarTest.conj
def VectorTestType := type_of% @VectorTest
def ControlledVectorObservableType := type_of% @ControlledVectorObservable
def VectorTest_IsControlledType := type_of% @VectorTest.IsControlled
def IsUnitVectorObservableType := type_of% @IsUnitVectorObservable
def VectorTest_IsUnitType := type_of% @VectorTest.IsUnit
def HasVectorVerticalFrequencyType := type_of% @HasVectorVerticalFrequency

end Types

end

end LocalUniformity.InvMultidegreeDataSpec
