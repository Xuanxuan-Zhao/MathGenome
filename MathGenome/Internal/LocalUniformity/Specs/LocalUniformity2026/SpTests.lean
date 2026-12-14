import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Specdef
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.FiniteModels

namespace LocalUniformity.SpTestsSpec

open SpecdefSpec FiniteModelsSpec

universe u v

noncomputable section

/-- The stretched lower central series, with the original lattice. -/
def filtrationStatement.{a,b} : Prop :=
  ∀ (D k r : ℕ), 0 < k → 0 < r → r ≤ D →
    ∀ (N : NilpotentLieGroup.{a,b}) (l : ℕ) (X : FilteredNilmanifold N l),
    Nonempty (AdaptedIntegralBasis X r) →
    ∃ M : FilteredNilmanifold N (r * filtrationStretch D k r),
      M.lattice = X.lattice ∧ (∀ i, M.layer i = characteristicLayer N D k r i) ∧
      (∀ i, (M.layer i).Characteristic) ∧ Nonempty (AdaptedIntegralBasis M r)

/-- Construct the stretched model from the inherited integral basis. The lattice stays
the same and its two quotient metrics are compared on the same cosets. -/
def quantitativeFiltrationStatement.{a,b} : Prop :=
  ∀ (D k l : ℕ), ∃ C : ℕ,
    ∀ (r : ℕ), 0 < k → 0 < r → r ≤ D →
    ∀ (Q : ℝ), 1 ≤ Q →
    ∀ (N : NilpotentLieGroup.{a,b}) (X : FilteredNilmanifold N l)
      (B : AdaptedIntegralBasis X r),
      B.structureConstantsHeightAtMost Q →
      ∃ (M : FilteredNilmanifold N (r * filtrationStretch D k r))
        (E : AdaptedIntegralBasis M r),
        M.lattice = X.lattice ∧
        (∀ i, M.layer i = characteristicLayer N D k r i) ∧
        (∀ i, (M.layer i).Characteristic) ∧
        E.structureConstantsHeightAtMost ((2 * Q) ^ C) ∧
        (∀ i j : Fin r,
          RationalEntryHeightAtMost (B.basis.repr (E.basis i) j) ((2 * Q) ^ C) ∧
          RationalEntryHeightAtMost (E.basis.repr (B.basis i) j) ((2 * Q) ^ C)) ∧
        ∀ x y : N.G,
          let dX := B.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)
          let dM := E.quotientDistance (QuotientGroup.mk x) (QuotientGroup.mk y)
          dX ≤ (2 * Q) ^ C * dM ∧ dM ≤ (2 * Q) ^ C * dX

/-- The full-layer range includes the initial degree and the degree bound in any
strictly larger dimension. -/
def fullLayersStatement : Prop :=
  ∀ (D k r : ℕ), 0 < k → 0 < r → r ≤ D →
    k ≤ filtrationStretch D k r ∧
    ∀ r', 0 < r' → r < r' → r' ≤ D →
      r' * filtrationStretch D k r' ≤ filtrationStretch D k r

/-- The log coefficients may be arbitrary in the full layers. This applies both to the
initial trajectory and to logarithmic polynomials in the realized subgroup or quotient. -/
def accommodationStatement.{a,b} : Prop :=
  ∀ (D k r : ℕ), 0 < k → 0 < r → r ≤ D →
    ∀ (N : NilpotentLieGroup.{a,b})
      (M : FilteredNilmanifold N (r * filtrationStretch D k r)),
      (∀ i, M.layer i = characteristicLayer N D k r i) →
      ∀ (l : ℕ), l ≤ filtrationStretch D k r → ∀ c : Fin (l + 1) → N.Algebra,
        M.IsAdapted (fun t => N.exp (∑ i : Fin (l + 1), t ^ (i : ℕ) • c i))

/-- A fixed original one-bounded Lipschitz observable admits one complexity
allowance for every trajectory in its original model. -/
def initialTestsStatement.{a,b} : Prop :=
  ∀ (D k r : ℕ), 0 < k → 0 < r → r ≤ D →
    ∀ (N : NilpotentLieGroup.{a,b}) (X : FilteredNilmanifold N k)
      (B : AdaptedIntegralBasis X r) (F : X.Quotient → ℂ),
      B.LipschitzObservable F → (∀ x, ‖F x‖ ≤ 1) →
      ∃ Q : ℝ, 2 ≤ Q ∧ ∀ g : X.AdaptedPolynomial,
        IsTerminalNilsequence.{a,b} D k r Q (AtomSpec.nilsequence F g)

/-- Start with the smaller model carrying the inherited filtration and actual
lattice. Keep the observable values on each coset and accommodate every
logarithmic polynomial of the previous degree at a uniform power cost. -/
def reducedTestsStatement.{a,b} : Prop :=
  ∀ (D k : ℕ), ∃ C : ℕ,
    ∀ (r r' : ℕ), 0 < k → 0 < r' → r' < r → r ≤ D →
    ∀ (Q : ℝ), 1 ≤ Q →
    ∀ (N : NilpotentLieGroup.{a,b})
      (X : FilteredNilmanifold N (r * filtrationStretch D k r))
      (B : AdaptedIntegralBasis X r') (F : X.Quotient → ℂ),
      B.structureConstantsHeightAtMost Q → B.LipschitzObservable F →
      B.lipschitzNorm F ≤ Q → (∀ x, ‖F x‖ ≤ 1) →
      ∃ (M : FilteredNilmanifold N (r' * filtrationStretch D k r'))
        (E : AdaptedIntegralBasis M r') (F' : M.Quotient → ℂ),
        M.lattice = X.lattice ∧
        (∀ i, M.layer i = characteristicLayer N D k r' i) ∧
        E.structureConstantsHeightAtMost ((2 * Q) ^ C) ∧
        E.LipschitzObservable F' ∧ E.lipschitzNorm F' ≤ (2 * Q) ^ C ∧
        (∀ x, ‖F' x‖ ≤ 1) ∧
        (∀ x : N.G, F' (QuotientGroup.mk x) = F (QuotientGroup.mk x)) ∧
        ∀ c : Fin (r * filtrationStretch D k r + 1) → N.Algebra,
          let g : ℝ → N.G := fun t => N.exp (∑ i : Fin (r * filtrationStretch D k r + 1),
            t ^ (i : ℕ) • c i)
          M.IsAdapted g ∧
          IsTerminalNilsequence.{a,b} D k r' ((2 * Q) ^ C)
            (fun n => F (QuotientGroup.mk (g (n : ℝ))))

def zeroDimensionStatement.{a,b} : Prop :=
  ∀ (N : NilpotentLieGroup.{a,b}) (l : ℕ) (M : FilteredNilmanifold N l),
    Nonempty (AdaptedIntegralBasis M 0) →
    ∀ (g : ℤ → N.G) (F : M.Quotient → ℂ),
      ∀ n, F (QuotientGroup.mk (g n)) = F (QuotientGroup.mk (1 : N.G))

/-- The dimension-zero model has a single point and requires no nilmanifold data. -/
inductive TestModel (D k : ℕ) : Type (max (u+1) (v+1))
  | point
  | positive (r : ℕ) (A : Model.{u,v} (r * filtrationStretch D k r) r)

def Realizes {D k : ℕ} (Q : ℝ) (T : TestModel.{u,v} D k)
    (f : IntegerSequence) : Prop :=
  match T with
  | .point => ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ‖c‖ ≤ Q ∧ ∀ n, f n = c
  | .positive r A =>
    0 < r ∧ r ≤ D ∧
    (∀ i, A.space.layer i = characteristicLayer A.group D k r i) ∧
    A.basis.structureConstantsHeightAtMost Q ∧
    ∃ (p : A.space.AdaptedPolynomial) (F : A.space.Quotient → ℂ),
      Observable A Q F ∧ f = AtomSpec.nilsequence F p

/-- Polynomially many model and period pairs cover the enlarged test class in
fixed dimension and degree. The smooth mask, periodic mask values, trajectory
and Lipschitz observable are chosen independently for each test. -/
def commonChoicesStatement.{a,b} : Prop :=
  ∀ D k : ℕ, ∃ C : ℕ, ∀ Q : ℝ, 2 ≤ Q →
    ∃ (s : ℕ) (choices : Fin s → TestModel.{a,b} D k × ℕ),
      (s : ℝ) ≤ (2 * Q) ^ C ∧
      ∀ (I : ShortInterval) (A : IntegerSequence) (r : ℕ),
        IsTerminalAtom.{a,b} D k r Q I A →
        ∃ j : Fin s, ∃ (b : ℝ → ℂ) (v f : IntegerSequence),
          IsSmoothMask Q b ∧ OneBoundedOnIntegers v ∧
          0 < (choices j).2 ∧ ((choices j).2 : ℝ) ≤ Q ∧
          Function.Periodic v ((choices j).2 : ℤ) ∧
          Realizes Q (choices j).1 f ∧
          ∀ n ∈ I.integers, A n = terminalAtomValue I b v f n

/-- Pass to a sublist with a common model and period. The original intervals and
test values are retained, so their bias bounds are inherited at the original Q. -/
def commonBiasedSublistStatement.{a,b} : Prop :=
  ∀ D k : ℕ, ∃ C : ℕ,
    ∀ (Y h Q lo hi lengthLo lengthHi h' : ℝ) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
      (m : ℕ) (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence),
      2 ≤ Q → IsBiasedList.{a,b} D k Y h Q lo hi lengthLo lengthHi h' W ρ I A →
      ∃ (J : Finset (Fin m)) (T : TestModel.{a,b} D k) (q : ℕ),
        (Y / h) / (Q * (2 * Q) ^ C) ≤ (J.card : ℝ) ∧ 0 < q ∧ (q : ℝ) ≤ Q ∧
        ∀ i ∈ J, HasTerminalBias Q (I i) W ρ (A i) ∧
          ∃ (b : ℝ → ℂ) (v f : IntegerSequence),
            IsSmoothMask Q b ∧ OneBoundedOnIntegers v ∧ Function.Periodic v (q : ℤ) ∧
            Realizes Q T f ∧ ∀ n ∈ (I i).integers, A i n = terminalAtomValue (I i) b v f n

/-- A fixed power loss, including the original bias or list-size allowance,
is covered by increasing the fixed spectral exponent. -/
def spectralLossStatement : Prop :=
  ∀ (C : ℕ) (c : ℝ), 0 < c →
    ∀ᶠ X : ℝ in Filter.atTop,
      let Q := SpScaleSpec.spectralEnvelope c X
      2 ≤ Q ∧ Q * (2 * Q) ^ C ≤ SpScaleSpec.spectralEnvelope (c + 1) X

end

end LocalUniformity.SpTestsSpec
