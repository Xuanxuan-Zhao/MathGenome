import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpTests
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD

namespace LocalUniformity.ObstrSpec

open GridDSpec NewtonGridSpec SpecdefSpec
open scoped BigOperators

universe u v

noncomputable section

/-- In a sufficiently long window the two scalar parts cannot cancel in any
degree above the last filtration layer seen by the character. -/
def scalarDegreesStatement : Prop :=
  ∀ (k j : ℕ) (x h R : ℝ) (S E P : ℝ → ℝ),
    j ≤ k → 1 ≤ R → gridConstant k * R ≤ h →
    HasDegreeAtMost j S → HasDegreeAtMost k E → HasDegreeAtMost k P →
    NormalizedCoefficientBound k x h R E →
    GridValued integerLattice 1 P → (∀ t, S t = E t + P t) →
    HasDegreeAtMost j E ∧ HasDegreeAtMost j P

/-- Factoring off the smooth and integral scalar parts inside the adapted
polynomial group. The middle trajectory takes values in the actual kernel. -/
def factorStatement.{a,b} : Prop :=
  ∀ {N : NilpotentLieGroup.{a,b}} {k j : ℕ} (M : FilteredNilmanifold N k)
    (χ : N.Algebra →ₗ[ℝ] ℝ) (g : ℝ → N.G) (Z : N.Algebra) (E P : ℝ → ℝ),
    IsHorizontal χ → M.IsAdapted g → Z ∈ M.lieLayer j → χ Z = 1 →
    HasDegreeAtMost j E → HasDegreeAtMost j P →
    (∀ t, characterValue χ (g t) = E t + P t) →
    ∃ g₀ : ℝ → N.G,
      M.IsAdapted (fun t => N.exp (E t • Z)) ∧
      M.IsAdapted (fun t => N.exp (P t • Z)) ∧
      M.IsAdapted g₀ ∧ (∀ t, characterValue χ (g₀ t) = 0) ∧
      (∀ t, g t = N.exp (E t • Z) * g₀ t * N.exp (P t • Z))

/-- The modified test on an obstructed window has dimension one less.
The bounds are fixed powers of an allowance encompassing both the original
data and the preassigned obstruction threshold. -/
def windowReductionStatement.{a,b} : Prop :=
  ∀ (D k r : ℕ), 0 < k → 0 < r → r ≤ D →
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ (Q R U : ℝ), 2 ≤ Q → Q ≤ U → 1 ≤ R → R ≤ U →
    ∀ (N : NilpotentLieGroup.{a,b})
      (M : FilteredNilmanifold N (r * filtrationStretch D k r))
      (B : AdaptedIntegralBasis M r) (I : ShortInterval)
      (W : ℕ → ℝ) (ρ : ArithmeticSequence) (A : IntegerSequence)
      (b : ℝ → ℂ) (v : IntegerSequence) (g : ℝ → N.G) (F : M.Quotient → ℂ),
      OneBounded ρ → (∀ n, 0 ≤ W n) →
      (∀ i, M.layer i = characteristicLayer N D k r i) →
      gridConstant (r * filtrationStretch D k r) * R ≤ I.length →
      B.structureConstantsHeightAtMost Q → B.LipschitzObservable F →
      B.lipschitzNorm F ≤ Q → (∀ x, ‖F x‖ ≤ 1) →
      IsSmoothMask Q b → IsPeriodicMask Q v →
      (∀ n ∈ I.integers, A n = terminalAtomValue I b v
        (fun n => F (QuotientGroup.mk (g (n : ℝ)) : M.Quotient)) n) →
      HasTerminalBias Q I W ρ A → UnitGridObstruction M B.basis g I R →
      ∃ A' : IntegerSequence,
        IsTerminalAtom.{a,b} D k (r - 1) ((2 * U) ^ C) I A' ∧
        HasTerminalBias ((2 * U) ^ C) I W ρ A'

/-- The input realizations are part of the list before the threshold is applied.
The first branch retains their windows, tests, and original bounds on at least
half the index set. The second branch uses only obstructed windows and has a
single smaller dimension throughout. -/
def listReductionStatement.{a,b} : Prop :=
  ∀ (D k r : ℕ), 0 < k → 0 < r → r ≤ D →
    ∃ C : ℕ, 1 ≤ C ∧
    ∀ (Y h Q R U lo hi lengthLo lengthHi h' : ℝ)
      (W : ℕ → ℝ) (ρ : ArithmeticSequence) (m : ℕ)
      (I : Fin m → ShortInterval) (A : Fin m → IntegerSequence),
      2 ≤ Q → Q ≤ U → 1 ≤ R → R ≤ U →
      OneBounded ρ → (∀ n, 0 ≤ W n) →
      IsBiasedList.{a,b} D k Y h Q lo hi lengthLo lengthHi h' W ρ I A →
      gridConstant (r * filtrationStretch D k r) * R ≤ h' →
    ∀ (N : NilpotentLieGroup.{a,b})
      (M : FilteredNilmanifold N (r * filtrationStretch D k r))
      (B : AdaptedIntegralBasis M r)
      (g : Fin m → ℝ → N.G) (F : Fin m → M.Quotient → ℂ)
      (b : Fin m → ℝ → ℂ) (v : Fin m → IntegerSequence),
      (∀ i, M.layer i = characteristicLayer N D k r i) →
      B.structureConstantsHeightAtMost Q →
      (∀ i, M.IsAdapted (g i) ∧ B.LipschitzObservable (F i) ∧
        B.lipschitzNorm (F i) ≤ Q ∧ (∀ x, ‖F i x‖ ≤ 1) ∧
        IsSmoothMask Q (b i) ∧ IsPeriodicMask Q (v i) ∧
        ∀ n ∈ (I i).integers, A i n = terminalAtomValue (I i) (b i) (v i)
          (fun n => F i (QuotientGroup.mk (g i (n : ℝ)) : M.Quotient)) n) →
      (∃ J : Finset (Fin m), m ≤ 2 * J.card ∧
        ∀ i ∈ J, ¬ UnitGridObstruction M B.basis (g i) (I i) R) ∨
      ∃ (m' : ℕ) (e : Fin m' ↪ Fin m) (A' : Fin m' → IntegerSequence),
        m ≤ 2 * m' ∧
        (∀ i, UnitGridObstruction M B.basis (g (e i)) (I (e i)) R) ∧
        IsBiasedList.{a,b} D k Y h ((2 * U) ^ C) lo hi lengthLo lengthHi h'
          W ρ (I ∘ e) A' ∧
        ∀ i, IsTerminalAtom.{a,b} D k (r - 1) ((2 * U) ^ C) (I (e i)) (A' i)

end
end LocalUniformity.ObstrSpec
