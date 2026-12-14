import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpTests
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvVertical
import Mathlib.Algebra.Lie.Abelian

namespace LocalUniformity.SpCentralSpec

open SpecdefSpec SpTestsSpec FiniteModelsSpec InvPolySpec InvVerticalSpec

universe u v

noncomputable section

abbrev Center (N : NilpotentLieGroup.{u,v}) :=
  (LieAlgebra.center ℝ N.Algebra).toSubmodule

/-- One choice of central lattice coordinates works for every vertex in the model. -/
def centerCoordinatesStatement.{a,b} : Prop :=
  ∀ r l : ℕ, ∃ C : ℕ, ∀ (Q : ℝ) (N : NilpotentLieGroup.{a,b})
    (M : FilteredNilmanifold N l) (B : AdaptedIntegralBasis M r),
    0 < r → 2 ≤ Q → B.structureConstantsHeightAtMost Q →
    ∃ e : ℕ, ∃ a : Module.Basis (Fin e) ℝ (Center N),
      0 < e ∧ e ≤ r ∧ IsRationalCentralSpace M (Center N) ∧ IsPeriodBasis (X := M) a ∧
      ∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) ((2 * Q) ^ C)

/-- The retained components of the positive Fourier approximation are separately
one-bounded. The precision here leaves a margin against mass at most two. -/
def centralApproximationStatement.{a,b} : Prop :=
  ∀ r l C₀ : ℕ, ∃ C : ℕ, ∀ (Q : ℝ) (N : NilpotentLieGroup.{a,b})
    (M : FilteredNilmanifold N l) (B : AdaptedIntegralBasis M r)
    (e : ℕ) (a : Module.Basis (Fin e) ℝ (Center N)) (F : M.Quotient → ℂ),
    0 < r → 2 ≤ Q → B.structureConstantsHeightAtMost Q →
    IsRationalCentralSpace M (Center N) → IsPeriodBasis (X := M) a →
    (∀ i j, RationalEntryHeightAtMost
       (B.basis.repr (a i : N.Algebra) j) ((2 * Q) ^ C₀)) →
    Observable ⟨N, M, B⟩ Q F →
    ∃ m : ℕ, ∃ η : Fin m → Center N →ₗ[ℝ] ℝ, ∃ G : Fin m → M.Quotient → ℂ,
      (m : ℝ) ≤ (2 * Q) ^ C ∧
      (∀ x, ‖F x - ∑ j, G j x‖ ≤ (4 * Q)⁻¹) ∧
      ∀ j, HasVerticalFrequency M (η j) (G j) ∧
        FrequencyHeight a ((2 * Q) ^ C) (η j) ∧ Observable ⟨N, M, B⟩ ((2 * Q) ^ C) (G j)

def replaceObservable {N : NilpotentLieGroup.{u,v}} {l : ℕ}
    {M : FilteredNilmanifold N l} (I : ShortInterval) (b : ℝ → ℂ)
    (v : IntegerSequence) (p : M.AdaptedPolynomial) (G : M.Quotient → ℂ) :
    IntegerSequence :=
  terminalAtomValue I b v (AtomSpec.nilsequence G p)

/-- Selection only uses the weighted mass, the uniform error and the mode count. -/
def retainModeStatement.{a,b} : Prop :=
  ∀ (Q : ℝ) (N : NilpotentLieGroup.{a,b}) (l : ℕ) (M : FilteredNilmanifold N l)
    (I : ShortInterval) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
    (b : ℝ → ℂ) (v : IntegerSequence) (p : M.AdaptedPolynomial)
    (F : M.Quotient → ℂ) (m : ℕ) (G : Fin m → M.Quotient → ℂ),
    0 < I.length → 2 ≤ Q → (∀ n, 0 ≤ W n) → OneBounded ρ →
    IsSmoothMask Q b → OneBoundedOnIntegers v →
    HasTerminalBias Q I W ρ (replaceObservable I b v p F) →
    (∀ x, ‖F x - ∑ j, G j x‖ ≤ (4 * Q)⁻¹) →
    ∃ j, HasTerminalBias (2 * Q * m) I W ρ (replaceObservable I b v p (G j))

/-- Exact descent onto the image lattice. The kernel is the connected kernel
of the real functional on the centre, including the whole centre at frequency zero. -/
def descentStatement.{a,b} : Prop :=
  ∀ D k r C₀ : ℕ, ∃ C : ℕ,
    ∀ (Q : ℝ) (N : NilpotentLieGroup.{a,b})
      (M : FilteredNilmanifold N (r * filtrationStretch D k r))
      (B : AdaptedIntegralBasis M r) (p : M.AdaptedPolynomial)
      (e : ℕ) (a : Module.Basis (Fin e) ℝ (Center N))
      (η : Center N →ₗ[ℝ] ℝ) (F : M.Quotient → ℂ),
      0 < k → 0 < r → r ≤ D → 2 ≤ Q → 0 < e →
      (∀ i, M.layer i = characteristicLayer N D k r i) →
      B.structureConstantsHeightAtMost Q →
      (∀ i j, RationalEntryHeightAtMost (B.basis.repr (a i : N.Algebra) j) ((2 * Q) ^ C₀)) →
      FrequencyHeight a ((2 * Q) ^ C₀) η →
      HasVerticalFrequency M η F → Observable ⟨N, M, B⟩ Q F →
      (η = 0 ∨ 2 ≤ e) →
      ∃ (r' : ℕ) (_ : r' < r)
        (P : NilpotentLieGroup.{a,b})
        (Y : FilteredNilmanifold P (r' * filtrationStretch D k r'))
        (E : AdaptedIntegralBasis Y r') (π : N.G →* P.G)
        (L : N.Algebra →ₗ⁅ℝ⁆ P.Algebra)
        (p' : Y.AdaptedPolynomial) (F' : Y.Quotient → ℂ),
        Function.Surjective π ∧
        (∀ z, π (N.exp z) = P.exp (L z)) ∧
        L.toLinearMap.ker = η.ker.map (Center N).subtype ∧
        Y.lattice = M.lattice.map π ∧
        (∀ i, Y.layer i = characteristicLayer P D k r' i) ∧
        E.structureConstantsHeightAtMost ((2 * Q) ^ C) ∧
        Observable ⟨P, Y, E⟩ ((2 * Q) ^ C) F' ∧
        (∀ x, F' (QuotientGroup.mk (π x)) = F (QuotientGroup.mk x)) ∧
        ∀ t : ℝ, FilteredNilmanifold.AdaptedPolynomial.eval Y p' t =
          π (FilteredNilmanifold.AdaptedPolynomial.eval M p t)

/-- A common-model biased list retains its windows, mass bounds, smooth masks
and periodic masks on a large sublist. In the positive-frequency alternative
the model and trajectories are the original ones. -/
def centralReductionStatement.{a,b} : Prop :=
  ∀ D k r : ℕ, ∃ C : ℕ,
    ∀ (Q : ℝ) (m q : ℕ) (A : Model.{a,b} (r * filtrationStretch D k r) r)
      (I : Fin m → ShortInterval) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
      (b : Fin m → ℝ → ℂ) (v : Fin m → IntegerSequence)
      (p : Fin m → A.space.AdaptedPolynomial) (F : Fin m → A.space.Quotient → ℂ),
      0 < k → 0 < r → r ≤ D → 2 ≤ Q → 0 < m → 0 < q → (q : ℝ) ≤ Q →
      (∀ n, 0 ≤ W n) → OneBounded ρ →
      (∀ i, A.space.layer i = characteristicLayer A.group D k r i) →
      A.basis.structureConstantsHeightAtMost Q →
      (∀ i, 0 < (I i).length ∧ IsSmoothMask Q (b i) ∧ OneBoundedOnIntegers (v i) ∧
        Function.Periodic (v i) (q : ℤ) ∧ Observable A Q (F i) ∧
        HasTerminalBias Q (I i) W ρ (replaceObservable (I i) (b i) (v i) (p i) (F i))) →
      let H := (2 * Q) ^ C
      ∃ J : Finset (Fin m), (m : ℝ) / H ≤ (J.card : ℝ) ∧
        ((∃ T : TestModel.{a,b} D k,
            (match T with | .point => True | .positive r' _ => r' < r) ∧
            ∃ e : ℕ, ∃ a : Module.Basis (Fin e) ℝ (Center A.group),
            0 < e ∧ IsPeriodBasis (X := A.space) a ∧
            ∀ i ∈ J, ∃ (f : IntegerSequence)
              (η : Center A.group →ₗ[ℝ] ℝ) (G : A.space.Quotient → ℂ),
              (η = 0 ∨ 2 ≤ e) ∧ HasVerticalFrequency A.space η G ∧
              FrequencyHeight a H η ∧ Observable A H G ∧
              f = AtomSpec.nilsequence G (p i) ∧ Realizes H T f ∧
              HasTerminalBias H (I i) W ρ (terminalAtomValue (I i) (b i) (v i) f)) ∨
         (∃ a : Module.Basis (Fin 1) ℝ (Center A.group), IsPeriodBasis (X := A.space) a ∧
            ∀ i ∈ J, ∃ (η : Center A.group →ₗ[ℝ] ℝ) (G : A.space.Quotient → ℂ),
              η ≠ 0 ∧ HasVerticalFrequency A.space η G ∧ FrequencyHeight a H η ∧
              Observable A H G ∧
              HasTerminalBias H (I i) W ρ (replaceObservable (I i) (b i) (v i) (p i) G)))

end

end LocalUniformity.SpCentralSpec
