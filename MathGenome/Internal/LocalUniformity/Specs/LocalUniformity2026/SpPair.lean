import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpTests
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD

namespace LocalUniformity.SpPairSpec

open SpecdefSpec GridDSpec
open scoped ComplexConjugate

universe u v

noncomputable section

/-- The automorphism is measured in the logarithmic coordinates of the common model.
It need not preserve the lattice. -/
def RationalAutomorphismAtMost {N : NilpotentLieGroup.{u,v}} {j r : ℕ}
    {M : FilteredNilmanifold N j} (B : AdaptedIntegralBasis M r)
    (φ : N.G ≃* N.G) (Q : ℝ) : Prop :=
  ∃ L : N.Algebra ≃ₗ⁅ℝ⁆ N.Algebra,
    (∀ z, φ (N.exp z) = N.exp (L z)) ∧
    (∀ i l, RationalEntryHeightAtMost (B.basis.repr (L (B.basis i)) l) Q)

/-- The data of a test on the undivided window, using the common positive-dimensional
model. Its smooth and periodic masks are evaluated in the undivided variable. -/
structure WindowTest {N : NilpotentLieGroup.{u,v}} {j : ℕ}
    (M : FilteredNilmanifold N j) where
  trajectory : M.AdaptedPolynomial
  observable : M.Quotient → ℂ
  smoothMask : ℝ → ℂ
  periodicMask : IntegerSequence

def WindowTest.value {N : NilpotentLieGroup.{u,v}} {j : ℕ}
    {M : FilteredNilmanifold N j} (A : WindowTest M) (I : ShortInterval) (n : ℤ) : ℂ :=
  terminalAtomValue I A.smoothMask A.periodicMask
    (fun m => A.observable (QuotientGroup.mk (FilteredNilmanifold.AdaptedPolynomial.eval M A.trajectory (m : ℝ)))) n

def WindowTest.bounds {N : NilpotentLieGroup.{u,v}} {j r : ℕ}
    {M : FilteredNilmanifold N j} (A : WindowTest M) (B : AdaptedIntegralBasis M r)
    (Q : ℝ) : Prop :=
  IsSmoothMask Q A.smoothMask ∧ IsPeriodicMask Q A.periodicMask ∧
    B.LipschitzObservable A.observable ∧ B.lipschitzNorm A.observable ≤ Q ∧
    (∀ x, ‖A.observable x‖ ≤ 1)

/-- A bias on the overlap of two divided tests forces a comparison on the double
cell. The obstruction threshold and output bound depend only on the fixed earlier
data, uniformly in the windows, trajectories, and primes. The selected common
length can have a fixed positive multiplier in its lower bound. -/
def comparisonStatement.{a,b} : Prop :=
  ∀ (D k : ℕ) (c bStar bMax hMax : ℝ),
    0 < k → 0 < c → 1 < bStar → bStar < bMax →
    ∃ C : ℝ, 0 < C ∧
    ∀ cₕ : ℝ, 0 < cₕ → ∀ᶠ X : ℝ in Filter.atTop,
      ∀ (h T : ℝ) (p q : ℕ),
        cₕ * (SpScaleSpec.L X) ^ (10 * bMax + 2) ≤ h →
        h ≤ (SpScaleSpec.L X) ^ hMax →
        (SpScaleSpec.L X) ^ bStar / 2 ≤ T →
        T ≤ (SpScaleSpec.L X) ^ bMax →
        PrimeInBand T p → PrimeInBand T q → p ≠ q →
      ∀ (r : ℕ), 0 < r → r ≤ D →
      ∀ (N : NilpotentLieGroup.{a,b})
        (M : FilteredNilmanifold N (r * filtrationStretch D k r))
        (B : AdaptedIntegralBasis M r) (Z : N.Algebra)
        (A₁ A₂ : WindowTest M) (m : ℤ) (x₁ x₂ z : ℝ),
        let Q := SpScaleSpec.spectralEnvelope c X
        let R := SpScaleSpec.spectralEnvelope C X
        let ell := h / T
        let I₁ : ShortInterval := ⟨x₁, h⟩
        let I₂ : ShortInterval := ⟨x₂, h⟩
        let J₁ := I₁.divide (p : ℝ)
        let J₂ := I₂.divide (q : ℝ)
        let J : ShortInterval := ⟨z, 2 * ell⟩
        let g₁ := FilteredNilmanifold.dilate (p : ℝ) (FilteredNilmanifold.AdaptedPolynomial.eval M A₁.trajectory)
        let g₂ := FilteredNilmanifold.dilate (q : ℝ) (FilteredNilmanifold.AdaptedPolynomial.eval M A₂.trajectory)
        (∀ i, M.layer i = characteristicLayer N D k r i) →
        B.structureConstantsHeightAtMost Q →
        (∀ Y : N.Algebra, (∀ W : N.Algebra, ⁅Y, W⁆ = 0) → ∃ t : ℝ, Y = t • Z) →
        HasCentralFrequency M Z m A₁.observable → m ≠ 0 → |(m : ℝ)| ≤ Q →
        A₁.bounds B Q → A₂.bounds B Q →
        J₁.v ∈ Set.Ico z (z + ell) → J₂.v ∈ Set.Ico z (z + ell) →
        (¬ UnitGridObstruction M B.basis g₁ J₁ R) →
        (¬ UnitGridObstruction M B.basis g₂ J₂ R) →
        ell / Q ≤ ‖∑ n ∈ J.integers ∩ J₁.integers ∩ J₂.integers,
          A₁.value I₁ ((p : ℤ) * n) * conj (A₂.value I₂ ((q : ℤ) * n))‖ →
        ∃ (φ : N.G ≃* N.G) (E γ : ℝ → N.G),
          RationalAutomorphismAtMost B φ R ∧
          (∀ i x, φ x ∈ M.layer i ↔ x ∈ M.layer i) ∧
          B.smoothOn E J R ∧ B.denominatorAtMost γ R ∧
          ∀ t, g₁ t = E t * φ (g₂ t) * γ t

end

end LocalUniformity.SpPairSpec
