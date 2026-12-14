import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ResultV
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Specdef
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.GridD
import Mathlib.Algebra.Lie.Prod

namespace LocalUniformity.SpPairFactorSpec

open SpecdefSpec GridDSpec
open scoped ComplexConjugate

universe u v

noncomputable section

/-- Fields of a divided-window test before dilation. -/
structure WindowTest {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    (M : FilteredNilmanifold N k) where
  trajectory : M.AdaptedPolynomial
  observable : M.Quotient → ℂ
  smoothMask : ℝ → ℂ
  periodicMask : IntegerSequence

def WindowTest.value {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (A : WindowTest M) (I : ShortInterval) (n : ℤ) : ℂ :=
  terminalAtomValue I A.smoothMask A.periodicMask
    (fun m => A.observable (QuotientGroup.mk
      (FilteredNilmanifold.AdaptedPolynomial.eval M A.trajectory (m : ℝ)))) n

def WindowTest.bounds {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (A : WindowTest M) (B : AdaptedIntegralBasis M d)
    (Q : ℝ) : Prop :=
  IsSmoothMask Q A.smoothMask ∧ IsPeriodicMask Q A.periodicMask ∧
    B.LipschitzObservable A.observable ∧ B.lipschitzNorm A.observable ≤ Q ∧
    (∀ x, ‖A.observable x‖ ≤ 1)

def overlap (h T x₁ x₂ z : ℝ) (p q : ℕ) : Finset ℤ :=
  (ShortInterval.mk z (2 * (h / T))).integers ∩
    ((ShortInterval.mk x₁ h).divide (p : ℝ)).integers ∩
    ((ShortInterval.mk x₂ h).divide (q : ℝ)).integers

def overlapBias {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (A₁ A₂ : WindowTest M)
    (h T Q x₁ x₂ z : ℝ) (p q : ℕ) : Prop :=
  (h / T) / Q ≤ ‖∑ i ∈ overlap h T x₁ x₂ z p q,
    A₁.value ⟨x₁, h⟩ ((p : ℤ) * i) * conj (A₂.value ⟨x₂, h⟩ ((q : ℤ) * i))‖

def unmaskedProduct {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (A₁ A₂ : WindowTest M) (p q : ℕ) (t : ℝ) : ℂ :=
  A₁.observable (QuotientGroup.mk
      (FilteredNilmanifold.AdaptedPolynomial.eval M A₁.trajectory ((p : ℝ) * t))) *
    conj (A₂.observable (QuotientGroup.mk
      (FilteredNilmanifold.AdaptedPolynomial.eval M A₂.trajectory ((q : ℝ) * t))))

def unmaskedMean {N : NilpotentLieGroup.{u,v}} {k : ℕ}
    {M : FilteredNilmanifold N k} (A₁ A₂ : WindowTest M) (p q : ℕ)
    (r : ℤ) (s n : ℕ) : ℂ :=
  (∑ i ∈ Finset.range n, unmaskedProduct A₁ A₂ p q
    ((r : ℝ) + (s : ℝ) * ((i : ℝ) + 1))) / (n : ℂ)

def progressionStatement : Prop :=
  ∀ {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} (B : AdaptedIntegralBasis M d)
    (A₁ A₂ : WindowTest M) (h T Q x₁ x₂ z : ℝ) (p q : ℕ),
    0 < T → 1 ≤ h / T → 1 ≤ Q → PrimeInBand T p → PrimeInBand T q →
    A₁.bounds B Q → A₂.bounds B Q → overlapBias A₁ A₂ h T Q x₁ x₂ z p q →
    ∃ (r : ℤ) (s n : ℕ), 0 < s ∧ 0 < n ∧ (s : ℝ) ≤ Q ^ 2 ∧
      (∀ i : ℕ, i < n → r + (s : ℤ) * ((i : ℤ) + 1) ∈ overlap h T x₁ x₂ z p q) ∧
      (h / T) / (40 * Q ^ 4) ≤ (n : ℝ) ∧
      (40 * Q ^ 4)⁻¹ ≤ ‖unmaskedMean A₁ A₂ p q r s n‖

/-- The progression application of Result V on the selected common length.
Its eventual scale may depend on the fixed positive length multiplier.
Coordinates of each projection use the original integral basis. -/
def factorizationAt (k d : ℕ) (c B₀ : ℝ) (C : ℕ) : Prop :=
  ∀ cₕ : ℝ, 0 < cₕ → ∀ᶠ X : ℝ in Filter.atTop,
      ∀ (N : NilpotentLieGroup.{u,v}) (M : FilteredNilmanifold N k)
        (B : AdaptedIntegralBasis M d) (Z : N.Algebra) (m : ℤ)
        (A₁ A₂ : WindowTest M) (h T x₁ x₂ z : ℝ) (p q : ℕ),
      let Q := SpScaleSpec.spectralEnvelope c X
      let M₀ := 1 + 2 * Q
      let δ := (40 * Q ^ 4)⁻¹
      let A := 2 + (d * 2 : ℕ) + Real.log (M₀ / δ)
      let V₀ := InvSizeSpec.Q A C
      0 < T → T ≤ (SpScaleSpec.L X) ^ B₀ →
      cₕ * (SpScaleSpec.L X) ^ (10 * B₀ + 2) ≤ h →
      PrimeInBand T p → PrimeInBand T q →
      B.structureConstantsHeightAtMost Q →
      (∀ Y : N.Algebra, (∀ W : N.Algebra, ⁅Y, W⁆ = 0) → ∃ t : ℝ, Y = t • Z) →
      HasCentralFrequency M Z m A₁.observable → m ≠ 0 → |(m : ℝ)| ≤ Q →
      A₁.bounds B Q → A₂.bounds B Q → overlapBias A₁ A₂ h T Q x₁ x₂ z p q →
      ∃ (P : NilpotentLieGroup.{u,v}) (Y : FilteredNilmanifold P k)
        (f : P.G ≃* N.G × N.G) (L : P.Algebra ≃ₗ⁅ℝ⁆ N.Algebra × N.Algebra)
        (E : AdaptedIntegralBasis Y (d * 2)) (e : (Fin d ⊕ Fin d) ≃ Fin (d * 2))
        (w : Y.AdaptedPolynomial) (r : ℤ) (s n : ℕ),
        Continuous f ∧ Continuous f.symm ∧
        (∀ x, f (P.exp x) = (N.exp (L x).1, N.exp (L x).2)) ∧
        (∀ i x, x ∈ Y.layer i ↔ (f x).1 ∈ M.layer i ∧ (f x).2 ∈ M.layer i) ∧
        (∀ x, x ∈ Y.lattice ↔ (f x).1 ∈ M.lattice ∧ (f x).2 ∈ M.lattice) ∧
        (∀ i : Fin d, (e (.inl i) : ℕ) = 2 * i.val ∧
          (e (.inr i) : ℕ) = 2 * i.val + 1) ∧
        (∀ x i, E.basis.repr x (e (.inl i)) = B.basis.repr (L x).1 i ∧
          E.basis.repr x (e (.inr i)) = B.basis.repr (L x).2 i) ∧
        (∀ t : ℝ, f (FilteredNilmanifold.AdaptedPolynomial.eval Y w t) =
          (FilteredNilmanifold.AdaptedPolynomial.eval M A₁.trajectory ((p : ℝ) * t),
            FilteredNilmanifold.AdaptedPolynomial.eval M A₂.trajectory ((q : ℝ) * t))) ∧
        0 < s ∧ 0 < n ∧ (s : ℝ) ≤ Q ^ 2 ∧ (h / T) / (40 * Q ^ 4) ≤ (n : ℝ) ∧
        (∀ i : ℕ, i < n → r + (s : ℤ) * ((i : ℤ) + 1) ∈ overlap h T x₁ x₂ z p q) ∧
        δ ≤ ‖unmaskedMean A₁ A₂ p q r s n‖ ∧
        A ^ C ≤ Real.log (n : ℝ) ∧
        ResultVSpec.Factorization E (ℝ ∙ L.symm (Z, 0))
          (FilteredNilmanifold.AdaptedPolynomial.eval Y w) ⟨r, (s : ℝ) * n⟩
          V₀ (V₀ * (s : ℝ) ^ k)

/-- The length test and factor bounds use one exponent for each filtration degree. -/
def uniformFactorizationStatement : Prop :=
  ∀ k : ℕ, ∃ C : ℕ, ∀ (d : ℕ) (c B₀ : ℝ), 0 ≤ c → 1 ≤ B₀ → 0 < d →
    factorizationAt.{u,v} k d c B₀ C

/-- The specialization at fixed dimension and scale parameters used by the pair comparison. -/
def factorizationStatement : Prop :=
  ∀ (k d : ℕ) (c B₀ : ℝ), 0 ≤ c → 1 ≤ B₀ → 0 < d →
    ∃ C : ℕ, factorizationAt.{u,v} k d c B₀ C

end

end LocalUniformity.SpPairFactorSpec
