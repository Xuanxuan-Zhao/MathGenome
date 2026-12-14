import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZLocalReflection
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZMellin
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZGamma

open MeasureTheory
open scoped BigOperators ContDiff

namespace LocalUniformity.Eisenstein.ReflectSpec

open Hyperbolic CompletedSpec ZMaskSpec ZMellinSpec
open KubSpec (Group level reduce)
open ZTranslatesSpec (NonzeroIndex)
open ZLocalReflectionSpec (denominator activeProduct fixedModulus fixedAdditiveFactor localFactor)

noncomputable section

/-- The theta data used for the reflection of a row. -/
def ThetaData (h₀ : Integer) (θ : Coordinates → ℂ) : Prop :=
  admissibleBase h₀ ∧ ThetaSpec.signalAt h₀ ∧ ContDiffOn ℝ ∞ θ upper ∧
  InfinityExpansion h₀ θ ∧ ThetaSpec.translatedExpansion θ ∧ ThetaSpec.congruenceLaw θ

/-- The fixed period, and factorization and mask data for an individual row. -/
structure Row {moduli S} (D : ResidueData moduli S) (h₀ L : Integer) where
  ξ : ResidueCharacter D
  ξ₀ : ResidueCharacter D
  k : NonzeroElement
  f : GoodIdeal S
  hw : rowElement k f ≠ 0
  φ : Integer ⧸ principal L → ℂ
  factorizes : Factorizes D ξ ξ₀ k f (elementIdeal _ hw)
  mask : IsMask D ξ₀ k f (elementIdeal _ hw) h₀ L φ

def rowJ {moduli S} {D : ResidueData moduli S} {h₀ L : Integer}
    (A : Row D h₀ L) (hL : L ≠ 0) (θ : Coordinates → ℂ) : ℂ → ℂ :=
  rowIntegral (F := elementIdeal L hL) (S := S) (w := rowElement A.k A.f)
    (elementIdeal _ A.hw) A.φ θ

/-- The continuation obtained by dividing the Mellin integral by its
right-hand gamma factor, using the two entire reciprocal gamma factors. -/
def continuation (h₀ : Integer) (J : ℂ → ℂ) (s : ℂ) : ℂ :=
  J s * ((Complex.I / 4) * star (angular (infinityFrequency h₀)))⁻¹ *
    (2 * (Real.pi : ℂ)) ^ (2 * s) * (normSquared (infinityFrequency h₀) : ℂ) ^ s *
    (Complex.Gamma (s + 1 / 3))⁻¹ * (Complex.Gamma (s + 2 / 3))⁻¹

def PolynomialOnClosedStrips (F : ℂ → ℂ) : Prop :=
  ∀ a b : ℝ, a ≤ b → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖F s‖ ≤ C * (1 + |s.im|) ^ N

def integrand (F : ℂ → ℂ) (V : ℝ → ℂ) (X : ℝ) (s : ℂ) : ℂ :=
  F s * GinvSpec.mellinTransform V (s - 1 / 2) * (X : ℂ) ^ (s - 1 / 2)

def verticalIntegral (I : ℂ → ℂ) (σ : ℝ) : ℂ :=
  (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ, I ((σ : ℂ) + (t : ℂ) * Complex.I)

def continuationStatement : Prop :=
  ∀ (h₀ : Integer) (θ : Coordinates → ℂ), ThetaData h₀ θ →
    ∀ {moduli S} (D : ResidueData moduli S)
      (L : Integer) (hL : L ≠ 0), FixedSpec.Supported S L → level ∣ L →
      normalizedGenerator (elementIdeal L hL) = L →
      ∀ A : Row D h₀ L,
        let F := continuation h₀ (rowJ A hL θ)
        Differentiable ℂ F ∧ PolynomialOnClosedStrips F ∧
          ∀ s : DirichletHalfPlane, F s.val = t0Value D A.ξ A.k A.f s

def contourStatement : Prop :=
  ∀ (h₀ : Integer) (θ : Coordinates → ℂ), ThetaData h₀ θ →
    ∀ {moduli S} (D : ResidueData moduli S)
      (L : Integer) (hL : L ≠ 0), FixedSpec.Supported S L → level ∣ L →
      normalizedGenerator (elementIdeal L hL) = L →
      ∀ (A : Row D h₀ L) (R : CompactRatios) (V : Test R) (X : PositiveScale),
        let I := integrand (continuation h₀ (rowJ A hL θ)) V X
        ∀ σ : ℝ, 1 < σ →
          Complex.VerticalIntegrable I σ ∧ Complex.VerticalIntegrable I (-1 / 2) ∧
          tValue D A.ξ A.k A.f V X = verticalIntegral I σ ∧
          verticalIntegral I σ = verticalIntegral I (-1 / 2)

abbrev Moving {moduli S} {D : ResidueData moduli S} {h₀ L} (A : Row D h₀ L) :=
  movingPrimes S (rowElement A.k A.f)

abbrev AllowedSubset {moduli S} {D : ResidueData moduli S} {h₀ L} (A : Row D h₀ L) :=
  {s : Finset (Moving A) //
    ∀ P : Moving A, P ∉ s → exponent P.val (elementIdeal _ A.hw) = 0}

def activeIdeals {moduli S} {D : ResidueData moduli S} {h₀ L} {A : Row D h₀ L}
    (s : AllowedSubset A) : Finset NonzeroIdeal :=
  s.val.map ⟨Subtype.val, Subtype.val_injective⟩

def dualCoefficient {moduli S} {D : ResidueData moduli S} {h₀ L}
    {A : Row D h₀ L} (s : AllowedSubset A) (d β : Integer → ℂ) (h : Integer) : ℂ :=
  d h * angular (cuspFrequency h) * β h *
    ∏ P ∈ s.val, localFactor P.val (exponent P.val (elementIdeal _ A.hw))
      (Ideal.Quotient.mk P.val.val h)

def testArgument (h₀ c h : Integer) (X : ℝ) : ℝ :=
  (2 * Real.pi) ^ 4 * normSquared (infinityFrequency h₀) *
    normSquared (cuspFrequency h) * X / normSquared (embedding c) ^ 2

/-- Fixed reference expansions and phases, selected by the fixed frequency and
the residue of the product of the active primes. The scalar may depend on
the row and active subset, but is uniform in size and independent of the test. -/
def transformStatement : Prop :=
  ∀ (h₀ : Integer) (θ : Coordinates → ℂ), ThetaData h₀ θ →
    ∀ {moduli S} (D : ResidueData moduli S)
      (L : Integer) (hL : L ≠ 0), FixedSpec.Supported S L → level ∣ L →
      normalizedGenerator (elementIdeal L hL) = L →
      ∃ (C : ℝ) (G : Finset Group) (B : Finset (Integer → ℂ))
        (aF cF : (Integer ⧸ principal L) → Integer)
        (g₀ : (Integer ⧸ principal L) → (Integer ⧸ principal (fixedModulus L ^ 2)) → Group)
        (t : (Integer ⧸ principal L) → (Integer ⧸ principal (fixedModulus L ^ 2)) → Integer)
        (d : Group → Integer → ℂ),
        0 ≤ C ∧
        (∀ ℓ₀, cF ℓ₀ ≠ 0 ∧ IsCoprime (aF ℓ₀) (cF ℓ₀) ∧
          ∃ e : Integer, e ≠ 0 ∧ L = cF ℓ₀ * e ∧ Quotient.out ℓ₀ = aF ℓ₀ * e) ∧
        (∀ ℓ₀ ρ, g₀ ℓ₀ ρ ∈ G ∧ fixedAdditiveFactor (cF ℓ₀) (t ℓ₀ ρ) ∈ B ∧
          CuspExpansion θ (g₀ ℓ₀ ρ) (d (g₀ ℓ₀ ρ))) ∧
        ∀ A : Row D h₀ L,
          ∃ scalar : (Integer ⧸ principal L) → AllowedSubset A → ℂ,
            (∀ ℓ₀ s, ‖scalar ℓ₀ s‖ ≤ C) ∧
            let c := fun ℓ₀ (s : AllowedSubset A) => denominator (cF ℓ₀) (activeIdeals s)
            let ρ := fun s : AllowedSubset A =>
              Ideal.Quotient.mk (principal (fixedModulus L ^ 2)) (activeProduct (activeIdeals s))
            let coeff := fun ℓ₀ s => dualCoefficient s (d (g₀ ℓ₀ (ρ s)))
              (fixedAdditiveFactor (cF ℓ₀) (t ℓ₀ (ρ s)))
            (∀ ℓ₀ s, c ℓ₀ s ≠ 0 ∧
              Summable (fun h : NonzeroIndex =>
                ‖coeff ℓ₀ s h.val‖ / Real.sqrt (normSquared (cuspFrequency h.val)) ^ 3)) ∧
            ∀ (R : CompactRatios) (V : Test R) (X : PositiveScale),
              let term := fun ℓ₀ s (h : NonzeroIndex) =>
                coeff ℓ₀ s h.val *
                  ZGammaSpec.sharp V (testArgument h₀ (c ℓ₀ s) h.val X) /
                    (Real.sqrt (normSquared (cuspFrequency h.val)) : ℂ)
              (∀ ℓ₀ s, Summable (term ℓ₀ s)) ∧
              tValue D A.ξ A.k A.f V X =
                ∑ᶠ ℓ₀ : Integer ⧸ principal L,
                  ∑ᶠ s : AllowedSubset A, scalar ℓ₀ s * ∑' h : NonzeroIndex, term ℓ₀ s h

end
end LocalUniformity.Eisenstein.ReflectSpec
