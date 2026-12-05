import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.DyadicNorms
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Scales.PolynomialQuotient
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.FunctionSpaces.BesselData

/-! Lifting on the inhomogeneous and homogeneous scales of AN06-D04-08. -/

open scoped ENNReal NNReal

namespace Specs.FourierAN06.Scales.Lifting

open Specs.AN06.Fourier
open Specs.AN06.FunctionSpaces (besselPotential)

noncomputable section

variable {d : ℕ}

/-- The pointwise scalar symbol at nonzero frequency. Its value at zero has
no effect on flat tests. -/
def homogeneousSymbol (t : ℝ) (ξ : Euclidean d) : ℂ :=
  Complex.ofReal ((2 * Real.pi * ‖ξ‖) ^ t)

/-- The operator on moment tests, expressed on the frequency side using the
inverse Fourier transform associated to the bilinear distribution pairing. -/
def IsHomogeneousTestMultiplier (t : ℝ) (A : momentTests d →L[ℂ] momentTests d) : Prop :=
  ∀ (v : momentTests d) (ξ : Euclidean d), ξ ≠ 0 →
    (schwartzFourier d).symm (A v : Schwartz d) ξ =
      homogeneousSymbol t ξ * (schwartzFourier d).symm (v : Schwartz d) ξ

/-- The action on the quotient, characterized by transposition against
moment tests on any tempered representatives. -/
def IsHomogeneousLift (t : ℝ) (J : PolynomialQuotient d →L[ℂ] PolynomialQuotient d) : Prop :=
  ∃ A : momentTests d →L[ℂ] momentTests d, IsHomogeneousTestMultiplier t A ∧
    ∀ (T U : Tempered.Distribution d),
      (polynomials d).mkQ U = J ((polynomials d).mkQ T) →
      ∀ v : momentTests d, U (v : Schwartz d) = T (A v : Schwartz d)

/-- The forward and inverse bounds on the finite-norm domains. For linear
mutual inverses these give a linear isomorphism of those domains, continuous
in both dyadic norm topologies by application to differences. -/
def BoundedLifting {E : Type} (J K : E → E) (source target : E → ℝ≥0∞) : Prop :=
  (∃ C : ℝ≥0, 0 < C ∧ ∀ x, source x < ∞ → target (J x) ≤ (C : ℝ≥0∞) * source x) ∧
  (∃ C : ℝ≥0, 0 < C ∧ ∀ y, target y < ∞ → source (K y) ≤ (C : ℝ≥0∞) * target y)

def besselInversesType : Prop :=
  ∀ (d : ℕ) (t : ℝ),
    Function.LeftInverse (besselPotential (d := d) (-t)) (besselPotential t) ∧
    Function.RightInverse (besselPotential (d := d) (-t)) (besselPotential t)

def homogeneousLiftsType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ t : ℝ,
    ∃ J : PolynomialQuotient d ≃L[ℂ] PolynomialQuotient d,
      IsHomogeneousLift t J.toContinuousLinearMap ∧
      IsHomogeneousLift (-t) J.symm.toContinuousLinearMap

def inhomogeneousBesovLiftingType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (r : InhomogeneousResolution d) (s t : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → 1 ≤ q →
    BoundedLifting (besselPotential t) (besselPotential (-t))
      (inhomogeneousBesovNorm r s p q) (inhomogeneousBesovNorm r (s - t) p q)

def inhomogeneousTriebelLizorkinLiftingType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (r : InhomogeneousResolution d) (s t : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q →
    BoundedLifting (besselPotential t) (besselPotential (-t))
      (inhomogeneousTriebelLizorkinNorm r s p q) (inhomogeneousTriebelLizorkinNorm r (s - t) p q)

def homogeneousBesovLiftingType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (r : HomogeneousResolution d) (s t : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → 1 ≤ q → ∀ J : PolynomialQuotient d ≃L[ℂ] PolynomialQuotient d,
    IsHomogeneousLift t J.toContinuousLinearMap →
    IsHomogeneousLift (-t) J.symm.toContinuousLinearMap →
    BoundedLifting J J.symm (homogeneousBesovNorm r s p q) (homogeneousBesovNorm r (s - t) p q)

def homogeneousTriebelLizorkinLiftingType : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (r : HomogeneousResolution d) (s t : ℝ) (p q : ℝ≥0∞),
    1 ≤ p → p < ∞ → 1 ≤ q → ∀ J : PolynomialQuotient d ≃L[ℂ] PolynomialQuotient d,
    IsHomogeneousLift t J.toContinuousLinearMap →
    IsHomogeneousLift (-t) J.symm.toContinuousLinearMap →
    BoundedLifting J J.symm (homogeneousTriebelLizorkinNorm r s p q)
      (homogeneousTriebelLizorkinNorm r (s - t) p q)

end

end Specs.FourierAN06.Scales.Lifting
