import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.PositivePowers

noncomputable section
open FourVolumeAnalysis.AN09
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.MeasurableSpectralCalculus
open IndexGeometry.AN10.PositivePowers

namespace IndexGeometry.AN10.FormEquation.Spec
universe u

def weightType := ℝ → ℝ → ℝ
def weight (θ t : ℝ) : ℝ := Real.exp (-θ * t) / (2 * Real.cosh (Real.pi * t))

def AdmissibleType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {E : ProjectionValuedMeasure ℝ H}, Operator ℂ H H →
  BoundedRealization E → ℝ → Prop

def domainType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {E : ProjectionValuedMeasure ℝ H}, BoundedRealization E → Submodule ℂ H

def HoldsType := ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {E : ProjectionValuedMeasure ℝ H}, BoundedRealization E →
  ℝ → (H →L[ℂ] H) → (H →L[ℂ] H) → Prop

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : ProjectionValuedMeasure ℝ H}

/-- The parameters of (9.1) with C realizing the spectral calculus of D. -/
def Admissible (D : Operator ℂ H H) (C : BoundedRealization E) (θ : ℝ) : Prop :=
  SymmetricSpec.selfAdjoint D ∧
  (∀ x : D.domain, 0 ≤ (inner ℂ (x : H) (D x)).re) ∧ Function.Injective D ∧
  measurableIntegral C Complex.ofReal = D ∧ |θ| < Real.pi

def domain (C : BoundedRealization E) : Submodule ℂ H :=
  (power C (1/2)).domain ⊓ (power C (-(1/2))).domain

/-- The form identity itself, separated from admissibility for reuse with fixed parameters. -/
def Holds (C : BoundedRealization E) (θ : ℝ) (X Y : H →L[ℂ] H) : Prop :=
  ∀ ξ η : domain C,
    inner ℂ (ξ : H) (X η) =
      inner ℂ (power C (1/2) ⟨ξ, ξ.property.1⟩)
        (Y (power C (-(1/2)) ⟨η, η.property.2⟩)) +
      Complex.exp (Complex.I * (θ : ℂ)) *
        inner ℂ (power C (-(1/2)) ⟨ξ, ξ.property.2⟩)
          (Y (power C (1/2) ⟨η, η.property.1⟩))

end IndexGeometry.AN10.FormEquation.Spec
