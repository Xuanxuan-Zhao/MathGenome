import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-! The density and power entropy in the finite-dimensional entropy condition. -/

open MeasureTheory

namespace Specs.Geo05

universe u

def EntropyDensityType : Type (u + 1) :=
  ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → X → ℝ

def EntropySingularPartType : Type (u + 1) :=
  ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Measure X

def PowerEntropyType : Type (u + 1) :=
  ∀ {X : Type u} [MeasurableSpace X], ℝ → Measure X → Measure X → ℝ

def PowerEntropyTestType : Type (u + 1) :=
  ∀ {X : Type u} [MeasurableSpace X], ℝ → (X → ℝ) → Measure X → Measure X → ℝ

def IsEntropyTestType : Type (u + 1) :=
  ∀ {X : Type u} [MeasurableSpace X], (X → ℝ) → Prop

variable {X : Type u} [MeasurableSpace X]

/-- The real density of the absolutely continuous part of `μ` with respect to `m`
for the Borel probabilities in the entropy condition. -/
noncomputable def entropyDensity (μ m : Measure X) (x : X) : ℝ :=
  (μ.rnDeriv m x).toReal

/-- The singular part of `μ` with respect to `m`. -/
noncomputable def entropySingularPart (μ m : Measure X) : Measure X :=
  μ.singularPart m

/-- The power entropy `E_p(μ | m)` for `0 < p < 1`, using only the density term. -/
noncomputable def powerEntropy (p : ℝ) (μ m : Measure X) : ℝ :=
  ∫ x, entropyDensity μ m x ^ p ∂m

/-- A Borel test function with a positive uniform lower bound and a finite uniform upper bound. -/
def IsEntropyTest (h : X → ℝ) : Prop :=
  Measurable h ∧ ∃ ε R : ℝ, 0 < ε ∧ ε ≤ R ∧ ∀ x, ε ≤ h x ∧ h x ≤ R

/-- The test expression `F_p(h; μ, m)` for `0 < p < 1` and an admissible test `h`. -/
noncomputable def powerEntropyTest (p : ℝ) (h : X → ℝ) (μ m : Measure X) : ℝ :=
  p * (∫ x, h x ^ (p - 1) ∂μ) + (1 - p) * (∫ x, h x ^ p ∂m)

def entropyDensity_measurable : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X), Measurable (entropyDensity μ m)

def entropyDensity_nonneg : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X) (x : X), 0 ≤ entropyDensity μ m x

end Specs.Geo05
