import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UnitaryRepresentationData
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Defs

/-! Schur orthogonality uses the probability and left invariance of compact Haar measure. -/

namespace AN06.Groups.SchurOrthogonalitySpecs

open MeasureTheory
open scoped ComplexConjugate

universe u v

section Coefficients

variable {G : Type u} [Monoid G] [TopologicalSpace G]

/-- A coefficient of an irreducible unitary model in its Euclidean basis. -/
noncomputable def modelCoefficient (π : IrreducibleMatrixModel G)
    (i j : Fin π.dim) : C(G, ℂ) :=
  ⟨fun x => (π.representation x).val i j,
    by
      have h : Continuous fun x => (π.representation x).val :=
        π.representation.continuous.subtype_val
      exact (continuous_apply j).comp ((continuous_apply i).comp h)⟩

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The coefficient multiplied by the square root of the dimension, as an L² class. -/
noncomputable def normalizedModelCoefficientLp (μ : Measure G) [IsFiniteMeasure μ]
    (π : IrreducibleMatrixModel G) (i j : Fin π.dim) : G →₂[μ] ℂ :=
  ContinuousMap.toLp 2 μ ℂ ((Real.sqrt (π.dim : ℝ) : ℂ) • modelCoefficient π i j)

end Coefficients

section Statements

/-- The identity for two entries in the same irreducible unitary representation. -/
def selfOrthogonality : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (π : IrreducibleMatrixModel G) (i j k l : Fin π.dim),
    (∫ x, modelCoefficient π i j x * conj (modelCoefficient π k l x) ∂μ) =
      if i = k ∧ j = l then (π.dim : ℂ)⁻¹ else 0

/-- The identity for entries of inequivalent irreducible unitary representations. -/
def inequivalentOrthogonality : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (π σ : IrreducibleMatrixModel G),
    ¬ UnitarilyEquivalent π.representation.act σ.representation.act →
    ∀ (i j : Fin π.dim) (k l : Fin σ.dim),
    (∫ x, modelCoefficient π i j x * conj (modelCoefficient σ k l x) ∂μ) = 0

/-- The coefficient formula on the common unitary-dual index. -/
noncomputable def coefficientOrthogonality : Prop := by
  classical
  exact ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (a b : CoefficientIndex G),
    (∫ x, matrixCoefficient a x * conj (matrixCoefficient b x) ∂μ) =
      if a = b then (a.1.dim : ℂ)⁻¹ else 0

/-- Any pairwise inequivalent choice of irreducibles gives an orthonormal family.
In particular this applies to every choice of one representative per class. -/
def orthonormalRepresentatives : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (I : Type v) (rep : I → IrreducibleMatrixModel G),
    (∀ ⦃p q⦄, p ≠ q →
      ¬ UnitarilyEquivalent (rep p).representation.act (rep q).representation.act) →
    Orthonormal ℂ (fun a : Σ p : I, Fin (rep p).dim × Fin (rep p).dim =>
      normalizedModelCoefficientLp μ (rep a.1) a.2.1 a.2.2)

/-- The normalized coefficients of the common unitary dual are orthonormal in L². -/
def orthonormalCoefficients : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant],
    Orthonormal ℂ (fun a : CoefficientIndex G =>
      normalizedModelCoefficientLp μ a.1.representative a.2.1 a.2.2)

end Statements

end AN06.Groups.SchurOrthogonalitySpecs
