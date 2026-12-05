import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.Haar
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.UnitaryRepresentationData
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The matrix Fourier data in AN-06, Theorem 4.7. -/

namespace AN06.Groups.MatrixFourierSpecs

open MeasureTheory
open scoped BigOperators ENNReal

universe u

def MatrixFamilyType := (G : Type u) → [TopologicalSpace G] → [Monoid G] → Type u

abbrev MatrixFamily (G : Type u) [TopologicalSpace G] [Monoid G] :=
  (π : UnitaryDual G) → Matrix (Fin π.dim) (Fin π.dim) ℂ

def MatrixHilbertSumType := (G : Type u) → [TopologicalSpace G] → [Monoid G] → Type u

/-- Use the usual complete inner product space of square-summable scalar entries. -/
noncomputable abbrev MatrixHilbertSum (G : Type u) [TopologicalSpace G] [Monoid G] : Type u :=
  lp (fun _ : CoefficientIndex G => ℂ) 2

def hilbertSchmidtSqType := {d : ℕ} → Matrix (Fin d) (Fin d) ℂ → ℝ

noncomputable def hilbertSchmidtSqValue : hilbertSchmidtSqType :=
  fun {d} A => ∑ i : Fin d, ∑ j : Fin d, ‖A i j‖ ^ 2

def scaledEntriesType :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G], MatrixFamily G → CoefficientIndex G → ℂ

/-- The coordinate of (π,i,j) encodes the (j,i) entry, matching the basis coefficient. -/
noncomputable def scaledEntriesValue : scaledEntriesType.{u} := fun A k =>
  (Real.sqrt (k.1.dim : ℝ) : ℂ) * A k.1 k.2.2 k.2.1

def toMatricesType :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G], MatrixHilbertSum G → MatrixFamily G

noncomputable def toMatricesValue : toMatricesType.{u} := fun a π i j =>
  a ⟨π, j, i⟩ / (Real.sqrt (π.dim : ℝ) : ℂ)

def scaledEntries_memProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G] (A : MatrixFamily G),
    Memℓp (scaledEntriesValue A) 2 ↔
      Summable (fun π => (π.dim : ℝ) * hilbertSchmidtSqValue (A π))

def scaledEntries_toMatricesProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G] (a : MatrixHilbertSum G),
    scaledEntriesValue (toMatricesValue a) = (a : CoefficientIndex G → ℂ)

def toMatrices_scaledEntriesProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G] (A : MatrixFamily G)
    (hA : Memℓp (scaledEntriesValue A) 2), toMatricesValue ⟨scaledEntriesValue A, hA⟩ = A

def norm_sqProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G] (a : MatrixHilbertSum G),
    ‖a‖ ^ 2 = ∑' π, (π.dim : ℝ) * hilbertSchmidtSqValue (toMatricesValue a π)

section Transform

open Specs.AN06.Groups.Haar (compactHaar_expected)

def matrixFourierType :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    (G → ℂ) → MatrixFamily G

/-- Entrywise Bochner integration against the adjoint of the representative matrix. -/
noncomputable def matrixFourierValue : matrixFourierType.{u} := fun {G} _ _ _ _ _ _ _ f π i j =>
  ∫ x, f x * (Matrix.conjTranspose (π.representation x).val) i j ∂(compactHaar_expected G)

def matrixFourierL1Type :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    Lp ℂ 1 (compactHaar_expected G) → MatrixFamily G

noncomputable def matrixFourierL1Value : matrixFourierL1Type.{u} := fun f =>
  matrixFourierValue (f : _ → ℂ)

def matrixFourierL2Type :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    Lp ℂ 2 (compactHaar_expected G) → MatrixFamily G

noncomputable def matrixFourierL2Value : matrixFourierL2Type.{u} := fun f =>
  matrixFourierValue (f : _ → ℂ)

def integrable_fourierEntryProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {f : G → ℂ},
    Integrable f (compactHaar_expected G) → ∀ (π : UnitaryDual G) (i j : Fin π.dim),
      Integrable (fun x => f x * (Matrix.conjTranspose (π.representation x).val) i j) (compactHaar_expected G)

def matrixFourier_congr_aeProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] {f g : G → ℂ},
    f =ᵐ[compactHaar_expected G] g → matrixFourierValue f = matrixFourierValue g

def matrixFourierL2_agreesProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : Lp ℂ 2 (compactHaar_expected G)),
    ∃ g : Lp ℂ 1 (compactHaar_expected G),
      (g : G → ℂ) =ᵐ[compactHaar_expected G] (f : G → ℂ) ∧
        matrixFourierL2Value f = matrixFourierL1Value g

end Transform

def finiteInverseType :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G],
    MatrixFamily G → Finset (UnitaryDual G) → C(G, ℂ)

/-- Inversion partial sums over entire representation blocks. -/
noncomputable def finiteInverseValue : finiteInverseType.{u} :=
  fun A s =>
    ⟨fun x => ∑ π ∈ s, (π.dim : ℂ) * (A π * (π.representation x).val).trace,
      continuous_finsetSum _ fun π _ =>
        continuous_const.mul
          ((continuous_const.matrix_mul π.representation.continuous.subtype_val).matrix_trace)⟩

def traceNormType := {d : ℕ} → Matrix (Fin d) (Fin d) ℂ → ℝ

/-- The remaining singular values of a square matrix of size d are zero. -/
noncomputable def traceNormValue : traceNormType := fun {d} A =>
  ∑ k : Fin d, (Matrix.toEuclideanLin A).singularValues (k : ℕ)

def traceNorm_nonnegProp : Prop :=
  ∀ {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ), 0 ≤ traceNormValue A

def weightedTraceSumType :=
  ∀ {G : Type u} [TopologicalSpace G] [Monoid G], MatrixFamily G → ℝ≥0∞

/-- The extended nonnegative sum is finite exactly under the trace summability condition. -/
noncomputable def weightedTraceSumValue : weightedTraceSumType.{u} := fun A =>
  ∑' π, (π.dim : ℝ≥0∞) * ENNReal.ofReal (traceNormValue (A π))

end AN06.Groups.MatrixFourierSpecs
