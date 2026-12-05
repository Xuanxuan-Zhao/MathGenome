import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ConvolutionData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.MatrixFourierData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.PeterWeyl

/-! AN06-D02-03, with the common choice of irreducible matrix representatives. -/

namespace AN06.Groups.MatrixFourierInversionSpecs

open Filter MeasureTheory
open MatrixFourierSpecs
open scoped ENNReal Topology

universe u v

/-- Matrix Plancherel, inversion and the convolution and involution identities
for the entrywise integral against the adjoint of the chosen representation. -/
def matrixInversionAndPlancherelProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    (∀ (f : CompactL2 G) (π : UnitaryDual G) (i j : Fin π.dim),
      matrixFourierL2Value f π i j =
        ∫ x, f x * (Matrix.conjTranspose (π.representation x).val) i j ∂compactHaarMeasure G) ∧
    (∃ F : CompactL2 G ≃ₗᵢ[ℂ] MatrixHilbertSum G,
      (∀ f, (F f : CoefficientIndex G → ℂ) = scaledEntriesValue (matrixFourierL2Value f)) ∧
      (∀ f, toMatricesValue (F f) = matrixFourierL2Value f) ∧
      (∀ a : MatrixHilbertSum G,
        ‖a‖ ^ 2 = ∑' π, (π.dim : ℝ) * hilbertSchmidtSqValue (toMatricesValue a π)) ∧
      ∀ a : MatrixHilbertSum G,
        Tendsto (fun s : Finset (UnitaryDual G) =>
          compactContinuousToLp G 2 (finiteInverseValue (toMatricesValue a) s))
          atTop (𝓝 (F.symm a))) ∧
    (∀ A : MatrixFamily G,
      (∃ f : CompactL2 G, matrixFourierL2Value f = A) ↔
        Summable (fun π => (π.dim : ℝ) * hilbertSchmidtSqValue (A π))) ∧
    (∀ f : CompactL2 G,
      ‖f‖ ^ 2 = ∑' π, (π.dim : ℝ) * hilbertSchmidtSqValue (matrixFourierL2Value f π)) ∧
    (∀ f : CompactL2 G,
      Tendsto (fun s : Finset (UnitaryDual G) =>
        compactContinuousToLp G 2 (finiteInverseValue (matrixFourierL2Value f) s))
        atTop (𝓝 f)) ∧
    (∀ f : CompactL2 G,
      Summable (fun π : UnitaryDual G => (π.dim : ℝ) * traceNormValue (matrixFourierL2Value f π)) →
      ∃ g : C(G, ℂ),
        Tendsto (fun s : Finset (UnitaryDual G) => finiteInverseValue (matrixFourierL2Value f) s)
          atTop (𝓝 g) ∧
        ⇑g =ᵐ[compactHaarMeasure G] ⇑f ∧
        ∀ h : C(G, ℂ), ⇑h =ᵐ[compactHaarMeasure G] ⇑f → h = g) ∧
    (∀ f g : CompactL1 G, ∃! h : CompactL1 G,
      (⇑h =ᵐ[compactHaarMeasure G]
        Specs.AN06.Groups.ConvolutionData.convolutionValue (compactHaarMeasure G) ⇑f ⇑g) ∧
      ∀ π : UnitaryDual G,
        matrixFourierL1Value h π = matrixFourierL1Value g π * matrixFourierL1Value f π) ∧
    (∀ f : CompactL1 G, ∃! h : CompactL1 G,
      (⇑h =ᵐ[compactHaarMeasure G] Specs.AN06.Groups.ConvolutionData.involutionValue ⇑f) ∧
      ∀ π : UnitaryDual G,
        matrixFourierL1Value h π = Matrix.conjTranspose (matrixFourierL1Value f π))

section Representatives

open PeterWeylSpecs (Exhaustive RepresentativeCoefficientIndex)
open Specs.AN06.Groups.ConvolutionData (convolutionValue involutionValue)

variable {G : Type u} [TopologicalSpace G] [Group G] {I : Type v}

abbrev RepresentativeMatrices (rep : I → IrreducibleMatrixModel G) :=
  (p : I) → Matrix (Fin (rep p).dim) (Fin (rep p).dim) ℂ

noncomputable abbrev RepresentativeHilbertSum (rep : I → IrreducibleMatrixModel G) :=
  lp (fun _ : RepresentativeCoefficientIndex rep => ℂ) 2

/-- Recover the matrix array from its dimension-weighted, transposed entries. -/
noncomputable def representativeMatrices (rep : I → IrreducibleMatrixModel G)
    (a : RepresentativeHilbertSum rep) : RepresentativeMatrices rep :=
  fun p i j => a ⟨p, j, i⟩ / (Real.sqrt ((rep p).dim : ℝ) : ℂ)

/-- A single continuous trace summand in the matrix inverse transform. -/
noncomputable def representativeTrace (rep : I → IrreducibleMatrixModel G)
    (A : RepresentativeMatrices rep) (p : I) : C(G, ℂ) :=
  ⟨fun x => ((rep p).dim : ℂ) * (A p * ((rep p).representation x).val).trace,
    continuous_const.mul
      ((continuous_const.matrix_mul (rep p).representation.continuous.subtype_val).matrix_trace)⟩

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The matrix transform in the coordinates of a specified representative family. -/
noncomputable def representativeFourier (rep : I → IrreducibleMatrixModel G)
    (f : G → ℂ) : RepresentativeMatrices rep :=
  fun p i j => ∫ x, f x * (Matrix.conjTranspose ((rep p).representation x).val) i j
    ∂compactHaarMeasure G

/-- The same conclusions for any choice of one irreducible model per class. -/
def matrixInversionAndPlancherelRepresentativesProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (I : Type v) (rep : I → IrreducibleMatrixModel G), Exhaustive rep →
    (∀ ⦃p q⦄, p ≠ q →
      ¬ UnitarilyEquivalent (rep p).representation.act (rep q).representation.act) →
    (∃ F : CompactL2 G ≃ₗᵢ[ℂ] RepresentativeHilbertSum rep,
      (∀ f, representativeMatrices rep (F f) = representativeFourier rep ⇑f) ∧
      (∀ a : RepresentativeHilbertSum rep,
        ‖a‖ ^ 2 = ∑' p, ((rep p).dim : ℝ) * hilbertSchmidtSqValue (representativeMatrices rep a p)) ∧
      ∀ a : RepresentativeHilbertSum rep,
        Tendsto (fun s : Finset I => compactContinuousToLp G 2
          (∑ p ∈ s, representativeTrace rep (representativeMatrices rep a) p))
          atTop (𝓝 (F.symm a))) ∧
    (∀ A : RepresentativeMatrices rep,
      (∃ f : CompactL2 G, representativeFourier rep ⇑f = A) ↔
        Summable (fun p => ((rep p).dim : ℝ) * hilbertSchmidtSqValue (A p))) ∧
    (∀ f : CompactL2 G,
      ‖f‖ ^ 2 = ∑' p, ((rep p).dim : ℝ) * hilbertSchmidtSqValue (representativeFourier rep ⇑f p)) ∧
    (∀ f : CompactL2 G,
      Tendsto (fun s : Finset I => compactContinuousToLp G 2
        (∑ p ∈ s, representativeTrace rep (representativeFourier rep ⇑f) p)) atTop (𝓝 f)) ∧
    (∀ f : CompactL2 G,
      Summable (fun p => ((rep p).dim : ℝ) * traceNormValue (representativeFourier rep ⇑f p)) →
      ∃ g : C(G, ℂ),
        Tendsto (fun s : Finset I => ∑ p ∈ s, representativeTrace rep (representativeFourier rep ⇑f) p)
          atTop (𝓝 g) ∧
        ⇑g =ᵐ[compactHaarMeasure G] ⇑f ∧
        ∀ h : C(G, ℂ), ⇑h =ᵐ[compactHaarMeasure G] ⇑f → h = g) ∧
    (∀ f g : CompactL1 G, ∃! h : CompactL1 G,
      (⇑h =ᵐ[compactHaarMeasure G] convolutionValue (compactHaarMeasure G) ⇑f ⇑g) ∧
      ∀ p, representativeFourier rep ⇑h p =
        representativeFourier rep ⇑g p * representativeFourier rep ⇑f p) ∧
    (∀ f : CompactL1 G, ∃! h : CompactL1 G,
      (⇑h =ᵐ[compactHaarMeasure G] involutionValue ⇑f) ∧
      ∀ p, representativeFourier rep ⇑h p =
        Matrix.conjTranspose (representativeFourier rep ⇑f p))

end Representatives

end AN06.Groups.MatrixFourierInversionSpecs
