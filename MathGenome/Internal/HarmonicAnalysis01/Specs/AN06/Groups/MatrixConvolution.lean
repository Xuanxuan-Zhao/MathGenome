import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactConvolution
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.MatrixFourierData

/-! The convolution and involution identities in AN06-D02-03. -/

namespace AN06.Groups.MatrixConvolutionSpecs

open MeasureTheory
open MatrixFourierSpecs (matrixFourierValue matrixFourierL1Value)
open Specs.AN06.Groups.ConvolutionData (convolutionValue involutionValue)

universe u

/-- With the adjoint in the transform, the convolution identity reverses the factors. -/
def matrixFourier_convolutionProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {f g : G → ℂ},
    Integrable f (compactHaarMeasure G) → Integrable g (compactHaarMeasure G) →
    ∀ π : UnitaryDual G,
      matrixFourierValue (convolutionValue (compactHaarMeasure G) f g) π =
        matrixFourierValue g π * matrixFourierValue f π

def matrixFourier_involutionProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    {f : G → ℂ},
    Integrable f (compactHaarMeasure G) →
    ∀ π : UnitaryDual G,
      matrixFourierValue (involutionValue f) π =
        Matrix.conjTranspose (matrixFourierValue f π)

/-- The convolution class has the stated transform at every representative. -/
def matrixFourierL1_convolutionProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f g : CompactL1 G),
    ∃! h : CompactL1 G,
      ((h : G → ℂ) =ᵐ[compactHaarMeasure G]
          convolutionValue (compactHaarMeasure G) (f : G → ℂ) (g : G → ℂ)) ∧
      ∀ π : UnitaryDual G,
        matrixFourierL1Value h π = matrixFourierL1Value g π * matrixFourierL1Value f π

/-- The involution class transforms to the adjoint matrix at every representative. -/
def matrixFourierL1_involutionProp : Prop :=
  ∀ {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : CompactL1 G),
    ∃! h : CompactL1 G,
      ((h : G → ℂ) =ᵐ[compactHaarMeasure G] involutionValue (f : G → ℂ)) ∧
      ∀ π : UnitaryDual G,
        matrixFourierL1Value h π = Matrix.conjTranspose (matrixFourierL1Value f π)

end AN06.Groups.MatrixConvolutionSpecs
