import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ConvolutionData

namespace AN06.Groups.ConvolutionData

open MeasureTheory

/-- Representative convolution with kernel `f y * g (y⁻¹ * x)`. -/
noncomputable def convolution {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) (f g : G → ℂ) (x : G) : ℂ :=
  Specs.AN06.Groups.ConvolutionData.convolutionValue μ f g x

/-- Representative involution by complex conjugation and group inversion. -/
def involution {G : Type*} [Group G] (f : G → ℂ) (x : G) : ℂ :=
  Specs.AN06.Groups.ConvolutionData.involutionValue f x

end AN06.Groups.ConvolutionData
