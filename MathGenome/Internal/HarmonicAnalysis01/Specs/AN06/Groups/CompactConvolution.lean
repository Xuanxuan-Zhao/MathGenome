import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactRightRegular
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ConvolutionData

open MeasureTheory
open scoped ENNReal

namespace AN06.Groups.CompactConvolutionSpecs

open Specs.AN06.Groups.ConvolutionData

universe u

section
local notation "haar(" G ")" => compactHaarMeasure G

/-- The sections defining convolution are absolutely integrable almost everywhere.
Their absolute integral has the exact iterated mass given by Haar invariance. -/
def convolutionSectionsProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  ∀ (f g : G → ℂ), Integrable f haar(G) → Integrable g haar(G) →
    (∀ᵐ x ∂haar(G), Integrable (fun y => f y * g (y⁻¹ * x)) haar(G)) ∧
    (∫⁻ x, ∫⁻ y, ‖f y * g (y⁻¹ * x)‖ₑ ∂haar(G) ∂haar(G)) =
      (∫⁻ y, ‖f y‖ₑ ∂haar(G)) * (∫⁻ z, ‖g z‖ₑ ∂haar(G))

/-- Young's (L^1) estimate for the representative integral. -/
def integrableConvolutionProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  ∀ (f g : G → ℂ), Integrable f haar(G) → Integrable g haar(G) →
    Integrable (convolutionValue haar(G) f g) haar(G) ∧
      (∫ x, ‖convolutionValue haar(G) f g x‖ ∂haar(G)) ≤ (∫ y, ‖f y‖ ∂haar(G)) * (∫ z, ‖g z‖ ∂haar(G))

def convolutionCongrProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  ∀ (f f' g g' : G → ℂ), f =ᵐ[haar(G)] f' → g =ᵐ[haar(G)] g' →
    ∀ x, convolutionValue haar(G) f g x = convolutionValue haar(G) f' g' x

/-- The integral determines a unique class in the canonical Haar (L^1) space. -/
def convolutionL1Prop : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  ∀ f g : CompactL1 G, ∃! h : CompactL1 G,
    (⇑h =ᵐ[haar(G)] convolutionValue haar(G) f g) ∧ ‖h‖ ≤ ‖f‖ * ‖g‖

/-- Pairing with a continuous test function permits the change of variables
(x=yz) and the interchange of the Haar integrals. -/
def integralConvolutionMulProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  ∀ (f g : G → ℂ) (h : C(G, ℂ)), Integrable f haar(G) → Integrable g haar(G) →
    (∫ x, convolutionValue haar(G) f g x * h x ∂haar(G)) =
      ∫ y, ∫ z, f y * g z * h (y * z) ∂haar(G) ∂haar(G)

/-- The separated kernels arising by expanding a matrix coefficient into a finite
sum give products of the two one-variable pairings. -/
def integralConvolutionFiniteProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  ∀ (n : ℕ) (f g : G → ℂ) (h : C(G, ℂ)) (a b : Fin n → C(G, ℂ)),
    Integrable f haar(G) → Integrable g haar(G) →
    (∀ y z, h (y * z) = ∑ i, a i y * b i z) →
    (∫ x, convolutionValue haar(G) f g x * h x ∂haar(G)) =
      ∑ i, (∫ y, f y * a i y ∂haar(G)) * (∫ z, g z * b i z ∂haar(G))

/-- Complex conjugation after inversion preserves integrability and the (L^1) norm. -/
def involutionIntegrableProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  ∀ (f : G → ℂ), Integrable f haar(G) →
    Integrable (involutionValue f) haar(G) ∧
      (∫ x, ‖involutionValue f x‖ ∂haar(G)) = ∫ x, ‖f x‖ ∂haar(G)

/-- The continuous complex kernel is measurable in the product of the two
Borel σ-algebras. -/
def continuousKernelMeasurableProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
  ∀ h : C(G × G, ℂ), Measurable h

end
end AN06.Groups.CompactConvolutionSpecs
