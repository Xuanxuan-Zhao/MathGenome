import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CharacterData
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ConvolutionData
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch14.ScalarIntegration
import MathGenome.Internal.RealAnalysis.Specs.D11.Ch19.ComplexRadonVariation
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! The data used in the general LCA Fourier chapter, with Borel measures and no countability hypotheses. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace Specs.FourierAN06.LCA

universe u

variable {G : Type u} [Monoid G] [TopologicalSpace G]

abbrev DualBorelType := (G : Type u) → [Monoid G] → [TopologicalSpace G] →
  MeasurableSpace (PontryaginDual G)

@[instance_reducible] def dualBorelValue : DualBorelType.{u} := fun G _ _ => borel (PontryaginDual G)

local instance : MeasurableSpace (PontryaginDual G) := borel (PontryaginDual G)

abbrev CharacterEvalType := ∀ {G : Type u} [Monoid G] [TopologicalSpace G],
  G → PontryaginDual G → ℂ

def characterEvalValue : CharacterEvalType.{u} := fun x χ => (χ x : ℂ)

def continuousCharacterEvalProp : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G] (x : G),
    Continuous (characterEvalValue x)

def normCharacterEvalProp : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G] (x : G) (χ : PontryaginDual G),
    ‖characterEvalValue x χ‖ = 1

abbrev BidualEvalType := _root_.Specs.AN06.Groups.bidualEvalType.{u}
def bidualEvalValue : BidualEvalType.{u} := _root_.Specs.AN06.Groups.bidualEval

abbrev FourierIntegralType := _root_.Specs.AN06.Groups.fourierIntegralType.{u}
def fourierIntegralValue : FourierIntegralType.{u} := _root_.Specs.AN06.Groups.fourierIntegral

abbrev FourierType := _root_.Specs.AN06.Groups.fourierType.{u}
def fourierValue : FourierType.{u} := _root_.Specs.AN06.Groups.fourier

abbrev ConvolutionIntegralType := _root_.Specs.AN06.Groups.ConvolutionData.ConvolutionType.{u}
def convolutionIntegralValue : ConvolutionIntegralType.{u} :=
  _root_.Specs.AN06.Groups.ConvolutionData.convolutionValue

abbrev InvolutionType := _root_.Specs.AN06.Groups.ConvolutionData.InvolutionType.{u}
def involutionValue : InvolutionType.{u} :=
  _root_.Specs.AN06.Groups.ConvolutionData.involutionValue

abbrev InverseComplexType := ∀ {G : Type u} [Monoid G] [TopologicalSpace G],
  ComplexMeasure (PontryaginDual G) → G → ℂ

/-- The D11 complex integral, unfolded into the Jordan parts of the real and imaginary measures. -/
def inverseComplexValue : InverseComplexType.{u} := fun ν x =>
  let e := characterEvalValue x
  let p := _root_.Specs.D11.Ch14.Jordan.positivePart_value
  let n := _root_.Specs.D11.Ch14.Jordan.negativePart_value
  ((∫ χ, e χ ∂(p ν.re)) - (∫ χ, e χ ∂(n ν.re))) +
    Complex.I * ((∫ χ, e χ ∂(p ν.im)) - (∫ χ, e χ ∂(n ν.im)))

abbrev InversePositiveType := ∀ {G : Type u} [Monoid G] [TopologicalSpace G]
  (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν], G → ℂ

def inversePositiveValue : InversePositiveType.{u} :=
  fun ν _ x => ∫ χ, characterEvalValue x χ ∂ν

abbrev MeasureToComplexType := ∀ {X : Type u} [MeasurableSpace X]
  (ν : Measure X) [IsFiniteMeasure ν], ComplexMeasure X

def measureToComplexValue : MeasureToComplexType.{u} :=
  fun ν _ => ν.toSignedMeasure.toComplexMeasure 0

def inverseComplexOfMeasureProp : Prop :=
  ∀ {G : Type u} [Monoid G] [TopologicalSpace G]
    (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν],
    inverseComplexValue (measureToComplexValue ν) = inversePositiveValue ν

abbrev IsPositiveDefiniteType := ∀ {G : Type u} [Group G], (G → ℂ) → Prop

def isPositiveDefiniteValue : IsPositiveDefiniteType.{u} := fun b =>
  ∀ (n : ℕ) (x : Fin n → _) (c : Fin n → ℂ),
    let q := ∑ i, ∑ j, c i * conj (c j) * b ((x i)⁻¹ * x j)
    q.im = 0 ∧ 0 ≤ q.re

section LCA

open _root_.Specs.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1)
open _root_.Specs.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters
  (translateValue convolutionValue)

abbrev TranslateType := ∀ {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant],
  G → L1 μ →ₗᵢ[ℂ] L1 μ

def l1TranslateValue : TranslateType.{u} := fun {_} _ _ _ _ _ _ _ μ _ =>
  translateValue μ

abbrev ConvolutionType := ∀ {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant],
  L1 μ → L1 μ → L1 μ

def l1ConvolutionValue : ConvolutionType.{u} := fun {_} _ _ _ _ _ _ _ μ _ =>
  convolutionValue μ

def convolutionAeProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f g : L1 μ),
    l1ConvolutionValue μ f g =ᵐ[μ] convolutionIntegralValue μ f g

abbrev InvolutionL1Type := ∀ {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
  L1 μ → L1 μ

def involutionL1Value : InvolutionL1Type.{u} := by
  intro G _ _ _ _ _ _ μ _ _ f
  exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp
    (Lp.compMeasurePreserving Inv.inv (Measure.measurePreserving_inv μ) f)

def involutionL1AeProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : L1 μ),
    involutionL1Value μ f =ᵐ[μ] involutionValue f

def involutionL1InvolutiveProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    Function.Involutive (involutionL1Value μ)

def normInvolutionL1Prop : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : L1 μ),
    ‖involutionL1Value μ f‖ = ‖f‖

abbrev IsComplexRadonType := ∀ {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G],
  ComplexMeasure (PontryaginDual G) → Prop

def isComplexRadonValue : IsComplexRadonType.{u} := by
  intro G _ _ _ _ ν
  exact _root_.Specs.D11.Ch19.ComplexRadonVariation.isComplexRadon_value ν

def isComplexRadonOfMeasureProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν] [ν.Regular],
    isComplexRadonValue (measureToComplexValue ν)

abbrev IsCompatibleDualHaarType := ∀ {G : Type u} [CommGroup G] [TopologicalSpace G]
  [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
  Measure (PontryaginDual G) → Prop

def isCompatibleDualHaarValue : IsCompatibleDualHaarType.{u} := by
  intro G _ _ _ _ _ _ _ μ _ _ m
  exact m.IsHaarMeasure ∧ m.Regular ∧
    ∀ ν : ComplexMeasure (PontryaginDual G),
      isComplexRadonValue ν → Integrable (inverseComplexValue ν) μ →
      Integrable (fourierIntegralValue μ (inverseComplexValue ν)) m ∧
        ν = m.withDensityᵥ (fourierIntegralValue μ (inverseComplexValue ν))

end LCA
end Specs.FourierAN06.LCA
