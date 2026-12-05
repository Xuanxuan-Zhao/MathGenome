import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData

/-! The group algebra and its characters for a locally compact Hausdorff abelian group. -/

open MeasureTheory
open scoped ComplexConjugate

namespace Specs.FourierAN06.LCA

open _root_.Specs.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1 ConvolutionAlgebra)

universe u

/-- The Banach algebra laws for the Bochner convolution on the native L¹ space,
including the almost-everywhere scalar integral formula and the L¹ estimate. -/
def convolutionAlgebraProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    ConvolutionAlgebra μ

/-- Evaluation of the Fourier integral at each dual character is a nonzero
multiplicative continuous linear functional of norm one. -/
def fourierCharacterProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (χ : PontryaginDual G),
    ∃ Λ : L1 μ →L[ℂ] ℂ, (∀ f, Λ f = fourierValue μ f χ) ∧
      Λ.toLinearMap ≠ 0 ∧
      (∀ f g, Λ (l1ConvolutionValue μ f g) = Λ f * Λ g) ∧ ‖Λ‖ = 1

/-- Algebraic multiplicativity and nonvanishing suffice for continuity and
unique representation by a character of the group. -/
def characterClassificationProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (Λ : L1 μ →ₗ[ℂ] ℂ),
    Λ ≠ 0 → (∀ f g, Λ (l1ConvolutionValue μ f g) = Λ f * Λ g) →
    (∃! χ : PontryaginDual G, ∀ f, Λ f = fourierValue μ f χ) ∧ Continuous Λ

/-- The translation orbit is continuous in L¹ and each translate has
the indicated representative. -/
def translationContinuityProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : L1 μ),
    (∀ x : G, l1TranslateValue μ x f =ᵐ[μ] fun t => f (x⁻¹ * t)) ∧
      Continuous (fun x : G => l1TranslateValue μ x f)

def fourierTranslateProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (χ : PontryaginDual G)
    (x : G) (f : L1 μ),
    fourierValue μ (l1TranslateValue μ x f) χ =
      conj (characterEvalValue x χ) * fourierValue μ f χ

def fourierInvolutionProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f : L1 μ),
    fourierValue μ (involutionL1Value μ f) = fun χ => conj (fourierValue μ f χ)

end Specs.FourierAN06.LCA
