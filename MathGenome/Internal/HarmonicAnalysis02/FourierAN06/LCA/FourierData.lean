import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CharacterData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.ConvolutionData
import MathGenome.Internal.RealAnalysis.D11.Ch14.ScalarIntegration
import MathGenome.Internal.RealAnalysis.D11.Ch19.ComplexRadonVariation
import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-! Common Fourier data for locally compact Hausdorff abelian groups. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace FourierAN06.LCA

universe u

/-- The Borel measurable space of the compact-open dual. Open this namespace's
scope to use it with the standard measure notation. -/
scoped instance dualBorel (G : Type u) [Monoid G] [TopologicalSpace G] :
    MeasurableSpace (PontryaginDual G) :=
  borel (PontryaginDual G)

scoped instance dualBorelSpace (G : Type u) [Monoid G] [TopologicalSpace G] :
    BorelSpace (PontryaginDual G) :=
  ⟨rfl⟩

section Characters

variable {G : Type u} [Monoid G] [TopologicalSpace G]

/-- Complex-valued evaluation of characters at a fixed group element. -/
def characterEval (x : G) (χ : PontryaginDual G) : ℂ :=
  ↑(χ x)

theorem continuous_characterEval (x : G) : Continuous (characterEval x) :=
  continuous_subtype_val.comp
    (show Continuous (fun χ : G →ₜ* Circle => χ x) from continuous_eval_const x)

@[simp]
theorem norm_characterEval (x : G) (χ : PontryaginDual G) : ‖characterEval x χ‖ = 1 :=
  Circle.norm_coe (χ x)

theorem integrable_characterEval (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν]
    (x : G) : Integrable (characterEval x) ν := by
  refine (integrable_const (1 : ℝ)).mono' (continuous_characterEval x).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun χ => (norm_characterEval x χ).le

/-- The evaluation homomorphism into the double dual. -/
abbrev bidualEval : G →* PontryaginDual (PontryaginDual G) :=
  AN06.Groups.bidualEval

variable [MeasurableSpace G]

/-- The Fourier integral with the conjugate of the character in the integrand. -/
abbrev fourierIntegral (μ : Measure G) (f : G → ℂ) : PontryaginDual G → ℂ :=
  AN06.Groups.fourierIntegral μ f

/-- Fourier evaluation of an L¹ class. -/
abbrev fourier (μ : Measure G) (f : G →₁[μ] ℂ) : PontryaginDual G → ℂ :=
  AN06.Groups.fourier μ f

end Characters

section Representatives

variable {G : Type u} [Group G]

/-- Involution of an ordinary function, given by conjugation at the inverse. -/
abbrev involution (f : G → ℂ) : G → ℂ :=
  AN06.Groups.ConvolutionData.involution f

/-- The pointwise convolution kernel on representatives. -/
abbrev convolutionIntegral [MeasurableSpace G] (μ : Measure G) (f g : G → ℂ) : G → ℂ :=
  AN06.Groups.ConvolutionData.convolution μ f g

/-- The finite quadratic form condition for positive definiteness.
The Bochner theorem applies it to continuous functions. -/
def IsPositiveDefinite (b : G → ℂ) : Prop :=
  ∀ (n : ℕ) (x : Fin n → G) (c : Fin n → ℂ),
    let q := ∑ i, ∑ j, c i * conj (c j) * b ((x i)⁻¹ * x j)
    q.im = 0 ∧ 0 ≤ q.re

end Representatives

section GroupAlgebra

open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1)

/-- Left translation of an L¹ class by a group element. -/
abbrev translate {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (x : G) : L1 μ →ₗᵢ[ℂ] L1 μ :=
  ExpandedFA.BanachAlgebra.GroupAlgebraCharacters.translate μ x

/-- Convolution of two L¹ classes. -/
abbrev convolution {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsMulLeftInvariant] (f g : L1 μ) : L1 μ :=
  ExpandedFA.BanachAlgebra.GroupAlgebraCharacters.convolution μ f g

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem convolution_ae (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] (f g : L1 μ) :
    convolution μ f g =ᵐ[μ] convolutionIntegral μ f g :=
  (ExpandedFA.BanachAlgebra.GroupAlgebraCharacters.convolution_pointwise μ f g).2

end GroupAlgebra

section InvolutionL1

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- Involution on L¹ obtained from the measure-preserving inversion map
followed by complex conjugation. -/
def involutionL1 (f : G →₁[μ] ℂ) : G →₁[μ] ℂ :=
  (Complex.conjCLE : ℂ →L[ℝ] ℂ).compLp
    (Lp.compMeasurePreserving Inv.inv (Measure.measurePreserving_inv μ) f)

theorem involutionL1_ae (f : G →₁[μ] ℂ) :
    involutionL1 μ f =ᵐ[μ] involution f := by
  have h := (Complex.conjCLE : ℂ →L[ℝ] ℂ).coeFn_compLp'
    (Lp.compMeasurePreserving Inv.inv (Measure.measurePreserving_inv μ) f)
  exact h.trans <| (Lp.coeFn_compMeasurePreserving f (Measure.measurePreserving_inv μ)).fun_comp conj

theorem involutionL1_involutive : Function.Involutive (involutionL1 μ) := by
  intro f
  apply Lp.ext
  have h := (involutionL1_ae μ f).comp_tendsto
    (Measure.measurePreserving_inv μ).quasiMeasurePreserving.tendsto_ae
  refine (involutionL1_ae μ (involutionL1 μ f)).trans ?_
  filter_upwards [h] with x hx
  change conj (involutionL1 μ f x⁻¹) = f x
  change involutionL1 μ f x⁻¹ = conj (f (x⁻¹)⁻¹) at hx
  rw [hx, inv_inv, Complex.conj_conj]

theorem norm_involutionL1 (f : G →₁[μ] ℂ) : ‖involutionL1 μ f‖ = ‖f‖ := by
  simp only [L1.norm_eq_integral_norm]
  have h : (fun x => ‖involutionL1 μ f x‖) =ᵐ[μ] fun x => ‖involution f x‖ :=
    (involutionL1_ae μ f).fun_comp norm
  rw [integral_congr_ae h]
  change (∫ x, ‖conj (f x⁻¹)‖ ∂μ) = ∫ x, ‖f x‖ ∂μ
  simp only [Complex.norm_conj]
  exact integral_inv_eq_self (fun x => ‖f x‖) μ

end InvolutionL1

section Measures

open D11.Ch14.ScalarIntegration
open D11.Ch14.TotalVariation (complex_finite)

variable {G : Type u} [Monoid G] [TopologicalSpace G]

private theorem complexIntegrable_characterEval (ν : ComplexMeasure (PontryaginDual G)) (x : G) :
    complexIntegrable ν (characterEval x) := by
  let := complex_finite ν
  exact (complexIntegrable_iff ν _).mpr
    ⟨(continuous_characterEval x).measurable, integrable_characterEval _ x⟩

/-- The Fourier–Stieltjes inverse transform of a finite complex measure. -/
def inverseComplex (ν : ComplexMeasure (PontryaginDual G)) (x : G) : ℂ :=
  complexIntegral ν (characterEval x) (complexIntegrable_characterEval ν x)

/-- The inverse transform with respect to a finite positive measure. -/
def inversePositive (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν] (x : G) : ℂ :=
  ∫ χ, characterEval x χ ∂ν

/-- Embed a finite positive measure as a complex measure with zero imaginary part. -/
def measureToComplex {X : Type u} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] :
    ComplexMeasure X :=
  ν.toSignedMeasure.toComplexMeasure 0

private theorem toJordanDecomposition_toSignedMeasure {X : Type u} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] :
    ν.toSignedMeasure.toJordanDecomposition =
      ⟨ν, 0, Measure.MutuallySingular.zero_right⟩ := by
  apply SignedMeasure.toJordanDecomposition_eq
  simp [JordanDecomposition.toSignedMeasure]

theorem inverseComplex_ofMeasure (ν : Measure (PontryaginDual G)) [IsFiniteMeasure ν] :
    inverseComplex (measureToComplex ν) = inversePositive ν := by
  funext x
  simp only [inverseComplex, inversePositive, complexIntegral, measureToComplex,
    SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure,
    D11.Ch14.Jordan.positivePart, D11.Ch14.Jordan.negativePart,
    toJordanDecomposition_toSignedMeasure, SignedMeasure.toJordanDecomposition_zero,
    JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart,
    integral_zero_measure, sub_zero, mul_zero, add_zero]

end Measures

section Haar

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- The D11 Radon condition, equivalently regularity of total variation. -/
abbrev isComplexRadon (ν : ComplexMeasure (PontryaginDual G)) : Prop :=
  D11.Ch19.isComplexRadon ν

theorem isComplexRadon_ofMeasure (ν : Measure (PontryaginDual G))
    [IsFiniteMeasure ν] [ν.Regular] : isComplexRadon (measureToComplex ν) := by
  unfold isComplexRadon D11.Ch19.isComplexRadon D11.Ch19.isSignedRadon
  simp only [D11.Ch14.ScalarInterfaces.realPart, D11.Ch14.ScalarInterfaces.imaginaryPart,
    measureToComplex, SignedMeasure.re_toComplexMeasure, SignedMeasure.im_toComplexMeasure,
    D11.Ch14.Jordan.positivePart, D11.Ch14.Jordan.negativePart,
    toJordanDecomposition_toSignedMeasure, SignedMeasure.toJordanDecomposition_zero,
    JordanDecomposition.zero_posPart, JordanDecomposition.zero_negPart,
    D11.Ch18.isRadon_iff_regular]
  exact ⟨⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩

end Haar

/-- The dual Haar normalization characterized by integrability and the
representing-measure identity for every integrable Fourier–Stieltjes inverse. -/
def IsCompatibleDualHaar {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (m : Measure (PontryaginDual G)) : Prop :=
  m.IsHaarMeasure ∧ m.Regular ∧
    ∀ ν : ComplexMeasure (PontryaginDual G),
      isComplexRadon ν → Integrable (inverseComplex ν) μ →
      Integrable (fourierIntegral μ (inverseComplex ν)) m ∧
        ν = m.withDensityᵥ (fourierIntegral μ (inverseComplex ν))

end FourierAN06.LCA
