import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.LCA.FourierData

/-! The convolution Banach algebra and its characters, with the AN06 Fourier convention. -/

open MeasureTheory
open scoped ComplexConjugate

namespace FourierAN06.LCA

open ExpandedFA.BanachAlgebra
open ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1)

universe u

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]

/-- The native L¹ convolution satisfies the commutative Banach algebra laws
and is represented almost everywhere by the scalar convolution integral. -/
theorem convolution_algebra :
    Specs.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters.ConvolutionAlgebra μ :=
  (GroupAlgebraCharacters.group_algebra_theorem G μ).1

/-- The Fourier transform is multiplicative for convolution. -/
theorem fourier_convolution (χ : PontryaginDual G) (f g : L1 μ) :
    fourier μ (convolution μ f g) χ = fourier μ f χ * fourier μ g χ :=
  GroupAlgebraCharacters.fourier_convolution μ χ f g

/-- Fourier evaluation at a dual character gives a nonzero multiplicative
continuous complex-linear functional with operator norm one. -/
theorem fourier_character (χ : PontryaginDual G) :
    ∃ Λ : L1 μ →L[ℂ] ℂ, (∀ f, Λ f = fourier μ f χ) ∧
      Λ.toLinearMap ≠ 0 ∧
      (∀ f g, Λ (convolution μ f g) = Λ f * Λ g) ∧ ‖Λ‖ = 1 :=
  ⟨GroupAlgebraCharacters.fourierLinear μ χ, fun _ => rfl,
    GroupAlgebraCharacters.fourierLinear_nonzero μ χ, fourier_convolution μ χ,
    GroupAlgebraCharacters.norm_fourierLinear μ χ⟩

/-- Every nonzero algebraic character of the convolution algebra is
continuous and is evaluation at a unique Pontryagin character. -/
theorem character_classification (Λ : L1 μ →ₗ[ℂ] ℂ) (hne : Λ ≠ 0)
    (hmul : ∀ f g, Λ (convolution μ f g) = Λ f * Λ g) :
    (∃! χ : PontryaginDual G, ∀ f, Λ f = fourier μ f χ) ∧ Continuous Λ :=
  (GroupAlgebraCharacters.group_algebra_theorem G μ).2.2 Λ ⟨hne, hmul⟩

/-- Left translation acts continuously on the orbit of each L¹ class. -/
theorem translation_continuity (f : L1 μ) :
    (∀ x : G, translate μ x f =ᵐ[μ] fun t => f (x⁻¹ * t)) ∧
      Continuous (fun x : G => translate μ x f) := by
  obtain ⟨hrep, _, _, hcont⟩ := GroupAlgebraCharacters.translation_theorem G μ
  exact ⟨fun x => hrep x f, hcont.comp (continuous_id.prodMk continuous_const)⟩

-- Both identities are stated in the chapter's common regular Haar context.
set_option linter.unusedSectionVars false in
/-- Left translation multiplies Fourier evaluation by the conjugate phase. -/
theorem fourier_translate (χ : PontryaginDual G) (x : G) (f : L1 μ) :
    fourier μ (translate μ x f) χ = conj (characterEval x χ) * fourier μ f χ :=
  GroupAlgebraCharacters.fourier_translate μ χ x f

set_option linter.unusedSectionVars false in
/-- Fourier evaluation intertwines convolution involution and conjugation. -/
theorem fourier_involution (f : L1 μ) :
    fourier μ (involutionL1 μ f) = fun χ => conj (fourier μ f χ) := by
  funext χ
  change (∫ x, involutionL1 μ f x * conj (χ x : ℂ) ∂μ) =
    conj (∫ x, f x * conj (χ x : ℂ) ∂μ)
  calc
    _ = ∫ x, conj (f x⁻¹) * conj (χ x : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [involutionL1_ae μ f] with x hx
      exact congrArg (fun z : ℂ => z * conj (χ x : ℂ)) hx
    _ = ∫ x, conj (f x) * (χ x : ℂ) ∂μ := by
      rw [← integral_inv_eq_self (fun x => conj (f x⁻¹) * conj (χ x : ℂ)) μ]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [inv_inv, map_inv, Circle.coe_inv_eq_conj, Complex.conj_conj]
    _ = _ := by
      rw [← integral_conj]
      simp only [map_mul, Complex.conj_conj]

end FourierAN06.LCA
