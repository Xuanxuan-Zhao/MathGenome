import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.CharacterData
import MathGenome.Internal.HarmonicAnalysis01.AN06.Groups.Haar
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Boundedness, continuity, and translation for the Haar Fourier transform. -/

open MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate

namespace AN06.Groups.AbelianTransform

universe u

section Monoid

variable {G : Type u} [Monoid G] [TopologicalSpace G] [MeasurableSpace G]

/-- The Fourier integral is continuous for the compact-open character topology. -/
theorem continuous_fourier [OpensMeasurableSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (μ : Measure G) (f : G →₁[μ] ℂ) :
    Continuous (fourier μ f) := by
  let _ : FirstCountableTopology (CharacterGroup G) :=
    (ContinuousMonoidHom.isInducing_toContinuousMap G Circle).firstCountableTopology
  change Continuous (fun χ : CharacterGroup G => ∫ x, f x * conj (χ x : ℂ) ∂μ)
  refine continuous_of_dominated (bound := fun x => ‖f x‖)
    (fun χ => (integrable_fourierL1Integrand f χ).aestronglyMeasurable) ?_
    (L1.integrable_coeFn f).norm ?_
  · intro χ
    exact Filter.Eventually.of_forall fun x => by simp
  · refine Filter.Eventually.of_forall fun x => ?_
    have heval : Continuous (fun χ : G →ₜ* Circle => χ x) := continuous_eval_const x
    exact continuous_const.mul (Complex.continuous_conj.comp (continuous_subtype_val.comp heval))

/-- The norm at any character is bounded by the input's L¹ norm. -/
theorem norm_fourier_apply_le (μ : Measure G) (f : G →₁[μ] ℂ) (χ : CharacterGroup G) :
    ‖fourier μ f χ‖ ≤ ‖f‖ := by
  rw [fourier_apply, L1.norm_eq_integral_norm]
  simpa only [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one] using
    (norm_integral_le_integral_norm (μ := μ) fun x => f x * conj (χ x : ℂ))

/-- The actual Fourier integral yields a bounded continuous function with the sup norm bound. -/
theorem exists_boundedContinuous_fourier [OpensMeasurableSpace G] [LocallyCompactSpace G]
    [SecondCountableTopology G] (μ : Measure G) (f : G →₁[μ] ℂ) :
    ∃ F : CharacterGroup G →ᵇ ℂ,
    (∀ χ, F χ = fourier μ f χ) ∧ ‖F‖ ≤ ‖f‖ := by
  let F := BoundedContinuousFunction.mkOfBound
    ⟨fourier μ f, continuous_fourier μ f⟩ (2 * ‖f‖)
    (BoundedContinuousFunction.dist_le_two_norm' (norm_fourier_apply_le μ f))
  exact ⟨F, fun _ => rfl, (BoundedContinuousFunction.norm_le (norm_nonneg f)).2
    (norm_fourier_apply_le μ f)⟩

end Monoid

section Borel

local instance {G : Type u} [TopologicalSpace G] : MeasurableSpace G := borel G
local instance {G : Type u} [TopologicalSpace G] : BorelSpace G := ⟨rfl⟩

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G]

/-- Left translation by `y` multiplies the Fourier integral by the conjugate of `χ y`. -/
theorem fourierIntegral_translate_left (μ : @Measure G (borel G))
    (hμ : D11.Ch21.isLeftHaarMeasure μ) (f : G → ℂ) (y : G) (χ : CharacterGroup G) :
    fourierIntegral μ (fun x => f (y⁻¹ * x)) χ = conj (χ y : ℂ) * fourierIntegral μ f χ := by
  let integrand : G → ℂ := fun x => f (y⁻¹ * x) * conj (χ x : ℂ)
  have hpres := Haar.haar_measurePreserving_mul_left μ hμ y
  change (∫ x, integrand x ∂μ) = _
  calc
    (∫ x, integrand x ∂μ) = ∫ z, integrand (y * z) ∂μ :=
      (hpres.integral_comp (Homeomorph.mulLeft y).measurableEmbedding integrand).symm
    _ = ∫ z, conj (χ y : ℂ) * (f z * conj (χ z : ℂ)) ∂μ := by
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun z => ?_
      simp only [integrand, inv_mul_cancel_left, map_mul, Circle.coe_mul]
      ac_rfl
    _ = conj (χ y : ℂ) * fourierIntegral μ f χ := integral_const_mul _ _

/-- The left translate of an L¹ class is represented by precomposition with `y⁻¹ * ·`. -/
theorem exists_fourier_translate_left (μ : @Measure G (borel G))
    (hμ : D11.Ch21.isLeftHaarMeasure μ) (f : G →₁[μ] ℂ) (y : G) :
    ∃ g : G →₁[μ] ℂ, ((g : G → ℂ) =ᵐ[μ] fun x => f (y⁻¹ * x)) ∧
      ∀ χ : CharacterGroup G, fourier μ g χ = conj (χ y : ℂ) * fourier μ f χ := by
  have hpres := Haar.haar_measurePreserving_mul_left μ hμ y⁻¹
  have hae := Lp.coeFn_compMeasurePreserving f hpres
  refine ⟨Lp.compMeasurePreserving _ hpres f, hae, fun χ => ?_⟩
  rw [fourier_eq_of_ae_eq _ hae]
  exact fourierIntegral_translate_left μ hμ f y χ

end Borel

end AN06.Groups.AbelianTransform
