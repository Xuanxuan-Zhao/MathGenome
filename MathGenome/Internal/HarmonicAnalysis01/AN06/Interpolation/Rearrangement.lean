import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The common interpolation definitions and their basic properties on a.e. classes. -/

open MeasureTheory Set
open scoped ENNReal

namespace AN06.Interpolation

noncomputable section

abbrev distribution := @RearrangementSpec.distributionValue
abbrev weakSize := @RearrangementSpec.weakSizeValue
abbrev rearrangement := @RearrangementSpec.rearrangementValue
abbrev LebesgueDecomposition := @RearrangementSpec.lebesgueDecompositionValue
abbrev MemLebesgueSum := @RearrangementSpec.memLebesgueSumValue
abbrev lebesgueK := @RearrangementSpec.lebesgueKValue
abbrev dtOverT := RearrangementSpec.dtOverTValue
abbrev halfLineNorm := RearrangementSpec.halfLineNormValue
abbrev lorentzSize := @RearrangementSpec.lorentzSizeValue
abbrev lorentzEndpointSize := @RearrangementSpec.lorentzEndpointSizeValue

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
  {μ : Measure X} {f g : X → E}

theorem distribution_congr_ae (hfg : f =ᵐ[μ] g) :
    distribution μ f = distribution μ g := by
  funext a
  apply measure_congr
  filter_upwards [hfg] with x hx
  show (a < ‖f x‖) = (a < ‖g x‖)
  rw [hx]

theorem weakSize_congr_ae (hfg : f =ᵐ[μ] g) (p : ℝ) :
    weakSize μ p f = weakSize μ p g := by
  have hD : P102.U2.distribution μ f = P102.U2.distribution μ g :=
    distribution_congr_ae hfg
  unfold weakSize RearrangementSpec.weakSizeValue P102.U2.weakSize
  rw [hD]

theorem rearrangement_congr_ae (hfg : f =ᵐ[μ] g) :
    rearrangement μ f = rearrangement μ g := by
  have hD : RearrangementSpec.distributionValue μ f =
      RearrangementSpec.distributionValue μ g := distribution_congr_ae hfg
  unfold rearrangement RearrangementSpec.rearrangementValue
  rw [hD]

theorem antitone_rearrangement (μ : Measure X) (f : X → E) :
    Antitone (rearrangement μ f) := by
  intro s t hst
  apply sInf_le_sInf
  rintro _ ⟨a, ⟨ha, hD⟩, rfl⟩
  exact ⟨a, ⟨ha, hD.trans (ENNReal.ofReal_le_ofReal hst)⟩, rfl⟩

theorem measurable_rearrangement (μ : Measure X) (f : X → E) :
    Measurable (rearrangement μ f) :=
  (antitone_rearrangement μ f).measurable

private theorem lebesgueDecomposition_congr_ae (hfg : f =ᵐ[μ] g)
    (p₀ p₁ : ℝ≥0∞) (u v : X → E) :
    LebesgueDecomposition μ p₀ p₁ f u v ↔ LebesgueDecomposition μ p₀ p₁ g u v := by
  constructor
  · rintro ⟨hu, hv, huv⟩
    exact ⟨hu, hv, huv.trans hfg⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨hu, hv, huv.trans hfg.symm⟩

theorem memLebesgueSum_congr_ae (hfg : f =ᵐ[μ] g) (p₀ p₁ : ℝ≥0∞) :
    MemLebesgueSum μ p₀ p₁ f ↔ MemLebesgueSum μ p₀ p₁ g := by
  unfold MemLebesgueSum RearrangementSpec.memLebesgueSumValue
  simp only [lebesgueDecomposition_congr_ae hfg]

theorem lebesgueK_congr_ae (hfg : f =ᵐ[μ] g) (p₀ p₁ : ℝ≥0∞) :
    lebesgueK μ p₀ p₁ f = lebesgueK μ p₀ p₁ g := by
  unfold lebesgueK RearrangementSpec.lebesgueKValue
  simp only [lebesgueDecomposition_congr_ae hfg]

theorem lebesgueK_lt_top_iff (μ : Measure X) (p₀ p₁ : ℝ≥0∞)
    (f : X → E) (t : ℝ) :
    lebesgueK μ p₀ p₁ f t < ∞ ↔ MemLebesgueSum μ p₀ p₁ f := by
  unfold lebesgueK RearrangementSpec.lebesgueKValue
  rw [sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨u, v, huv, _⟩, _⟩
    exact ⟨u, v, huv⟩
  · rintro ⟨u, v, huv⟩
    refine ⟨_, ⟨u, v, huv, rfl⟩, ?_⟩
    exact ENNReal.add_lt_top.mpr ⟨huv.1.eLpNorm_lt_top,
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top huv.2.1.eLpNorm_lt_top⟩

theorem lorentzSize_congr_ae (hfg : f =ᵐ[μ] g) (p : ℝ) (r : ℝ≥0∞) :
    lorentzSize μ p r f = lorentzSize μ p r g := by
  have hR : RearrangementSpec.rearrangementValue μ f =
      RearrangementSpec.rearrangementValue μ g := rearrangement_congr_ae hfg
  unfold lorentzSize RearrangementSpec.lorentzSizeValue
  rw [hR]

theorem lorentzEndpointSize_congr_ae (hfg : f =ᵐ[μ] g) :
    lorentzEndpointSize μ f = lorentzEndpointSize μ g := by
  exact essSup_congr_ae (hfg.fun_comp (fun z : E => ENNReal.ofReal ‖z‖))

theorem lorentzEndpointSize_eq_eLpNorm (hf : AEStronglyMeasurable f μ) :
    lorentzEndpointSize μ f = eLpNorm f ∞ μ := by
  rw [eLpNorm_exponent_top hf, eLpNormEssSup]
  simp [lorentzEndpointSize, RearrangementSpec.lorentzEndpointSizeValue, P102.U2.weakSizeInfinity]

end

end AN06.Interpolation
