import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN03.C02_04
import MathGenome.Internal.RealAnalysis.D11.Ch06.DominatedConvergence

open Filter MeasureTheory
open scoped Topology ENNReal
open D11.Ch04.AeCommonException
universe u

namespace JointAnalysis.AN03.C02_06

theorem dominated_convergence : Specs.JointAnalysis.AN03.C02_06.dominated_convergence.{u} := by
  intro X 𝕜 _ _ _ _ μ F f g hF hf hlim hg hb
  obtain ⟨hgm, hgi⟩ := (C02_04.scalarIntegrable_iff μ g).mp hg
  have hgabs := (C02_04.scalarIntegrable_iff μ (fun x => |g x|)).mpr ⟨continuous_abs.measurable.comp hgm, hgi.abs⟩
  have h := D11.Ch06.DominatedConvergence.dominated_convergence μ F f
    (fun x => |g x|) hF hf hgabs (fun _ => abs_nonneg _)
    (fun n => (almostEverywhere_iff_native μ _).mpr
      ((hb n).mono fun x hx => hx.trans (le_abs_self _)))
    ((almostEverywhere_iff_native μ _).mpr hlim)
  refine ⟨h, ?_⟩
  obtain ⟨_, _, herr, hconv, _⟩ := h
  have heq (n : ℕ) : (∫ x, ‖F n x - f x‖ ∂μ) =
      (Specs.JointAnalysis.AN03.C02_04.nonnegativeIntegral_value μ
        (fun x => ENNReal.ofReal ‖F n x - f x‖)).toReal := by
    have hm : Measurable (fun x => ‖F n x - f x‖) := (herr n).1
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => norm_nonneg _)
      hm.aestronglyMeasurable]
    exact congrArg ENNReal.toReal (C02_04.eq_lintegral μ _ hm.ennreal_ofReal).symm
  simp only [heq]
  simpa only [Specs.JointAnalysis.AN03.C02_04.nonnegativeIntegral_value, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hconv

theorem bounded_convergence : Specs.JointAnalysis.AN03.C02_06.bounded_convergence.{u} := by
  intro X 𝕜 _ _ _ _ μ F f M hμ hF hf hlim hb
  let : IsFiniteMeasure μ := ⟨hμ⟩
  exact dominated_convergence μ F f (fun _ => M) hF hf hlim
    ((C02_04.scalarIntegrable_iff μ _).mpr ⟨measurable_const, integrable_const M⟩) hb

end JointAnalysis.AN03.C02_06
