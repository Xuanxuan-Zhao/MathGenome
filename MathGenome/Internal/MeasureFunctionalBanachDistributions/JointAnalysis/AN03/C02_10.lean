import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN03.C02_10
import Mathlib.Analysis.RCLike.Lemmas

open MeasureTheory Filter Topology
universe u
namespace JointAnalysis.AN03.C02_10

theorem strictDeviation : Specs.JointAnalysis.AN03.C02_10.strictDeviation.{u} := by
  intro X _ K _ μ f g
  rw [tendstoInMeasure_iff_norm]
  constructor
  · intro h δ hδ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h δ hδ)
      (fun _ => zero_le) (fun n => measure_mono fun x hx => (show δ < ‖f n x - g x‖ from hx).le)
  · intro h δ hδ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h _ (half_pos hδ))
      (fun _ => zero_le) (fun _ => measure_mono fun _ hx => lt_of_lt_of_le (half_lt_self hδ) hx)

theorem normToMeasure : Specs.JointAnalysis.AN03.C02_10.normToMeasure.{u} := by
  intro X _ K _ μ p _ f g hf hg h
  exact TendstoInMeasure.congr (fun n => (hf n).coeFn_toLp) hg.coeFn_toLp
    (tendstoInMeasure_of_tendsto_Lp h)

theorem furtherSubsequence : Specs.JointAnalysis.AN03.C02_10.furtherSubsequence.{u} := by
  intro X _ K _ μ f g h s hs
  exact (h.comp hs.tendsto_atTop).exists_seq_tendsto_ae

theorem uniqueLimit : Specs.JointAnalysis.AN03.C02_10.uniqueLimit.{u} := by
  intro X _ K _ μ f g h hg hh
  exact tendstoInMeasure_ae_unique hg hh

theorem aeToMeasure : Specs.JointAnalysis.AN03.C02_10.aeToMeasure.{u} := by
  intro X _ K _ _ _ μ _ f g hf h
  exact tendstoInMeasure_of_tendsto_ae (fun n => (hf n).aestronglyMeasurable) h

theorem finiteCriterion : Specs.JointAnalysis.AN03.C02_10.finiteCriterion.{u} := by
  intro X _ K _ _ _ μ _ f g hf
  exact exists_seq_tendstoInMeasure_atTop_iff (fun n => (hf n).aestronglyMeasurable)

end JointAnalysis.AN03.C02_10
