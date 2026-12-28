import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_GAMMA_ENVELOPE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_RELAX_ENVELOPE
import Mathlib.Topology.Order.MonotoneConvergence

open Filter Topology

namespace FourVolumeAnalysis.AN17
variable {X : Type*} [MetricSpace X]

theorem gammaConverges_monotone (F : ℕ → X → ENNReal)
    (hm : Monotone F) (hl : ∀ j, SeqLowerSemicontinuous (F j)) :
    GammaConverges F (fun x => ⨆ j, F j x) := by
  intro x
  constructor
  · intro s hs
    refine iSup_le fun k => (hl k x s hs).trans (liminf_le_liminf ?_)
    filter_upwards [eventually_ge_atTop k] with j hj
    exact hm hj (s j)
  · refine ⟨fun _ => x, tendsto_const_nhds, ?_⟩
    exact limsup_le_of_le (by isBoundedDefault)
      (.of_forall fun j => le_iSup (fun k => F k x) j)

theorem gammaConverges_antitone (F : ℕ → X → ENNReal) (hm : Antitone F) :
    GammaConverges F (ballRelaxation (fun x => ⨅ j, F j x)) := by
  have hball (x : X) (r : ℝ) : Tendsto (gammaBallInf F x r) atTop
      (𝓝 (⨅ y ∈ Metric.ball x r, ⨅ j, F j y)) := by
    have ha : Antitone (gammaBallInf F x r) :=
      fun _ _ hij => iInf_mono fun y => iInf_mono fun _ => hm hij y
    have he : (⨅ j, gammaBallInf F x r j) = ⨅ y ∈ Metric.ball x r, ⨅ j, F j y := by
      unfold gammaBallInf
      refine le_antisymm (le_iInf₂ fun y hy => le_iInf fun j => ?_)
        (le_iInf fun j => le_iInf₂ fun y hy => ?_)
      · exact iInf_le_of_le j (iInf₂_le y hy)
      · exact iInf₂_le_of_le y hy (iInf_le _ j)
    rw [← he]
    exact tendsto_atTop_iInf ha
  apply (gammaConverges_iff_envelopes F _).mpr
  constructor
  · funext x
    exact iSup_congr fun r => iSup_congr fun _ => (hball x r).liminf_eq
  · funext x
    symm
    exact iSup_congr fun r => iSup_congr fun _ => (hball x r).limsup_eq

theorem gammaConverges_const (G : X → ENNReal) :
    GammaConverges (fun _ => G) (ballRelaxation G) := by
  simpa only [iInf_const] using gammaConverges_antitone (fun _ => G) antitone_const

end FourVolumeAnalysis.AN17
