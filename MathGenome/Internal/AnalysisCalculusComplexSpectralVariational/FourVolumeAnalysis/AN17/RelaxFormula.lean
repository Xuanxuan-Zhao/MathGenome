import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RelaxFormula
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_RELAX_DEF

open Filter Topology

namespace FourVolumeAnalysis.AN17

variable {X : Type*} [MetricSpace X] (F : X → ENNReal)

/-- The envelope obtained from infima on open balls of positive radius. -/
noncomputable def ballRelaxation (x : X) : ENNReal :=
  Specs.FourVolumeAnalysis.AN17.ballRelaxation F x

theorem ballRelaxation_eq_liminf (x : X) :
    ballRelaxation F x = liminf F (𝓝 x) :=
  Metric.nhds_basis_ball.liminf_eq_iSup_iInf.symm

theorem ballRelaxation_le_liminf (x : X) (s : ℕ → X) (hs : Tendsto s atTop (𝓝 x)) :
    ballRelaxation F x ≤ liminf (fun j => F (s j)) atTop := by
  rw [ballRelaxation_eq_liminf]
  exact hs.liminf_le_liminf_comp (u := F)

theorem ballRelaxation_le : ballRelaxation F ≤ F := by
  intro x
  exact iSup_le fun r => iSup_le fun hr => iInf₂_le x (Metric.mem_ball_self hr)

theorem ballRelaxation_seqLowerSemicontinuous :
    SeqLowerSemicontinuous (ballRelaxation F) := by
  intro x s hs
  refine iSup_le fun r => iSup_le fun hr => le_liminf_of_le ?_ ?_
  · isBoundedDefault
  · filter_upwards [hs.eventually (Metric.ball_mem_nhds x hr)] with j hj
    rw [ballRelaxation_eq_liminf]
    refine le_liminf_of_le ?_ ?_
    · isBoundedDefault
    · filter_upwards [Metric.isOpen_ball.mem_nhds hj] with y hy
      exact iInf₂_le y hy

/-- The neighborhood liminf is realized along a sequence by first countability. -/
theorem ballRelaxation_recovery (x : X) :
    ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧ Tendsto (fun j => F (s j)) atTop (𝓝 (ballRelaxation F x)) := by
  by_cases h : ballRelaxation F x = ⊤
  · have hx : F x = ⊤ := top_unique (h ▸ ballRelaxation_le F x)
    exact ⟨fun _ => x, tendsto_const_nhds, by rw [h, ← hx]; exact tendsto_const_nhds⟩
  rw [ballRelaxation_eq_liminf]
  obtain ⟨s, hF, hs⟩ := exists_seq_tendsto_liminf (f := 𝓝 x) (u := F)
  exact ⟨s, hs, hF⟩

theorem ballRelaxation_isRelaxation : IsRelaxation F (ballRelaxation F) := by
  refine ⟨ballRelaxation_seqLowerSemicontinuous F, ballRelaxation_le F, ?_⟩
  intro G hG hGF x
  obtain ⟨s, hs, hF⟩ := ballRelaxation_recovery F x
  exact (hG x s hs).trans ((liminf_le_liminf (Eventually.of_forall fun j => hGF (s j))).trans
    hF.liminf_eq.le)

theorem ballRelaxation_eq_iInf (x : X) :
    ballRelaxation F x =
      ⨅ s : ℕ → X, ⨅ _ : Tendsto s atTop (𝓝 x), liminf (fun j => F (s j)) atTop := by
  refine le_antisymm (le_iInf fun s => le_iInf (ballRelaxation_le_liminf F x s)) ?_
  obtain ⟨s, hs, hF⟩ := ballRelaxation_recovery F x
  exact (iInf₂_le s hs).trans hF.liminf_eq.le

end FourVolumeAnalysis.AN17
