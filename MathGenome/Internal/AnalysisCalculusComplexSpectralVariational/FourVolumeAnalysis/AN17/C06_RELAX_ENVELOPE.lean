import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.C06_RELAX_ENVELOPE
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.RelaxFormula
import Mathlib.Topology.Semicontinuity.Basic

open Filter Topology

namespace FourVolumeAnalysis.AN17

universe u

theorem relaxationEnvelope :
  ∀ {X : Type u} [MetricSpace X] (F : X → ENNReal),
    IsRelaxation F (ballRelaxation F) ∧
    (∀ x, ballRelaxation F x = ⨆ r : ℝ, ⨆ _ : 0 < r, ⨅ y ∈ Metric.ball x r, F y) ∧
    (∀ x, ballRelaxation F x =
      ⨅ s : ℕ → X, ⨅ _ : Tendsto s atTop (𝓝 x), liminf (fun j => F (s j)) atTop) ∧
    (∀ x, ∃ s : ℕ → X, Tendsto s atTop (𝓝 x) ∧
      Tendsto (fun j => F (s j)) atTop (𝓝 (ballRelaxation F x))) ∧
    (⨅ x, ballRelaxation F x) = (⨅ x, F x) ∧
    ∀ K : ENNReal → Set X,
      (∀ t < ⊤, IsCompact (K t) ∧ {x | F x ≤ t} ⊆ K t) →
      (∀ t < ⊤, {x | ballRelaxation F x ≤ t} ⊆ K (t + 1)) ∧
      ((⨅ x, F x) < ⊤ → ∃ x, (∀ y, ballRelaxation F x ≤ ballRelaxation F y) ∧
        ballRelaxation F x = ⨅ y, F y) := by
  intro X inst F
  have hinf : (⨅ x, ballRelaxation F x) = ⨅ x, F x := by
    refine le_antisymm (iInf_mono (ballRelaxation_le F)) (le_iInf fun x => ?_)
    rw [ballRelaxation_eq_liminf]
    exact le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall (iInf_le F))
  refine ⟨ballRelaxation_isRelaxation F, fun _ => rfl, ballRelaxation_eq_iInf F,
    ballRelaxation_recovery F, hinf, ?_⟩
  intro K hK
  have hsub : ∀ t < ⊤, {x | ballRelaxation F x ≤ t} ⊆ K (t + 1) := by
    intro t ht x hx
    obtain ⟨s, hs, hF⟩ := ballRelaxation_recovery F x
    have hlt : ballRelaxation F x < t + 1 :=
      lt_of_le_of_lt hx (ENNReal.lt_add_right ht.ne one_ne_zero)
    obtain ⟨hc, hmem⟩ := hK (t + 1) (ENNReal.add_lt_top.mpr ⟨ht, ENNReal.one_lt_top⟩)
    apply hc.isClosed.mem_of_tendsto hs
    filter_upwards [hF.eventually (gt_mem_nhds hlt)] with j hj
    exact hmem (le_of_lt hj)
  refine ⟨hsub, fun hfin => ?_⟩
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp hfin
  have hlsc : LowerSemicontinuous (ballRelaxation F) := by
    refine lowerSemicontinuous_iff_le_liminf.mpr fun x => ?_
    obtain ⟨s, h, hs⟩ := exists_seq_tendsto_liminf (f := 𝓝 x) (u := ballRelaxation F)
    exact (ballRelaxation_seqLowerSemicontinuous F x s hs).trans h.liminf_eq.le
  have hmem : a ∈ K (F a + 1) := hsub _ ha (ballRelaxation_le F a)
  have hc := (hK (F a + 1) (ENNReal.add_lt_top.mpr ⟨ha, ENNReal.one_lt_top⟩)).1
  obtain ⟨x, _, hmin⟩ := LowerSemicontinuousOn.exists_isMinOn ⟨a, hmem⟩ hc
    (hlsc.lowerSemicontinuousOn _)
  have hall (y : X) : ballRelaxation F x ≤ ballRelaxation F y := by
    rcases le_total (ballRelaxation F y) (F a) with hy | hy
    · exact hmin (hsub _ ha hy)
    · exact (hmin hmem).trans ((ballRelaxation_le F a).trans hy)
  exact ⟨x, hall, (le_antisymm (le_iInf hall) (iInf_le _ x)).trans hinf⟩

end FourVolumeAnalysis.AN17
