import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.PlaneComparison
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

open Metric Filter Topology InnerProductSpace Real
namespace FourVolumes.AN05

private lemma logPotential {X : Type} [TopologicalSpace X] {D : Set X} {g : X → ℂ}
    (hg : ContinuousOn g D) :
    IsUpperSemicontinuousPotential D (fun z => ENNReal.log (ENNReal.ofReal ‖g z‖)) := by
  refine ⟨(ENNReal.continuous_log.comp_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn hg.norm)).upperSemicontinuousOn, ?_⟩
  intro z _
  simp

private lemma planeLog {D : Set ℂ} {g : ℂ → ℂ} (ho : IsOpen D)
    (hg : DifferentiableOn ℂ g D) :
    IsSubharmonicOn D (fun z => ENNReal.log (ENNReal.ofReal ‖g z‖)) := by
  have hu := logPotential hg.continuousOn
  apply subharmonic_of_small ho hu
  intro a ha
  by_cases h : g a = 0
  · exact Eventually.of_forall fun r => by simp [h]
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (ho.mem_nhds ha)
      ((hg.continuousOn.continuousAt (ho.mem_nhds ha)).eventually_ne h))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with r (hr : 0 < r) (hrδ : r < δ)
  have hd : ∀ z ∈ closedBall a r, z ∈ D ∧ g z ≠ 0 :=
    fun _ hz => hball (closedBall_subset_closedBall hrδ.le hz)
  have hs : sphere a r ⊆ D := fun z hz => (hd z (sphere_subset_closedBall hz)).1
  apply le_extendedCircleMean hr ⟨hu.1.mono hs, fun z hz => hu.2 z (hs hz)⟩
  intro f hf hmaj
  have hh : HarmonicOnNhd (fun z => Real.log ‖g z‖) (closedBall a r) :=
    fun z hz => (hg.analyticOnNhd ho z (hd z hz).1).harmonicAt_log_norm (hd z hz).2
  have hm := hh.continuousOn.mono sphere_subset_closedBall
  have he : circleAverage (fun z => Real.log ‖g z‖) a r = Real.log ‖g a‖ :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hr])
  rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr h), EReal.coe_le_coe_iff, ← he]
  apply circleAverage_mono (hm.circleIntegrable hr.le) (hf.circleIntegrable hr.le)
  rw [abs_of_pos hr]
  intro z hz
  have hb := hmaj z hz
  rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.mpr (hd z (sphere_subset_closedBall hz)).2),
    EReal.coe_le_coe_iff] at hb
  exact hb

theorem logPSH {n : ℕ} {D : Set (Cn n)} {g : Cn n → ℂ} (ho : IsOpen D)
    (hg : HolomorphicOn g D) :
    IsPlurisubharmonicOn D (fun z => ENNReal.log (ENNReal.ofReal ‖g z‖)) := by
  have hd := (holomorphicIff ho).mp hg
  refine ⟨ho, logPotential hd.continuousOn, ?_⟩
  intro a v _ L t _
  have hl : Differentiable ℂ L := by
    dsimp [L]
    fun_prop
  exact planeLog (ho.preimage hl.continuous).connectedComponentIn
    (hd.comp hl.differentiableOn (connectedComponentIn_subset (L ⁻¹' D) t))

end FourVolumes.AN05
