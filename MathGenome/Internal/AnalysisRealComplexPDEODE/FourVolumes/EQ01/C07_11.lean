import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C07_11
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_01
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartV.GalerkinCea

namespace FourVolumes.EQ01.C07_11
open FourVolumes.EQ01.Forms ExpandedFA.PartV.GalerkinCea Filter Topology
universe u v w

theorem galerkin : Spec.Galerkin.{u,v,w} := by
  intro 𝕜 V _ _ _ _ a α M hα hc hb f
  obtain ⟨x, hx, _, hu⟩ := C07_01.lax_milgram 𝕜 V a α hα hc f
  have bound (s t : V) : ‖testFirst a s t‖ ≤ M * ‖s‖ * ‖t‖ := by
    rw [testFirst_apply, mul_right_comm]
    exact hb t s
  refine ⟨x, hx, hu, ?_, ?_⟩
  · intro K hK
    obtain ⟨z, hz, _, huniq⟩ :=
      galerkin_solvability 𝕜 V (testFirst a) α ⟨hα, hc⟩ f K hK
    refine ⟨⟨z, hz, huniq⟩, ?_⟩
    intro y hy
    exact cea_quasi_optimality 𝕜 V (testFirst a) M α bound ⟨hα, hc⟩ f K hK x y
      ((equation_iff a x f).mp hx) hy
  · intro ι K hK z hz
    have criterion (l : Filter ι) : Tendsto (fun i => (z i : V)) l (𝓝 x) ↔
        Tendsto (fun i => Metric.infDist x (K i : Set V)) l (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      constructor
      · intro h
        refine squeeze_zero (fun _ => Metric.infDist_nonneg) ?_ h
        intro i
        rw [dist_comm]
        exact Metric.infDist_le_dist_of_mem (z i).property
      · intro h
        have hlim : Tendsto (fun i => M / α * Metric.infDist x (K i : Set V)) l (𝓝 0) := by
          simpa only [mul_zero] using h.const_mul (M / α)
        refine squeeze_zero (fun _ => dist_nonneg) ?_ hlim
        intro i
        rw [dist_comm, dist_eq_norm]
        exact (cea_quasi_optimality 𝕜 V (testFirst a) M α bound ⟨hα, hc⟩ f
          (K i) (hK i) x (z i) ((equation_iff a x f).mp hx) (hz i)).2
    refine ⟨criterion, ?_⟩
    intro _ hmono hd
    apply (criterion atTop).mpr
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp (hd x) ε hε
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    filter_upwards [eventually_ge_atTop i] with j hij
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    exact lt_of_le_of_lt (Metric.infDist_le_dist_of_mem (hmono hij hi)) hxy

end FourVolumes.EQ01.C07_11
