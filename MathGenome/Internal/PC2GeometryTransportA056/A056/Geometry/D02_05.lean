import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.D02_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GGaugeBody
import MathGenome.Internal.PC2GeometryTransportA056.A056.Geometry.GBMSection
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_DVORETZKY

open scoped Pointwise
open Module
namespace A056.Geometry

theorem dvoretzky_sections : D02_05Spec.dvoretzky_sections := by
  obtain ⟨c, hc, hsec⟩ := JointAnalysis.AN08.dvoretzky.{0}
  refine ⟨c, hc, ?_⟩
  intro n hn K hK hs ε hε hsmall
  have h0 : 0 ∈ interior (K : Set (E n)) := by
    obtain ⟨x, hx⟩ := hK
    have hneg : -x ∈ (K : Set (E n)) :=
      Set.mem_neg.mp (hs ▸ (interior_subset hx) : x ∈ -(K : Set (E n)))
    have hm := K.convex.combo_interior_self_mem_interior hx hneg
      (a := (1 / 2 : ℝ)) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    rwa [smul_neg, add_neg_cancel] at hm
  obtain ⟨X, g, m, e, _, he⟩ := (gauge_norm_iff K h0).mpr hs
  let : FiniteDimensional ℝ X := e.symm.finiteDimensional
  have hdim : finrank ℝ X = n := e.finrank_eq.trans finrank_euclideanSpace_fin
  obtain ⟨V, hv, hd⟩ := hsec X hdim hn ε hε hsmall
  let : Nontrivial V := finrank_pos_iff.mp ((le_max_left 1 _).trans hv)
  obtain ⟨hw, _, Q, _, _, _, hQ, hin, hout⟩ := bm_section K e he V (1 + ε) hd
  exact ⟨V.map e.toLinearMap, hv.trans hw.ge, Q, hQ, hin, hout⟩

end A056.Geometry
