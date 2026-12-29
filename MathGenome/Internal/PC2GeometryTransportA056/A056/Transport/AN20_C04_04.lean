import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.AN20_C04_04
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWpLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWpNarrow
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPlanLimits
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCostLSC

open MeasureTheory Filter Topology
namespace A056.OT

theorem wpLowerSemicontinuity : Spec.wp_le_liminf := wp_le_liminf

theorem wpPlanStability : Spec.wpPlanStability := by
  intro X _ _ _ _ _ _ p hp μ ν a b hμ hν
  obtain ⟨o⟩ := ‹Nonempty X›
  have ha := (wpNarrow μ a o hμ).1
  have hb := (wpNarrow ν b o hν).1
  refine ⟨tightCouplings ha hb, ?_⟩
  intro q hq φ hφ π hπ
  have hm := couplingLimit ha hb q (fun n => (hq n).1) hφ hπ
  refine ⟨hm, le_antisymm ?_ (iInf₂_le π hm)⟩
  have hp₀ : 0 ≤ p := zero_le_one.trans hp
  have hc : LowerSemicontinuous (powerCost (X := X) p) :=
    (continuous_coe_real_ereal.comp
      ((continuous_fst.dist continuous_snd).rpow_const
        (p := p) fun _ => Or.inr hp₀)).lowerSemicontinuous
  refine (integral_le_liminf (b := 0) hπ hc
    (fun _ => EReal.coe_le_coe_iff.mpr (Real.rpow_nonneg dist_nonneg _))).trans ?_
  -- The metric on Pp has distance Wp. Joint continuity gives value convergence.
  have hu : Tendsto μ atTop (𝓝 a) := tendsto_iff_dist_tendsto_zero.mpr hμ
  have hv : Tendsto ν atTop (𝓝 b) := tendsto_iff_dist_tendsto_zero.mpr hν
  have hd : Tendsto (fun n => Wp (μ n) (ν n)) atTop (𝓝 (Wp a b)) := hu.dist hv
  have ht : Tendsto (fun n => planCost (powerCost p) (q n)) atTop
      (𝓝 (kantorovich (powerCost p) a.law b.law)) := by
    rw [← wp_rpow a b]
    refine (continuous_coe_real_ereal.continuousAt.tendsto.comp
      (hd.rpow_const (p := p) (Or.inr hp₀))).congr ?_
    intro n
    exact (wp_rpow (μ n) (ν n)).trans (hq n).2.symm
  exact (ht.comp hφ.tendsto_atTop).liminf_eq.le

end A056.OT
