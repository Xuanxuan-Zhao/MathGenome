import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTWpLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTValueLSC
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum

open MeasureTheory Filter Topology
namespace A056.OT

theorem wp_le_liminf : Spec.wp_le_liminf := by
  intro X _ _ _ _ _ _ p hp μ ν a b hμ hν
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hc : LowerSemicontinuous (powerCost (X := X) p) :=
    (continuous_coe_real_ereal.comp
      ((continuous_fst.dist continuous_snd).rpow_const
        (p := p) fun _ => Or.inr hp'.le)).lowerSemicontinuous
  have hK := kantorovich_le_liminf (r := 0) hμ hν hc
    (fun _ => EReal.coe_le_coe_iff.mpr (Real.rpow_nonneg dist_nonneg _))
  -- Test strict lower bounds, so no boundedness of the sequence is needed.
  apply (le_liminf_iff).mpr
  intro y hy
  obtain ⟨r, hyr, hr⟩ := EReal.exists_between_coe_real hy
  rcases lt_or_ge r 0 with hneg | hpos
  · exact Eventually.of_forall fun n => hyr.trans (EReal.coe_lt_coe_iff.mpr
      (hneg.trans_le (wp_nonneg (μ n) (ν n))))
  have hrK : ((r ^ p : ℝ) : EReal) < kantorovich (powerCost p) a.law b.law := by
    rw [← wp_rpow a b]
    exact EReal.coe_lt_coe_iff.mpr
      (Real.rpow_lt_rpow hpos (EReal.coe_lt_coe_iff.mp hr) hp')
  filter_upwards [eventually_lt_of_lt_liminf (hrK.trans_le hK)] with n hn
  rw [← wp_rpow (μ n) (ν n)] at hn
  exact hyr.trans (EReal.coe_lt_coe_iff.mpr
    ((Real.rpow_lt_rpow_iff hpos (wp_nonneg (μ n) (ν n)) hp').mp
      (EReal.coe_lt_coe_iff.mp hn)))

end A056.OT
