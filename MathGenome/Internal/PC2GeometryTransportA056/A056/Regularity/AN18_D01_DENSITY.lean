import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_DENSITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.UpperDensityLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.RectifiableVarifoldTangent
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter Metric Set Topology
open scoped ENNReal
namespace A056.Varifold
open DensityLimitSpec
open private correctedLimit estimate corr from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.UpperDensityLimit

theorem density_center : SupportDensitySpec.center := upperSemicontinuousAt_theta
theorem density_weak : SupportDensitySpec.weak := theta_limsup_le

private lemma interior_lower {N m : ℕ} {U : Set (E N)} {V : Varifold U m}
    {x : E N} {R A r : ℝ} (hb : bound V x R none A)
    (hd : 1 ≤ V.theta x) (hr : r ∈ Ioo 0 R) :
    ENNReal.ofReal (Real.exp (-(A*r))) * ω m * ENNReal.ofReal r ^ m ≤ V.ballMass x r := by
  have h := hd.trans ((correctedLimit hb).2 r hr)
  have ho : ω m ≠ 0 := (measure_ball_pos volume (0 : E m) one_pos).ne'
  have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
  unfold estimate at h
  rw [ENNReal.le_div_iff_mul_le (.inl ho) (.inl hw), one_mul] at h
  change ω m ≤ ENNReal.ofReal (Real.exp (A*r) * (V.massRatio x r).toReal) at h
  have he := mul_le_mul_right h (ENNReal.ofReal (Real.exp (-(A*r))))
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
    neg_add_cancel, Real.exp_zero, one_mul] at he
  have hg := he.trans ENNReal.ofReal_toReal_le
  exact (ENNReal.le_div_iff_mul_le
    (.inl (pow_ne_zero m (ENNReal.ofReal_pos.mpr hr.1).ne'))
    (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mp hg

theorem one_le_theta_of_mem_support : SupportDensitySpec.support := by
  rintro N m U V ⟨M,θ,T,h,hint⟩ x hx R q A hb
  have ac : V.weight ≪ surfaceMeasure U m M := by
    rw [h.weight_eq]
    exact withDensity_absolutelyContinuous _ _
  have ha : ∀ᵐ y ∂V.weight, 1 ≤ V.theta y.val := by
    filter_upwards [VarifoldTheory.tangent hb.1.1 h, ac.ae_le hint,
      ac.ae_le h.1.2.2.2.2.2.2.1] with y hy hk hp
    obtain ⟨k,hk⟩ := hk
    have hd : V.theta y.val = ENNReal.ofReal (θ y) :=
      (show Tendsto (densityRatio m V.ambientWeight y.val) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (θ y))) from hy.1).limUnder_eq
    rw [hd, ENNReal.one_le_ofReal, hk]
    rw [hk] at hp
    have hk' : 0 < k := by exact_mod_cast hp
    exact_mod_cast (show 1 ≤ k from hk')
  by_contra! hlt
  have hu := (upperSemicontinuousAt_iff.mp
    (density_center V x.val R q A hb)) 1 hlt
  have he : ∀ᶠ y : U in 𝓝 x, V.theta y.val < 1 :=
    (continuous_subtype_val.tendsto x).eventually hu
  have hpos := (Measure.mem_support_iff_forall (μ := V.weight) x).mp hx
    {y : U | V.theta y.val < 1} he
  exact hpos.ne' (measure_mono_null (fun y hy => not_le.mpr hy) (ae_iff.mp ha))

theorem ballMass_lower_of_integral :
    SupportDensitySpec.ballLower := by
  intro N m U V hm hi x hx t A ht hu lam hl H hH μ hmeas hle
  have hc : Continuous (fun r : ℝ =>
      ENNReal.ofReal (Real.exp (-(A*r))) * ω m * ENNReal.ofReal r ^ m) := by
    rw [continuous_iff_continuousAt]
    intro r
    have hw : ω m ≠ ∞ := measure_ball_lt_top.ne
    exact ENNReal.Tendsto.mul
      (ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal
        ((show Continuous (fun s : ℝ => Real.exp (-(A*s))) by fun_prop).tendsto r)) (.inr hw))
      (.inr (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.Tendsto.pow (ENNReal.tendsto_ofReal tendsto_id))
      (.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw))
  apply le_of_tendsto (hc.continuousWithinAt (s := Iio t) (x := t)).tendsto
  filter_upwards [Ioo_mem_nhdsLT ht] with r hr
  obtain ⟨R,hrR,hRt⟩ := exists_between hr.2
  have hsub : {z : U | ‖z.val-x.val‖ < R} ⊆ {z : U | ‖z.val-x.val‖ < t} :=
    fun _ hz => lt_trans hz hRt
  have he := Measure.restrict_mono hsub (le_refl V.weight)
  have hb : bound V x.val R none A :=
    ⟨⟨hm,x.property,hr.1.trans hrR,(closedBall_subset_ball hRt).trans hu⟩,lam,H,hl,
      fun W s hms hsr hw => hH W s hms (hsr.trans hsub) hw,
      hmeas.mono_measure he, ae_mono he hle⟩
  exact (interior_lower hb (one_le_theta_of_mem_support V hi x hx R none A hb) ⟨hr.1,hrR⟩).trans
    (measure_mono (ball_subset_ball hr.2.le))

end A056.Varifold
