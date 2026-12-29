import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D03_01
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntervalComparison
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDensityVersions
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTIntervalDensityBound
import Mathlib.Analysis.MeanInequalities

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal
namespace A056.Transport
open IntervalSpec Specs.A056.Transport.Distortion

private theorem twoHolder {N x y u v : ℝ} (hn : 1 < N)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    x ^ (1-1/N) * u ^ (1/N) + y ^ (1-1/N) * v ^ (1/N) ≤
    (x+y) ^ (1-1/N) * (u+v) ^ (1/N) := by
  have hN : 0 < N := by linarith
  have ha : 0 < 1-1/N := sub_pos.mpr ((div_lt_one hN).mpr hn)
  have hc : Real.HolderConjugate N (1-1/N)⁻¹ :=
    Real.holderConjugate_iff.mpr ⟨hn, by simp only [inv_inv, one_div]; ring⟩
  have l := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ
    (f := fun i : Bool => (if i then x else y) ^ (1-1/N))
    (g := fun i : Bool => (if i then u else v) ^ (1/N))
    hc.symm (by intro i _; cases i <;> simp <;> positivity)
    (by intro i _; cases i <;> simp <;> positivity)
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false,
    ← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hu, ← Real.rpow_mul hv,
    mul_inv_cancel₀ ha.ne', one_div_mul_cancel hN.ne', Real.rpow_one, show 1 / (1-1/N)⁻¹ = 1-1/N by simp] at l
  simpa only [one_div] using l

private theorem expandPower {N z d x r : ℝ} (hn : 1 < N) (hz : 0 < z)
    (hd : 0 < d) (hx : 0 < x) (hr : r⁻¹ = x ^ (N-1) / z * d) :
    r ^ (-(1/N)) = x ^ (1-1/N) * d ^ (1/N) / z ^ (1/N) := by
  have hN : 0 < N := by linarith
  rw [Real.rpow_neg_eq_inv_rpow, hr, Real.mul_rpow (by positivity) hd.le,
    Real.div_rpow (by positivity) hz.le, ← Real.rpow_mul hx.le,
    show (N-1)*(1/N) = 1-1/N by field_simp]
  ring

private theorem scalarBound {N K t r z x y c u v d R S T : ℝ} (hn : 1 < N)
    (ht : 0 < t) (ht' : t < 1) (hz : 0 < z) (hx : 0 < x) (hy : 0 < y)
    (hc : 0 < c) (hu : 0 < u) (hv : 0 < v) (hd : 0 < d)
    (hR : R⁻¹ = x ^ (N-1) / z * u) (hS : S⁻¹ = y ^ (N-1) / z * v)
    (hT : T⁻¹ = c ^ (N-1) / z * d)
    (hs : 0 ≤ sigma (K/(N-1)) (1-t) r) (hs' : 0 ≤ sigma (K/(N-1)) t r)
    (hcomp : sigma (K/(N-1)) (1-t) r * x + sigma (K/(N-1)) t r * y ≤ c)
    (he : d = (1-t)*u + t*v) :
    tau K N (1-t) r * R ^ (-(1/N)) + tau K N t r * S ^ (-(1/N)) ≤ T ^ (-(1/N)) := by
  have hN : 0 < N := by linarith
  have ha : 0 < 1-1/N := sub_pos.mpr ((div_lt_one hN).mpr hn)
  have ht0 := sub_pos.mpr ht'
  have l := twoHolder hn (mul_nonneg hs hx.le) (mul_nonneg hs' hy.le)
    (mul_nonneg ht0.le hu.le) (mul_nonneg ht.le hv.le)
  rw [← he] at l
  have b := l.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (by positivity) hcomp ha.le) (Real.rpow_nonneg hd.le _))
  rw [Real.mul_rpow hs hx.le, Real.mul_rpow hs' hy.le, Real.mul_rpow ht0.le hu.le,
    Real.mul_rpow ht.le hv.le] at b
  unfold tau
  rw [expandPower hn hz hu hx hR, expandPower hn hz hv hy hS, expandPower hn hz hd hc hT]
  convert div_le_div_of_nonneg_right b (Real.rpow_nonneg hz.le (1/N)) using 1
  ring

private theorem sigmaNonneg {κ r t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (hr : 0 ≤ r) (hd : 0 < κ → r < Real.pi / Real.sqrt κ) :
    0 ≤ sigma κ t r := by
  unfold sigma
  split
  · exact ht.le
  next h =>
    have hp := hr.lt_of_ne (Ne.symm h)
    exact (div_pos (Distortion.s_pos (mul_pos ht hp)
      (fun hk => (mul_le_of_le_one_left hr ht').trans_lt (hd hk)))
      (Distortion.s_pos hp hd)).le

variable {a b : ℝ}

private instance lawProb (μ : Laws a b) : IsProbabilityMeasure (intervalLaw μ.law.toMeasure) :=
  (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

private theorem jac {w : ℝ → ℝ}
    (hw : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict (Icc a b)))
    (hp : ∀ x ∈ Ioo a b, 0 < w x)
    (he : volume.restrict (Icc a b) ≪
      (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (w x)))
    {μ : Laws a b} {ρ : ℝ → ℝ≥0∞}
    (hρ : HasDensity ((volume.restrict (Icc a b)).withDensity
      (fun x => ENNReal.ofReal (w x))) μ ρ) :
    ∀ᵐ u ∂uniform01, Jacobian w μ ρ u := by
  let f := fun x => ENNReal.ofReal (w x)
  let p := (Icc a b).indicator (f * ρ)
  have hm : AEMeasurable ρ (volume.restrict (Icc a b)) := hρ.1.mono_ac he
  have pm : AEMeasurable p volume :=
    (aemeasurable_indicator_iff measurableSet_Icc).mpr (hw.mul hm)
  have pe : volume.withDensity p = intervalLaw μ.law.toMeasure := by
    unfold p
    rw [withDensity_indicator measurableSet_Icc, withDensity_mul₀ hw hm]
    exact hρ.2
  have hi : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have ac : intervalLaw μ.law.toMeasure ≪ volume.restrict (Icc a b) := by
    rw [← hρ.2]
    exact (withDensity_absolutelyContinuous _ _).trans (withDensity_absolutelyContinuous _ _)
  have mq : uniform01.map (Q μ) = intervalLaw μ.law.toMeasure := map_quantile _
  have qm : Measurable (Q μ) := measurable_quantile _
  have qi : ∀ᵐ u ∂uniform01, Q μ u ∈ Ioo a b := by
    apply ae_of_ae_map qm.aemeasurable
    rw [mq]
    exact ac.ae_le hi
  filter_upwards [qi, OT.density_map_bounds hρ.1 hρ.2 qm.aemeasurable mq,
    quantile_derivative _ p pm pe] with u hu hpos hd
  have eq : (p (Q μ u)).toReal * deriv (Q μ) u = 1 := hd.2
  simp only [p, indicator_of_mem (Ioo_subset_Icc_self hu), Pi.mul_apply, f,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp _ hu).le] at eq
  have rp := ENNReal.toReal_pos hpos.1.ne' hpos.2.ne
  refine ⟨hu, hpos.1, hpos.2, hd.1, ?_, hp _ hu, ?_⟩
  · exact pos_of_mul_pos_right (eq.symm ▸ zero_lt_one : 0 < w (Q μ u) *
      (ρ (Q μ u)).toReal * deriv (Q μ) u) (mul_pos (hp _ hu) rp).le
  · apply inv_eq_of_mul_eq_one_right
    rwa [← mul_assoc, mul_comm (ρ (Q μ u)).toReal]

private theorem integratePower {m : Measure ℝ} [IsProbabilityMeasure m]
    {μ : Laws a b} {ρ : ℝ → ℝ≥0∞} {N : ℝ} (hn : 1 < N) (hρ : HasDensity m μ ρ) :
    (∫⁻ u, ENNReal.ofReal ((ρ (Q μ u)).toReal ^ (-(1/N))) ∂uniform01) =
      (∫⁻ x, ENNReal.ofReal ((ρ x).toReal ^ (1-1/N)) ∂m) ∧
    (∫⁻ x, ENNReal.ofReal ((ρ x).toReal ^ (1-1/N)) ∂m) < ∞ := by
  have hN : 0 < N := by linarith
  have ha : 0 < 1-1/N := sub_pos.mpr ((div_lt_one hN).mpr hn)
  have mq : uniform01.map (Q μ) = intervalLaw μ.law.toMeasure := map_quantile _
  constructor
  · let F := fun x => ENNReal.ofReal ((ρ x).toReal ^ (-(1/N)))
    have hm : AEMeasurable F (uniform01.map (Q μ)) := by
      rw [mq, ← hρ.2]
      exact ((hρ.1.ennreal_toReal.pow aemeasurable_const).ennreal_ofReal).mono_ac
        (withDensity_absolutelyContinuous _ _)
    rw [← lintegral_map' hm (measurable_quantile _).aemeasurable, mq,
      OT.density_lintegral hρ.1 hρ.2]
    apply lintegral_congr_ae
    filter_upwards [(OT.density_bounds hρ.1 hρ.2).1] with x hx
    unfold F
    rw [sub_eq_add_neg, Real.rpow_add' ENNReal.toReal_nonneg
      (show 1 + -(1/N) ≠ 0 from ha.ne'), Real.rpow_one,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  · have mass : (∫⁻ x, ρ x ∂m) = 1 := by
      simpa using (OT.density_lintegral hρ.1 hρ.2 (fun _ => 1)).symm
    refine lt_of_le_of_lt (b := ∫⁻ x, (1 + ρ x) ∂m) (lintegral_mono fun x => ?_) ?_
    · rcases le_total (ρ x).toReal 1 with h|h
      · exact le_trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_one
          ENNReal.toReal_nonneg h ha.le)) (by simp)
      · exact le_trans (ENNReal.ofReal_le_ofReal (Real.rpow_le_self_of_one_le h
          (sub_le_self _ (by positivity)))) (ENNReal.ofReal_toReal_le.trans le_add_self)
    · rw [lintegral_add_left measurable_const, mass]
      simp

private theorem ac_interval {μ : Laws a b} (hac : intervalLaw μ.law.toMeasure ≪ volume) :
    intervalLaw μ.law.toMeasure ≪ volume.restrict (Icc a b) := by
  have hi : ∀ᵐ x ∂intervalLaw μ.law.toMeasure, x ∈ Icc a b := by
    unfold intervalLaw
    apply (ae_map_iff (p := fun x => x ∈ Icc a b) measurable_subtype_coe.aemeasurable measurableSet_Icc).mpr
    exact Eventually.of_forall fun x => x.property
  simpa only [Measure.restrict_eq_self_of_ae_mem hi] using hac.restrict (Icc a b)

private theorem interp_deriv {μ ν : Laws a b} {γ : ↥(Icc (0 : ℝ) 1) → Laws a b}
    (hab : a ≤ b) (hg : Geodesic μ ν γ) (t : ↥(Icc (0 : ℝ) 1))
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    (hμ : DifferentiableAt ℝ (Q μ) u) (hν : DifferentiableAt ℝ (Q ν) u) :
    Q (γ t) u = (1-t.val)*Q μ u + t.val*Q ν u ∧
    deriv (Q (γ t)) u = (1-t.val)*deriv (Q μ) u + t.val*deriv (Q ν) u := by
  obtain ⟨δ, _, uniq, _, interp⟩ := (intervalGeodesic a b hab).2.2.2 μ ν
  rw [uniq γ hg]
  refine ⟨(interp t).2 u hu, ?_⟩
  apply HasDerivAt.deriv
  apply ((hμ.hasDerivAt.const_mul (1-t.val)).add (hν.hasDerivAt.const_mul t.val)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv using (interp t).2 v hv

theorem intervalDensityBound : IntervalSpec.intervalDensityBound := by
  intro a b K N h hab hn hd hc hnn hp hdiff hode m w
  have fc : ContinuousOn (fun x => h x ^ (N-1)) (Icc a b) :=
    hc.rpow_const fun _ _ => Or.inr (sub_nonneg.mpr hn.le)
  have fi : Integrable (fun x => h x ^ (N-1)) (volume.restrict (Icc a b)) := fc.integrableOn_Icc
  have hi : ∀ᵐ x ∂volume.restrict (Icc a b), x ∈ Ioo a b := by
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  have hz : 0 < ∫ x in Icc a b, h x ^ (N-1) := by
    apply (setIntegral_pos_iff_support_of_nonneg_ae _ fi).2
    · have hv : 0 < volume (Ioo a b) := by
        rw [Real.volume_Ioo, ENNReal.ofReal_pos]
        exact sub_pos.mpr hab
      exact hv.trans_le (measure_mono fun x hx =>
        ⟨(Real.rpow_pos_of_pos (hp x hx) (N-1)).ne', Ioo_subset_Icc_self hx⟩)
    · filter_upwards [hi] with x hx
      exact (Real.rpow_pos_of_pos (hp x hx) _).le
  have wp (x) (hx : x ∈ Ioo a b) : 0 < w x := div_pos (Real.rpow_pos_of_pos (hp x hx) _) hz
  have wm : AEMeasurable (fun x => ENNReal.ofReal (w x)) (volume.restrict (Icc a b)) :=
    (fi.aemeasurable.div_const _).ennreal_ofReal
  have mp : IsProbabilityMeasure m :=
    Distortion.modelMeasure_probability a b N h hab hn hc hnn hp
  have ma : m ≪ volume.restrict (Icc a b) := withDensity_absolutelyContinuous _ _
  have am : volume.restrict (Icc a b) ≪ m := by
    apply Measure.ae_le_iff_absolutelyContinuous.mp
    intro s hs
    have e := (OT.density_ae wm rfl (fun x => x ∈ s)).mp hs
    filter_upwards [hi, e] with x hx he
    exact he (ENNReal.ofReal_pos.mpr (wp _ hx))
  refine ⟨fi, hz, mp, ma, am, ?_⟩
  intro μ ν γ hg ρ₀ ρ₁ h₀ h₁ t
  have ac {δ : Laws a b} {r} (hr : HasDensity m δ r) :
      intervalLaw δ.law.toMeasure ≪ volume := by
    rw [← hr.2]
    exact (withDensity_absolutelyContinuous _ _).trans (ma.trans Measure.absolutelyContinuous_restrict)
  obtain ⟨p, _, pe⟩ := (compactIntervalQuantiles.2 hab.le μ ν γ hg (ac h₀) (ac h₁) t).1
  constructor
  · have at' : intervalLaw (γ t).law.toMeasure ≪ volume := by
      rw [← pe]
      exact withDensity_absolutelyContinuous _ _
    obtain ⟨r, rm, re, _⟩ := OT.density_exists ((ac_interval at').trans am)
    exact ⟨r, rm, rm.aemeasurable, re⟩
  intro ht ht' ρ hρ L R
  have point : ∀ᵐ u ∂uniform01, Jacobian w μ ρ₀ u ∧ Jacobian w ν ρ₁ u ∧
      Jacobian w (γ t) ρ u ∧ R u ≤ L u := by
    have um : ∀ᵐ u ∂uniform01, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
    filter_upwards [um, jac wm wp am h₀, jac wm wp am h₁, jac wm wp am hρ] with u hu j k l
    refine ⟨j, k, l, ?_⟩
    obtain ⟨he, de⟩ := interp_deriv hab.le hg t hu j.2.2.2.1 k.2.2.2.1
    have sep := Distortion.interior_separation hd k.1 j.1
    have comp := Distortion.interval_comparison hd hdiff hode j.1 k.1 t.property
    rw [abs_sub_comm, ← he] at comp
    exact scalarBound hn ht ht' hz (hp _ j.1) (hp _ k.1) (hp _ l.1)
      j.2.2.2.2.1 k.2.2.2.2.1 l.2.2.2.2.1
      j.2.2.2.2.2.2 k.2.2.2.2.2.2 l.2.2.2.2.2.2
      (sigmaNonneg (sub_pos.mpr ht') (sub_le_self _ ht.le) (abs_nonneg _) sep)
      (sigmaNonneg ht ht'.le (abs_nonneg _) sep) comp de
  exact ⟨point, lintegral_mono_ae (point.mono fun _ hu => ENNReal.ofReal_le_ofReal hu.2.2.2),
    integratePower hn hρ⟩

end A056.Transport
