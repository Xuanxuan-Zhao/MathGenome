import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BallFluxFubini
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C04_VARIATION
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Metric Set
open scoped RealInnerProductSpace ContDiff
namespace A056.BallFlux

private lemma layer {α : Type} [MeasurableSpace α] {m : Measure α} [SigmaFinite m]
    {d g : α → ℝ} (hd : Measurable d) (hg : Integrable g m)
    {φ : ℝ → ℝ} (hφ : Integrable φ) :
    Integrable (fun t => φ t * ∫ y in {z | d z < t}, g y ∂m) ∧
    (∫ y, (∫ t in Ioi (d y), φ t) * g y ∂m) =
      ∫ t, φ t * ∫ y in {z | d z < t}, g y ∂m := by
  let f := {z : ℝ × α | d z.2 < z.1}.indicator (fun z => φ z.1 * g z.2)
  have hf : Integrable f (volume.prod m) :=
    (hφ.mul_prod hg).indicator (measurableSet_lt (hd.comp measurable_snd) measurable_fst)
  have h₁ (t : ℝ) : (∫ y, f (t,y) ∂m) = φ t * ∫ y in {z | d z < t}, g y ∂m := by
    rw [← integral_const_mul, ← integral_indicator (measurableSet_lt hd measurable_const)]
    rfl
  have h₂ (y : α) : (∫ t, f (t,y)) = (∫ t in Ioi (d y), φ t) * g y := by
    rw [← integral_mul_const, ← integral_indicator measurableSet_Ioi]
    rfl
  rw [← funext h₁, ← funext h₂]
  exact ⟨hf.integral_prod_left, (integral_prod_symm f hf).symm.trans (integral_prod f hf)⟩

private lemma layer_local {α : Type} [MeasurableSpace α] {m : Measure α} [SigmaFinite m]
    {d g : α → ℝ} (hd : Measurable d) (hg : Integrable g m) :
    LocallyIntegrable (fun t => ∫ y in {z | d z < t}, g y ∂m) volume := by
  refine locallyIntegrable_iff.mpr fun K hK => ?_
  rw [← integrable_indicator_iff hK.measurableSet]
  have h := (layer hd hg ((integrableOn_const (C := (1 : ℝ))
    (μ := volume) hK.measure_lt_top.ne).integrable_indicator hK.measurableSet)).1
  apply h.congr
  filter_upwards with t
  by_cases ht : t ∈ K <;> simp [ht]

theorem flux_fubini : fubiniStatement := by
  intro n hn Ω s ho hs μ ν hν x hx X hX htest hsph hweight
  have := ho.locallyCompactSpace
  obtain ⟨hm,hu,D,_,he,_⟩ := hν
  have : IsLocallyFiniteMeasure μ := he.symm ▸ D.variation_radon.2.1
  let p := fun y : Ω => ⟪X y.val, ν y⟫
  let q := divergence X
  let w := fun y => ⟪X y, (dist y x)⁻¹ • (y - x)⟫
  have hp : Integrable p μ := by
    have hc : Continuous (fun y : Ω => X y.val) := hX.1.continuous.comp continuous_subtype_val
    have hk : HasCompactSupport (fun y : Ω => X y.val) := (BV.testOf ho hX).val.hasCompactSupport
    refine (hc.integrable_of_hasCompactSupport hk).norm.mono'
      (hc.aemeasurable.inner hm).aestronglyMeasurable ?_
    filter_upwards [hu] with y hy
    exact (norm_inner_le_norm _ _).trans (by rw [hy,mul_one])
  have hq : Integrable q ((euclideanVolume n).restrict s) := by
    apply (BV.divCont hX.1).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact hX.2.1.isCompact
    intro y hy
    exact Classical.byContradiction fun h => hy (BV.divZero h)
  have hw : Integrable w ((euclideanVolume n).restrict s) := by
    have hmeas : Measurable w := hX.1.continuous.measurable.inner
      ((measurable_id.dist measurable_const).inv.smul (measurable_id.sub measurable_const))
    refine (hX.1.continuous.integrable_of_hasCompactSupport hX.2.1).norm.mono'
      hmeas.aestronglyMeasurable ?_
    filter_upwards with y
    refine (norm_inner_le_norm _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg dist_nonneg, dist_eq_norm]
    exact inv_mul_le_one_of_le₀ le_rfl (norm_nonneg _)
  let a := fun t => ∫ y in {z : Ω | dist z.val x < t}, p y ∂μ
  let b := fun t => ∫ y in {z | dist z x < t}, q y ∂(euclideanVolume n).restrict s
  let c := fun t => ∫ y in s ∩ sphere x t, w y ∂H (↑(n-1) : ℝ)
  have hd : Measurable (fun z : Ω => dist z.val x) := measurable_subtype_coe.dist measurable_const
  have hd' : Measurable (fun z => dist z x) := measurable_id.dist measurable_const
  have ha : LocallyIntegrable a volume := layer_local hd hp
  have hb : LocallyIntegrable b volume := layer_local hd' hq
  have hc : Integrable c volume := hsph w hw
  have hz : ∀ᵐ t : ℝ, t ∈ Ioi (0 : ℝ) → a t - (b t - c t) = 0 := by
    apply isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((ha.sub (hb.sub hc.locallyIntegrable)).locallyIntegrableOn _)
    intro φ hφ hk hsupp
    have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hk
    obtain ⟨C,hC⟩ := (hk.isCompact_range hφ.continuous).exists_bound_of_continuousOn
      (continuous_id.continuousOn)
    have hwφ : IntegrableOn (fun y => φ (dist y x) * w y) s (euclideanVolume n) :=
      hw.bdd_mul (hφ.continuous.measurable.comp hd').aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => hC _ (mem_range_self _))
    have hcφ : Integrable (fun t => φ t * c t) :=
      hc.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hφ.continuous hk
    obtain ⟨haφ,ea⟩ := layer hd hp hi
    obtain ⟨hbφ,eb⟩ := layer hd' hq hi
    change (∫ t, φ t * (a t - (b t - c t))) = 0
    simp only [mul_sub, a, b, c]
    dsimp [c] at hcφ
    rw [integral_sub haφ (hbφ.sub' hcφ), integral_sub hbφ hcφ, sub_eq_zero,
      ← ea, ← eb, ← hweight w φ hwφ]
    exact htest φ hφ hk hsupp
  filter_upwards [hz] with r hr
  intro hr'
  have eq : a r = b r - c r := sub_eq_zero.mp (hr hr'.1)
  have eb : b r = ∫ y in s ∩ ball x r, divergence X y ∂euclideanVolume n := by
    change (∫ y in ball x r, q y ∂(euclideanVolume n).restrict s) = _
    rw [Measure.restrict_restrict measurableSet_ball, inter_comm]
  have ec : c r = ∫ y in s ∩ sphere x r, ⟪X y, r⁻¹ • (y - x)⟫ ∂H (↑(n-1) : ℝ) := by
    apply integral_congr_ae
    have hmem : ∀ᵐ y ∂(H (X := E n) (↑(n-1) : ℝ)).restrict (s ∩ sphere x r),
        y ∈ sphere x r :=
      ae_mono (Measure.restrict_mono inter_subset_right le_rfl)
        (ae_restrict_mem isClosed_sphere.measurableSet)
    filter_upwards [hmem] with y hy
    dsimp [w]
    rw [mem_sphere.mp hy]
  rw [eb,ec] at eq
  exact eq

end A056.BallFlux
