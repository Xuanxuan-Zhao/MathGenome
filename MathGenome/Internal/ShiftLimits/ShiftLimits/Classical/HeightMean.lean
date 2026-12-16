import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Classical.HeightMean
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZEnergyFoundation
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.TestFunction

noncomputable section

open MeasureTheory Set Filter Function
open scoped Topology ContDiff ENNReal Distributions

namespace ShiftLimits.Classical.HeightMean

open LocalUniformity.Eisenstein.ZEnergy (fiberAverage fiberAverage_ae norm_fiberAverage_le)

private theorem volume_le_heightVolume {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    volume.restrict (Ioo a b) ≤ ENNReal.ofReal (b ^ 3) • heightVolume a b := by
  unfold heightVolume
  have hb : 0 < b := ha.trans hab
  have hOne : (volume.restrict (Ioo a b)).withDensity (fun _ => 1) =
      volume.restrict (Ioo a b) := withDensity_one
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  nth_rw 1 [← hOne]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with h hh
  have hh0 : 0 < h := ha.trans hh.1
  change 1 ≤ ENNReal.ofReal (b ^ 3) * ENNReal.ofReal ((h ^ 3)⁻¹)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ 3), ← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : 0 < h ^ 3), one_mul]
  gcongr
  exact hh.2.le

private theorem heightVolume_le_volume {a b : ℝ} (ha : 0 < a) :
    heightVolume a b ≤ ENNReal.ofReal ((a ^ 3)⁻¹) • volume.restrict (Ioo a b) := by
  unfold heightVolume
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with h hh
  apply ENNReal.ofReal_le_ofReal
  have hh0 : 0 < h := ha.trans hh.1
  apply (inv_le_inv₀ (by positivity : 0 < h ^ 3) (by positivity : 0 < a ^ 3)).2
  gcongr
  exact hh.1.le

private theorem memLp_mean {X : Type} [MeasurableSpace X] (μ : Measure ℝ)
    (ν : Measure X) [SFinite μ] [IsProbabilityMeasure ν] {u : ℝ × X → ℂ}
    (hu : MemLp u 2 (μ.prod ν)) :
    ∃ m : Lp ℂ 2 μ, (m : ℝ → ℂ) =ᵐ[μ] mean ν u ∧ ‖m‖ ≤ ‖hu.toLp u‖ := by
  refine ⟨fiberAverage μ ν (hu.toLp u), ?_, norm_fiberAverage_le μ ν _⟩
  refine (fiberAverage_ae μ ν (hu.toLp u)).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (hu.coeFn_toLp)] with h hh
  exact integral_congr_ae hh

private theorem integral_mean_test {X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {a b : ℝ} {u : ℝ × X → ℂ}
    (hu : MemLp u 2 ((volume.restrict (Ioo a b)).prod ν))
    {ψ : ℝ → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    (∫ z, ψ z.1 • u z ∂((volume.restrict (Ioo a b)).prod ν)) =
      ∫ h in Ioo a b, ψ h • mean ν u h := by
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hs
  have hI : Integrable (fun z : ℝ × X => ψ z.1 • u z)
      ((volume.restrict (Ioo a b)).prod ν) := (hu.integrable (by norm_num)).bdd_smul C
    (hc.measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ (fun z => hC z.1))
  rw [integral_prod _ hI]
  simp only [mean, integral_smul]

private theorem exp_image_band {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp '' Ioo (Real.log a) (Real.log b) = Ioo a b := by
  ext h
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(Real.log_lt_iff_lt_exp ha).mp ht.1, (Real.lt_log_iff_exp_lt hb).mp ht.2⟩
  · intro hh
    have hh0 : 0 < h := ha.trans hh.1
    exact ⟨Real.log h, ⟨Real.log_lt_log ha hh.1, Real.log_lt_log hh0 hh.2⟩,
      Real.exp_log hh0⟩

private theorem exp_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → E} (hf : IntegrableOn f (Ioo a b)) :
    IntegrableOn (fun t => Real.exp t • f (Real.exp t)) (Ioo (Real.log a) (Real.log b)) := by
  refine (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn
    measurableSet_Ioo (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt)
    (Real.exp_monotone.monotoneOn _) f).mp ?_
  rwa [exp_image_band ha hb]

private theorem memLp_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) :
    MemLp (fun t => f (Real.exp t)) 2
      (volume.restrict (Ioo (Real.log a) (Real.log b))) := by
  have hI := exp_integrable ha hb (hf.integrable (by norm_num))
  have hS := exp_integrable ha hb
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf)
  have hmeas : AEStronglyMeasurable (fun t => f (Real.exp t))
      (volume.restrict (Ioo (Real.log a) (Real.log b))) := by
    have hInv : AEStronglyMeasurable (fun t => (Real.exp t)⁻¹)
        (volume.restrict (Ioo (Real.log a) (Real.log b))) :=
      Real.continuous_exp.measurable.inv.aestronglyMeasurable
    have hEq : (fun t => (Real.exp t)⁻¹ • (Real.exp t • f (Real.exp t))) =
        (fun t => f (Real.exp t)) := by
      funext t
      rw [smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero t), one_smul]
    rw [← hEq]
    exact hInv.smul hI.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hmeas).mpr
  have hB : IntegrableOn (fun t => (Real.exp t)⁻¹ • (Real.exp t • ‖f (Real.exp t)‖ ^ 2))
      (Ioo (Real.log a) (Real.log b)) := hS.bdd_smul a⁻¹
    (Real.continuous_exp.measurable.inv.aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem (μ := volume)
        (measurableSet_Ioo (a := Real.log a) (b := Real.log b))] with t ht
      change ‖(Real.exp t)⁻¹‖ ≤ a⁻¹
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (Real.exp t)⁻¹)]
      exact (inv_le_inv₀ (Real.exp_pos t) ha).2 ((Real.log_lt_iff_lt_exp ha).mp ht.1).le)
  simpa only [smul_smul, inv_mul_cancel₀ (Real.exp_ne_zero _), one_smul] using hB.integrable

private theorem integral_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (f : ℝ → ℂ) :
    (∫ h in Ioo a b, f h) =
      ∫ t in Ioo (Real.log a) (Real.log b), Real.exp t • f (Real.exp t) := by
  rw [← exp_image_band ha hb]
  exact integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioo
    (fun t _ => (Real.hasDerivAt_exp t).hasDerivWithinAt) (Real.exp_monotone.monotoneOn _) f

private theorem weakDerivative_exp {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {f g : ℝ → ℂ} (hw : weakDerivative a b f g) :
    weakDerivative (Real.log a) (Real.log b) (fun t => f (Real.exp t))
      (fun t => Real.exp t • g (Real.exp t)) := by
  intro φ ⟨hsmooth, hcompact, hsupp⟩
  let ψ : ℝ → ℝ := fun h => if 0 < h then φ (Real.log h) else 0
  have hK : IsCompact (Real.exp '' tsupport φ) := hcompact.image Real.continuous_exp
  have hψK : tsupport ψ ⊆ Real.exp '' tsupport φ := by
    apply closure_minimal _ hK.isClosed
    intro h hh
    have hne : ψ h ≠ 0 := hh
    have hp : 0 < h := by
      by_contra hn
      exact hne (ite_eq_right hn)
    have hφ : φ (Real.log h) ≠ 0 := by
      simpa only [ψ, ite_eq_left hp] using hne
    exact ⟨Real.log h, subset_closure hφ, Real.exp_log hp⟩
  have hψsmooth : ContDiff ℝ ∞ ψ := by
    apply contDiff_iff_contDiffAt.mpr
    intro h
    by_cases hp : 0 < h
    · apply (hsmooth.contDiffAt.comp h (Real.contDiffAt_log.mpr hp.ne')).congr_of_eventuallyEq
      filter_upwards [lt_mem_nhds hp] with x hx
      exact ite_eq_left hx
    · have hn : h ∉ Real.exp '' tsupport φ := by
        rintro ⟨t, _, rfl⟩
        exact hp (Real.exp_pos t)
      apply (contDiff_const (c := (0 : ℝ))).contDiffAt.congr_of_eventuallyEq
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hn] with x hx
      by_contra hn
      exact hx (hψK (subset_closure hn))
  have hψtest : heightTest (Ioo a b) ψ :=
    ⟨hψsmooth, hK.of_isClosed_subset (isClosed_tsupport ψ) hψK,
      hψK.trans ((image_mono hsupp).trans_eq (exp_image_band ha hb))⟩
  have hψd (h : ℝ) (hp : 0 < h) :
      deriv ψ h = deriv φ (Real.log h) * h⁻¹ := by
    have hD := (hsmooth.differentiable (by simp)).differentiableAt.hasDerivAt.comp h
      (Real.hasDerivAt_log hp.ne')
    apply HasDerivAt.deriv (hD.congr_of_eventuallyEq ?_)
    filter_upwards [lt_mem_nhds hp] with x hx
    exact ite_eq_left hx
  have hid := hw ψ hψtest
  rw [integral_exp ha hb (fun h => deriv ψ h • f h),
    integral_exp ha hb (fun h => ψ h • g h)] at hid
  have hl (t : ℝ) : Real.exp t • (deriv ψ (Real.exp t) • f (Real.exp t)) =
      deriv φ t • f (Real.exp t) := by
    simp only [hψd _ (Real.exp_pos t), Real.log_exp, smul_smul]
    rw [← mul_assoc, mul_right_comm, mul_inv_cancel₀ (Real.exp_ne_zero t), one_mul]
  have hr (t : ℝ) : Real.exp t • (ψ (Real.exp t) • g (Real.exp t)) =
      φ t • (Real.exp t • g (Real.exp t)) := by
    simp only [ψ, ite_eq_left (Real.exp_pos t), Real.log_exp, smul_smul, mul_comm]
  simpa only [hl, hr] using hid

private theorem weakDerivative_unique {a b : ℝ} {f g q : ℝ → ℂ}
    (hg : LocallyIntegrableOn g (Ioo a b)) (hq : LocallyIntegrableOn q (Ioo a b))
    (hfg : weakDerivative a b f g) (hfq : weakDerivative a b f q) :
    g =ᵐ[volume.restrict (Ioo a b)] q := by
  rw [← sub_ae_eq_zero]
  change ∀ᵐ x ∂volume.restrict (Ioo a b), (g - q) x = 0
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hg.sub hq) (fun φ hφ hcompact hsupp => ?_)
  have hgq := neg_injective ((hfg φ ⟨hφ, hcompact, hsupp⟩).symm.trans
    (hfq φ ⟨hφ, hcompact, hsupp⟩))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo a b) (fun x hx => ?_)]
  · let Ω : TopologicalSpace.Opens ℝ := ⟨Ioo a b, isOpen_Ioo⟩
    let test : 𝓓(Ω, ℝ) := ⟨φ, hφ, hcompact, hsupp⟩
    have hIg : IntegrableOn (fun x => φ x • g x) (Ioo a b) :=
      (test.integrable_smul hg).integrableOn
    have hIq : IntegrableOn (fun x => φ x • q x) (Ioo a b) :=
      (test.integrable_smul hq).integrableOn
    simp only [Pi.sub_apply, smul_sub]
    rw [integral_sub hIg hIq, hgq, sub_self]
  · have hzero : φ x = 0 := by
      by_contra hn
      exact hx (hsupp (subset_closure hn))
    rw [hzero, zero_smul]

theorem heightMean : Spec.heightMeanStatement := by
  intro X _ ν _ a b ha hab u g hu hg hw
  have hb := ha.trans hab
  let μ : Measure ℝ := volume.restrict (Ioo a b)
  have htransfer {v : ℝ × X → ℂ} (hv : MemLp v 2 ((heightVolume a b).prod ν)) :
      MemLp v 2 (μ.prod ν) := by
    apply hv.of_measure_le_smul ENNReal.ofReal_ne_top
    rw [← Measure.prod_smul_left]
    exact Measure.prod_mono (volume_le_heightVolume ha hab) le_rfl
  have hu' := htransfer hu
  have hg' := htransfer hg
  obtain ⟨mu, hmu, _⟩ := memLp_mean μ ν hu'
  obtain ⟨mg, hmg, _⟩ := memLp_mean μ ν hg'
  have hU := (Lp.memLp mu).ae_eq hmu
  have hG := (Lp.memLp mg).ae_eq hmg
  have hWeak : weakDerivative a b (mean ν u) (mean ν g) := by
    intro φ hφ
    rw [← integral_mean_test ν hu' (hφ.1.continuous_deriv (by simp)) hφ.2.1.deriv,
      ← integral_mean_test ν hg' hφ.1.continuous hφ.2.1]
    exact hw φ hφ
  have hExp : MemLp Real.exp ∞ (volume.restrict (Ioo (Real.log a) (Real.log b))) := by
    apply memLp_top_of_bound Real.continuous_exp.measurable.aestronglyMeasurable b
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos t)]
    exact ((Real.lt_log_iff_exp_lt hb).mp ht.2).le
  have hLogG := hExp.smul (r := 2) (memLp_exp ha hb hG)
  have hLogWeak := weakDerivative_exp ha hb hWeak
  refine ⟨hU.of_measure_le_smul ENNReal.ofReal_ne_top (heightVolume_le_volume ha),
    hG.of_measure_le_smul ENNReal.ofReal_ne_top (heightVolume_le_volume ha), hWeak,
    memLp_exp ha hb hU, hLogG, hLogWeak, ?_⟩
  intro q hq hwq
  have hGI : IntegrableOn (fun t => Real.exp t • mean ν g (Real.exp t))
      (Ioo (Real.log a) (Real.log b)) := hLogG.integrable (by norm_num)
  exact weakDerivative_unique hGI.locallyIntegrableOn hq hLogWeak hwq

theorem cuspHeightBand : Spec.cuspHeightBandStatement := by
  intro T a b hTa
  let i : Ioi T → ℝ := Subtype.val
  let ρ : ℝ → ℝ≥0∞ := fun h => ENNReal.ofReal ((h ^ 3)⁻¹)
  have hi : MeasurableEmbedding i := MeasurableEmbedding.subtype_coe measurableSet_Ioi
  have hmap : Measure.map i (Measure.comap i volume) = volume.restrict (Ioi T) :=
    map_comap_subtype_coe measurableSet_Ioi volume
  have hband : Ioo a b ∩ Ioi T = Ioo a b :=
    inter_eq_left.mpr (fun _ h => lt_of_le_of_lt hTa h.1)
  have hbase : Measure.map i ((Measure.comap i volume).restrict (i ⁻¹' Ioo a b)) =
      volume.restrict (Ioo a b) := by
    rw [← hi.restrict_map, hmap, Measure.restrict_restrict measurableSet_Ioo, hband]
  simp only [LocalUniformity.Eisenstein.ZEnergyCuspMeasureSpec.heightVolume, one_div]
  change Measure.map i
      (((Measure.comap i volume).withDensity (ρ ∘ i)).restrict (i ⁻¹' Ioo a b)) = _
  rw [restrict_withDensity (hi.measurable measurableSet_Ioo), heightVolume]
  ext s hs
  rw [hi.map_apply, withDensity_apply _ (hi.measurable hs), withDensity_apply _ hs]
  change (∫⁻ x in i ⁻¹' s, ρ (i x) ∂((Measure.comap i volume).restrict (i ⁻¹' Ioo a b))) =
    ∫⁻ x in s, ρ x ∂volume.restrict (Ioo a b)
  rw [← hi.lintegral_map ρ, ← hi.restrict_map, hbase]

attribute [local instance] LocalUniformity.Eisenstein.ZEnergySpec.torusBorel

theorem cuspHorizontalMean : Spec.cuspHorizontalMeanStatement := by
  intro H m T e u y
  simp [mean, LocalUniformity.Eisenstein.ZEnergySpec.horizontalMean,
    dite_eq_left (show T < y.val from y.property)]

end ShiftLimits.Classical.HeightMean
