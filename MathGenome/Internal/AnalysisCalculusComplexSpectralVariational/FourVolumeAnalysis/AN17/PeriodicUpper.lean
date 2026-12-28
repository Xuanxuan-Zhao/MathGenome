import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.PeriodicUpper
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PeriodicEnergy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.C06_PERIODIC_AVERAGE

noncomputable section
open MeasureTheory Filter Set
open scoped unitInterval Topology
namespace FourVolumeAnalysis.AN17.PeriodicUpper
open PrimitiveSpace PeriodicEnergy

variable {a : ℝ → ℝ} {α β : ℝ} {ε : ℕ → ℝ}

theorem average {b : ℝ → ℝ} {M : ℝ} (hb : AEMeasurable b volume)
    (hp : Function.Periodic b 1) (hM : ∀ᵐ x ∂volume, |b x| ≤ M)
    (he : ∀ j, 0 < ε j) (ht : Tendsto ε atTop (𝓝 0))
    {g : I → ℝ} (hg : Integrable g) :
    Tendsto (fun j => ∫ x : I, b (x.val / ε j) * g x) atTop
      (𝓝 ((∫ y : I, b y) * ∫ x, g x)) := by
  let G := Function.extend ((↑) : I → ℝ) g (fun _ => 0)
  have hG (x : I) : G x = g x := Subtype.val_injective.extend_apply _ _ x
  have hi : IntegrableOn G (Icc 0 1) := by
    rw [integrableOn_iff_comap_subtypeVal measurableSet_Icc]
    change Integrable (fun x : I => G x)
    simpa only [hG] using hg
  have H := (periodicAverage b M hb.aestronglyMeasurable hM hp _ ordConnected_Icc
    bddBelow_Icc bddAbove_Icc G hi).comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall he⟩)
  have eq (f : ℝ → ℝ) := unitInterval.measurePreserving_coe.integral_comp
    (MeasurableEmbedding.subtype_coe measurableSet_Icc) f
  simp only [Function.comp_def,intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← eq, hG] at H
  exact H

theorem invBound (ha : assumptions a α β) :
    ∀ᵐ x ∂volume, |(a x)⁻¹| ≤ α⁻¹ := by
  filter_upwards [ha.2.2.2] with x hx
  rw [abs_of_pos (inv_pos.mpr (ha.2.2.1.trans_le hx.1))]
  exact inv_anti₀ ha.2.2.1 hx.1

theorem invLp (ha : assumptions a α β) {d : ℝ} (hd : 0 < d) :
    MemLp (fun x : I => (a (x.val / d))⁻¹) ⊤ volume := by
  apply memLp_top_of_bound (ha.1.comp_quasiMeasurePreserving (rescaling hd)).inv.aestronglyMeasurable α⁻¹
  simpa only [Real.norm_eq_abs] using! (rescaling hd).ae (invBound ha)

theorem mean_pos (ha : assumptions a α β) : 0 < reciprocalMean a := by
  have hβ : 0 < β := by
    obtain ⟨x,hx,hy⟩ := ha.2.2.2.exists
    exact ha.2.2.1.trans_le (hx.trans hy)
  have hi : Integrable (fun x : I => (a x)⁻¹) := by
    simpa using (invLp ha zero_lt_one).integrable (by simp)
  have h := integral_mono_ae (integrable_const β⁻¹) hi (by
    filter_upwards [inclusion.ae ha.2.2.2] with x hx
    exact inv_anti₀ (ha.2.2.1.trans_le hx.1) hx.2)
  simp only [integral_const,probReal_univ,one_smul] at h
  exact (inv_pos.mpr hβ).trans_le h

theorem normalized (ha : assumptions a α β) (he : ∀ j, 0 < ε j)
    (ht : Tendsto ε atTop (𝓝 0)) {g : I → ℝ} (hg : Integrable g) :
    Tendsto (fun j => ∫ x : I, harmonic a * ((a (x.val / ε j))⁻¹ * g x))
      atTop (𝓝 (∫ x, g x)) := by
  have h := (average (b := fun t => (a t)⁻¹) ha.1.inv (fun x => congrArg Inv.inv (ha.2.1 x))
    (invBound ha) he ht hg).const_mul (harmonic a)
  have hcancel : harmonic a * (∫ x : I, (a x)⁻¹) = 1 := inv_mul_cancel₀ (mean_pos ha).ne'
  rw [← mul_assoc,hcancel,one_mul] at h
  simpa only [integral_const_mul] using h

theorem fluxLp (ha : assumptions a α β) (v : X) {d : ℝ} (hd : 0 < d) :
    MemLp (flux a v d) 2 volume := by
  have h : MemLp ((fun x : I => (a (x.val / d))⁻¹) * ⇑v.val) 2 volume :=
    (invLp ha hd).mul (Lp.memLp v.val)
  exact h.const_mul (harmonic a)

theorem corrected (ha : assumptions a α β) (v : X) {d : ℝ} (hd : 0 < d) :
    ∃ w : X, ⇑w.val =ᵐ[volume] fun x => flux a v d x - correction a v d := by
  have h := fluxLp ha v hd
  have k := h.sub (memLp_const (correction a v d))
  refine ⟨⟨_,(PrimitiveSpace.space.1 (k.toLp _)).mpr ?_⟩,k.coeFn_toLp⟩
  rw [integral_congr_ae k.coeFn_toLp]
  change (∫ x, flux a v d x - correction a v d) = 0
  rw [integral_sub (h.integrable (by norm_num)) (integrable_const _)]
  simp [correction]

theorem pointwise (ha : assumptions a α β) (v : X) (he : ∀ j, 0 < ε j)
    (ht : Tendsto ε atTop (𝓝 0)) (w : ℕ → X)
    (hw : ∀ j, ⇑(w j).val =ᵐ[volume] fun x => flux a v (ε j) x - correction a v (ε j))
    (hm : Tendsto (fun j => correction a v (ε j)) atTop (𝓝 0)) (t : I) :
    Tendsto (fun j => primitive (w j) t) atTop (𝓝 (primitive v t)) := by
  have h := normalized ha he ht (((Lp.memLp v.val).integrable (by norm_num)).indicator
    (measurableSet_Iic (a := t)))
  rw [integral_indicator measurableSet_Iic] at h
  have k := h.sub (hm.const_mul (volume.real (Iic t)))
  rw [mul_zero,sub_zero] at k
  apply k.congr'
  filter_upwards with j
  rw [primitive, integral_congr_ae (ae_restrict_of_ae (hw j)),
    integral_sub ((fluxLp ha v (he j)).integrable (by norm_num)).integrableOn
      (integrable_const _).integrableOn, setIntegral_const, smul_eq_mul]
  congr 1
  rw [← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Iic t <;> simp [hx,flux,harmonic]

theorem coeffBound (ha : assumptions a α β) :
    ∀ᵐ x ∂volume, |a x| ≤ β := by
  filter_upwards [ha.2.2.2] with x hx
  rw [abs_of_pos (ha.2.2.1.trans_le hx.1)]
  exact hx.2

theorem expansion (ha : assumptions a α β) (v w : X) {d : ℝ} (hd : 0 < d)
    (hw : ⇑w.val =ᵐ[volume] fun x => flux a v d x - correction a v d) :
    quadratic a d w =
      harmonic a * (∫ x : I, harmonic a * ((a (x.val / d))⁻¹ * (v.val x)^2)) +
      (correction a v d)^2 * (∫ x : I, a (x.val / d)) := by
  let c := harmonic a
  let m := correction a v d
  have hi : Integrable (fun x : I => c * (c * ((a (x.val / d))⁻¹ * (v.val x)^2))) := by
    apply Integrable.const_mul
    apply Integrable.const_mul
    apply (Lp.memLp v.val).integrable_sq.bdd_mul (c := α⁻¹)
      (ha.1.comp_quasiMeasurePreserving (rescaling hd)).inv.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using! (rescaling hd).ae (invBound ha)
  have hj := ((Lp.memLp v.val).integrable (by norm_num)).const_mul (2 * c * m)
  have hk : Integrable (fun x : I => a (x.val / d)) := by
    apply MemLp.integrable (q := ⊤) le_top
    apply memLp_top_of_bound (ha.1.comp_quasiMeasurePreserving (rescaling hd)).aestronglyMeasurable β
    simpa only [Real.norm_eq_abs] using! (rescaling hd).ae (coeffBound ha)
  have zero := (PrimitiveSpace.space.1 v.val).mp v.property
  calc
    _ = ∫ x : I, (c * (c * ((a (x.val / d))⁻¹ * (v.val x)^2)) -
        (2 * c * m) * v.val x) + m^2 * a (x.val / d) := by
      apply integral_congr_ae
      filter_upwards [hw,(rescaling hd).ae ha.2.2.2] with x hx hb
      have hn : a (x.val / d) ≠ 0 := (ha.2.2.1.trans_le hb.1).ne'
      rw [hx]
      change a (x.val / d) * (c * ((a (x.val / d))⁻¹ * v.val x) - m)^2 = _
      field_simp
      ring
    _ = _ := by
      erw [integral_add (hi.sub hj) (hk.const_mul _), integral_sub hi hj,
        integral_const_mul,integral_const_mul (2 * c * m),zero,mul_zero,sub_zero,
        integral_const_mul (m^2)]

theorem energyLimit (ha : assumptions a α β) (v : X) (he : ∀ j, 0 < ε j)
    (ht : Tendsto ε atTop (𝓝 0)) (w : ℕ → X)
    (hw : ∀ j, ⇑(w j).val =ᵐ[volume] fun x => flux a v (ε j) x - correction a v (ε j))
    (hm : Tendsto (fun j => correction a v (ε j)) atTop (𝓝 0)) :
    Tendsto (fun j => quadratic a (ε j) (w j)) atTop
      (𝓝 (harmonic a * ∫ x : I, (v.val x)^2)) := by
  have main := (normalized ha he ht (Lp.memLp v.val).integrable_sq).const_mul (harmonic a)
  have rem := (hm.pow 2).mul (average ha.1 ha.2.1 (coeffBound ha) he ht (integrable_const (1 : ℝ)))
  simp only [mul_one,zero_pow (by decide : 2 ≠ 0),zero_mul] at rem
  have H := main.add rem
  rw [add_zero] at H
  exact H.congr' (Eventually.of_forall fun j => (expansion ha v (w j) (he j) (hw j)).symm)

theorem uniform_of_bounded (v : X) (w : ℕ → X) (R : ℝ) (hb : ∀ j, ‖w j‖ ≤ R)
    (hp : ∀ t, Tendsto (fun j => primitive (w j) t) atTop (𝓝 (primitive v t))) :
    TendstoUniformly (fun j => primitive (w j)) (primitive v) atTop := by
  suffices h : Tendsto (fun j => primitiveCLM (w j)) atTop (𝓝 (primitiveCLM v)) from
    ContinuousMap.tendsto_iff_tendstoUniformly.mp h
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨g,φ,hφ,hg⟩ := PrimitiveSpace.compactness (w ∘ ns) R (fun j => hb _)
  have idg : g = primitiveCLM v := by
    ext t
    exact tendsto_nhds_unique (hg.tendsto_at t) ((hp t).comp (hns.comp hφ.tendsto_atTop))
  rw [idg] at hg
  exact ⟨φ,ContinuousMap.tendsto_iff_tendstoUniformly.mpr hg⟩

theorem recovery : Spec.recovery := by
  intro a α β ha v ε he ht
  have hm : Tendsto (fun j => correction a v (ε j)) atTop (𝓝 0) := by
    have h := normalized ha he ht ((Lp.memLp v.val).integrable (by norm_num))
    rw [(PrimitiveSpace.space.1 v.val).mp v.property] at h
    exact h
  choose w hw using fun j => corrected ha v (he j)
  have hlim := energyLimit ha v he ht w hw hm
  obtain ⟨B,hB⟩ := hlim.bddAbove_range
  refine ⟨hm,w,hw,fun j => (PrimitiveSpace.space.2.2.2 (w j)).2,?_,hlim⟩
  apply uniform_of_bounded v w (Real.sqrt (B / α)) _ (pointwise ha v he ht w hw hm)
  intro j
  apply Real.le_sqrt_of_sq_le
  rw [le_div_iff₀ ha.2.2.1,mul_comm]
  exact (lower ha (he j) (w j)).trans (hB (mem_range_self j))

end FourVolumeAnalysis.AN17.PeriodicUpper
