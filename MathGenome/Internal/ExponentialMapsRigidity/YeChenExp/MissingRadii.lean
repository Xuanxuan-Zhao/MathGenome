import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MissingRadii
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MeasureLimit
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.MeanValueConverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open MeasureTheory Set Metric D12Complex Filter
open scoped ENNReal Interval Topology

namespace YeChenExp

open Specs.YeChenExp.MissingRadii (radialDistances_type diskGreenPotential_type
  radial_probability_lift_type missing_radii_potential_type)

abbrev radialDistances : radialDistances_type := Specs.YeChenExp.MissingRadii.radialDistances
abbrev diskGreenPotential : diskGreenPotential_type :=
  Specs.YeChenExp.MissingRadii.diskGreenPotential

theorem radial_probability_lift : radial_probability_lift_type := by
  intro p C hC hpos
  let J := radialDistances p C
  change 0 < volume J at hpos
  have hJ : IsCompact J := hC.image (by fun_prop)
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
  let μ : Measure ℝ := (volume J)⁻¹ • volume.restrict J
  let ν₀ : Measure J := μ.comap Subtype.val
  have hemb : MeasurableEmbedding (Subtype.val : J → ℝ) :=
    MeasurableEmbedding.subtype_coe hJ.measurableSet
  have hν : Measure.map Subtype.val ν₀ = μ := by
    ext s hs
    rw [hemb.map_apply, Measure.comap_apply _ hemb.injective hemb.measurableSet_image'
      _ (hemb.measurable hs)]
    rw [Subtype.image_preimage_coe, inter_comm J s]
    simp [μ, Measure.restrict_apply hs, Measure.restrict_apply (hs.inter hJ.measurableSet),
      inter_assoc]
  have : IsProbabilityMeasure ν₀ := ⟨by
    have h := congrArg (fun m : Measure ℝ => m univ) hν
    rw [hemb.map_apply, preimage_univ] at h
    rw [h]
    simp [μ, ENNReal.inv_mul_cancel hpos.ne' hJ.measure_ne_top]⟩
  let f : C → J := fun w => ⟨‖(w : ℂ) - p‖, mem_image_of_mem _ w.property⟩
  have hf : Continuous f := Continuous.subtype_mk (by fun_prop) _
  have hsurj : Function.Surjective f := by
    intro t
    obtain ⟨w, hw, hwt⟩ := t.property
    exact ⟨⟨w, hw⟩, Subtype.ext hwt⟩
  obtain ⟨σ, hσ⟩ := probability_lift f hf hsurj (ν₀.toProbabilityMeasure)
  refine ⟨σ, ?_⟩
  change Measure.map (Subtype.val ∘ f) (σ : Measure C) = μ
  rw [← Measure.map_map hemb.measurable hf.measurable, ← ProbabilityMeasure.toMeasure_map,
    hσ]
  exact hν

private def diskCoordinate (p : ℂ) (ρ : ℝ) (z : ℂ) : ℂ := (z - p) / (ρ : ℂ)

private def diskKernel (p : ℂ) (ρ : ℝ) (z w : ℂ) : ℝ :=
  let Z := diskCoordinate p ρ z
  let A := diskCoordinate p ρ w
  Neg.neg (Real.log ‖(Z - A) / (1 - star A * Z)‖)

private lemma norm_diskCoordinate (p z : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ‖diskCoordinate p ρ z‖ = ‖z - p‖ / ρ := by
  simp [diskCoordinate, Complex.norm_real, abs_of_pos hρ]

private lemma norm_diskCoordinate_lt {p z : ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hz : z ∈ disk p ρ) :
    ‖diskCoordinate p ρ z‖ < 1 := by
  rw [norm_diskCoordinate p z hρ, div_lt_one hρ]
  simpa only [dist_eq_norm] using (mem_ball.mp hz)

private lemma diskKernel_eq {p z w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : z ∈ disk p ρ) (hw : w ∈ disk p ρ) :
    diskKernel p ρ z w = planeGreen (disk p ρ) w z :=
  (planeGreen_disk hρ hw hz).symm

open private norm_difference_identity
  from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch06.DiskAutomorphisms

private lemma diskKernel_zero {p z w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : z ∈ sphere p ρ) :
    diskKernel p ρ z w = 0 := by
  have hZ : ‖diskCoordinate p ρ z‖ = 1 := by
    rw [norm_diskCoordinate p z hρ, ← dist_eq_norm, mem_sphere.mp hz, div_self hρ.ne']
  have h := norm_difference_identity (diskCoordinate p ρ w) (diskCoordinate p ρ z)
  rw [hZ] at h
  have he : ‖diskCoordinate p ρ z - diskCoordinate p ρ w‖ =
      ‖1 - star (diskCoordinate p ρ w) * diskCoordinate p ρ z‖ := by
    nlinarith [norm_nonneg (diskCoordinate p ρ z - diskCoordinate p ρ w),
      norm_nonneg (1 - star (diskCoordinate p ρ w) * diskCoordinate p ρ z)]
  simp only [diskKernel, norm_div, he]
  simp

private lemma continuousOn_diskKernel {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ) {C : Set ℂ}
    (hC : C ⊆ disk p ρ) :
    ContinuousOn (fun x : ℂ × C => diskKernel p ρ x.1 x.2)
      ((closedBall p ρ \ C) ×ˢ (univ : Set C)) := by
  have hZ : Continuous (fun x : ℂ × C => diskCoordinate p ρ x.1) := by
    unfold diskCoordinate
    fun_prop
  have hA : Continuous (fun x : ℂ × C => diskCoordinate p ρ (x.2 : ℂ)) := by
    unfold diskCoordinate
    fun_prop
  have hd (x : ℂ × C) (hx : x ∈ (closedBall p ρ \ C) ×ˢ (univ : Set C)) :
      1 - star (diskCoordinate p ρ x.2) * diskCoordinate p ρ x.1 ≠ 0 := by
    have hZle : ‖diskCoordinate p ρ x.1‖ ≤ 1 := by
      rw [norm_diskCoordinate p x.1 hρ, div_le_one hρ, ← dist_eq_norm]
      exact mem_closedBall.mp hx.1.1
    have hn : ‖star (diskCoordinate p ρ x.2) * diskCoordinate p ρ x.1‖ < 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_of_le_one_right (norm_nonneg _) hZle).trans_lt
        (norm_diskCoordinate_lt hρ (hC x.2.property))
    intro he
    rw [← sub_eq_zero.mp he, norm_one] at hn
    exact (lt_irrefl _) hn
  unfold diskKernel
  apply ContinuousOn.neg
  apply ContinuousOn.log
  · apply ContinuousOn.norm
    exact (hZ.sub hA).continuousOn.div
      (continuous_const.sub (hA.star.mul hZ)).continuousOn hd
  · intro x hx
    apply norm_ne_zero_iff.mpr
    refine div_ne_zero (sub_ne_zero.mpr ?_) (hd x hx)
    intro he
    apply hx.1.2
    have hc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have he' := (div_left_inj' hc).mp he
    have he'' : x.1 = (x.2 : ℂ) := by linear_combination he'
    exact he'' ▸ x.2.property

/-- The explicit kernel gives a continuous extension of the potential away from its poles. -/
private lemma continuousOn_diskPotentialExtension {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {C : Set ℂ} (hC : IsCompact C) (hCD : C ⊆ disk p ρ) (σ : ProbabilityMeasure C) :
    ContinuousOn (fun z => ∫ w : C, diskKernel p ρ z w ∂(σ : Measure C))
      (closedBall p ρ \ C) := by
  let S := closedBall p ρ \ C
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let : LocallyCompactSpace S :=
    (isClosed_closedBall.isLocallyClosed.inter hC.isClosed.isOpen_compl.isLocallyClosed
      (s := closedBall p ρ) (t := Cᶜ)).locallyCompactSpace
  rw [continuousOn_iff_continuous_domRestrict]
  have hfun : Continuous (fun x : S × C => diskKernel p ρ x.1 x.2) := by
    apply (continuousOn_diskKernel hρ hCD).comp_continuous (f := fun x : S × C => ((x.1 : ℂ), x.2))
    · exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
    · exact fun x => ⟨x.1.property, mem_univ _⟩
  change Continuous (fun z : S => ∫ w : C, diskKernel p ρ z w ∂(σ : Measure C))
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := (σ : Measure C))
      (f := fun (z : S) (w : C) => diskKernel p ρ z w) hfun isCompact_univ)

private lemma potential_eq_extension {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {C : Set ℂ} (hCD : C ⊆ disk p ρ) (σ : ProbabilityMeasure C) :
    EqOn (diskGreenPotential p ρ C σ)
      (fun z => ∫ w : C, diskKernel p ρ z w ∂(σ : Measure C)) (disk p ρ) := by
  intro z hz
  exact integral_congr_ae (.of_forall fun w => (diskKernel_eq hρ hz (hCD w.property)).symm)

private lemma diskPotential_uniform_boundary {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {U C : Set ℂ} (hU : U ⊆ disk p ρ) (hC : IsCompact C) (hCD : C ⊆ disk p ρ \ U)
    (σ : ProbabilityMeasure C) :
    ∀ ε > 0, ∃ δ > 0, ∀ z ∈ U, ρ - δ < ‖z - p‖ → |diskGreenPotential p ρ C σ z| < ε := by
  intro ε hε
  by_contra! hb
  let δ (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹
  have hd (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  choose z hz hrz hbad using fun n => hb (δ n) (hd n)
  obtain ⟨b, hb, k, hk, hlim⟩ :=
    (isCompact_closedBall p ρ).isSeqCompact (fun n => ball_subset_closedBall (hU (hz n)))
  have hnorm : Tendsto (fun n => ‖z (k n) - p‖) atTop (𝓝 ‖b - p‖) :=
    ((continuous_id.sub continuous_const).norm.continuousAt (x := b)).tendsto.comp hlim
  have hlower : ρ ≤ ‖b - p‖ := by
    simpa using le_of_tendsto_of_tendsto'
      (tendsto_const_nhds.sub (hδ.comp hk.tendsto_atTop)) hnorm (fun n => (hrz (k n)).le)
  have hupper : ‖b - p‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hb
  have hbs : b ∈ sphere p ρ := by simpa only [mem_sphere, dist_eq_norm] using le_antisymm hupper hlower
  have hbc : b ∉ C := fun h => not_lt_of_ge hlower (by
    simpa only [mem_ball, dist_eq_norm] using (mem_ball.mp (hCD h).1))
  have hc := continuousOn_diskPotentialExtension hρ hC (fun w hw => (hCD hw).1) σ
  have hwithin : Tendsto (z ∘ k) atTop (𝓝[closedBall p ρ \ C] b) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
      (.of_forall fun n => ⟨ball_subset_closedBall (hU (hz (k n))),
        fun hw => (hCD hw).2 (hz (k n))⟩)
  have hp := (hc b ⟨hb, hbc⟩).tendsto.comp hwithin
  have hzero : (∫ w : C, diskKernel p ρ b w ∂(σ : Measure C)) = 0 := by
    simp [diskKernel_zero hρ hbs]
  rw [hzero] at hp
  have hp' : Tendsto (fun n => diskGreenPotential p ρ C σ (z (k n))) atTop (𝓝 0) :=
    hp.congr' (.of_forall fun n =>
      (potential_eq_extension hρ (fun _ hw => (hCD hw).1) σ (hU (hz (k n)))).symm)
  have hle := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := ε)) hp'.abs
    (fun n => hbad (k n))
  simp at hle
  exact hε.not_ge hle

open private ball_component ball_riemann from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green

private lemma diskPotential_harmonic {p : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    {U C : Set ℂ} (hUo : IsOpen U) (hU : U ⊆ disk p ρ) (hC : IsCompact C)
    (hCD : C ⊆ disk p ρ \ U) (σ : ProbabilityMeasure C) :
    HarmonicOn U (diskGreenPotential p ρ C σ) := by
  let P := diskGreenPotential p ρ C σ
  have hCD' : C ⊆ disk p ρ := fun _ hw => (hCD hw).1
  have hUS : U ⊆ closedBall p ρ \ C :=
    fun z hz => ⟨ball_subset_closedBall (hU hz), fun hw => (hCD hw).2 hz⟩
  have hcont := (continuousOn_diskPotentialExtension hρ hC hCD' σ).mono hUS
  apply MeanValueConverse.continuous_local_circle_mean_harmonic U P hUo
    (hcont.congr ((potential_eq_extension hρ hCD' σ).mono hU))
  intro a ha
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUo a ha
  have hsub : closedBall a (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans hrU
  refine ⟨r / 2, half_pos hr, hsub, ?_⟩
  intro s hs hsr
  have hclosed : closedBall a s ⊆ U :=
    (closedBall_subset_closedBall hsr.le).trans hsub
  have hcircle (θ : ℝ) : circleMap a s θ ∈ U :=
    hclosed (sphere_subset_closedBall (circleMap_mem_sphere a hs.le θ))
  let g (θ : ℝ) (w : C) := diskKernel p ρ (circleMap a s θ) w
  have hg : Continuous g.uncurry := by
    apply (continuousOn_diskKernel hρ hCD').comp_continuous
      (f := fun x : ℝ × C => (circleMap a s x.1, x.2))
    · exact ((continuous_circleMap a s).comp continuous_fst).prodMk continuous_snd
    · exact fun x => ⟨hUS (hcircle x.1), mem_univ _⟩
  let m : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  -- The circle and the omitted set are compact and disjoint, so Fubini applies.
  have hi : Integrable g.uncurry (m.prod (σ : Measure C)) := by
    let : CompactSpace C := isCompact_iff_compactSpace.mp hC
    rw [show m = volume.restrict (Ioc 0 (2 * Real.pi)) from rfl,
      Measure.restrict_prod_eq_prod_univ]
    exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
      (prod_mono Ioc_subset_Icc_self Subset.rfl)
  have hπ : 0 ≤ 2 * Real.pi := by positivity
  have hgreen (w : C) :
      Real.circleAverage (fun z => diskKernel p ρ z w) a s = diskKernel p ρ a w := by
    have hw := hCD' w.property
    have hsubset : closedBall a s ⊆ connectedComponentIn (disk p ρ) (w : ℂ) \ {(w : ℂ)} := by
      change closedBall a s ⊆ connectedComponentIn (ball p ρ) (w : ℂ) \ {(w : ℂ)}
      rw [ball_component hw]
      exact fun z hz => ⟨hU (hclosed hz), fun he => (hCD w.property).2
        ((mem_singleton_iff.mp he) ▸ hclosed hz)⟩
    have hmean := harmonic_mean_value _ _ (planeGreen_harmonic (ball_riemann hρ hw))
      a s hs hsubset
    change Real.circleAverage (planeGreen (disk p ρ) w) a s =
      planeGreen (disk p ρ) w a at hmean
    rw [diskKernel_eq hρ (hU ha) hw, ← hmean]
    apply Real.circleAverage_congr_sphere
    intro z hz
    exact diskKernel_eq hρ (hU (hclosed (sphere_subset_closedBall
      (by simpa only [abs_of_pos hs] using hz)))) hw
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le hπ]
  change (2 * Real.pi)⁻¹ • (∫ θ, P (circleMap a s θ) ∂m) = P a
  have hpush : (∫ θ, P (circleMap a s θ) ∂m) =
      ∫ θ, ∫ w : C, g θ w ∂(σ : Measure C) ∂m :=
    integral_congr_ae (.of_forall fun θ =>
      potential_eq_extension hρ hCD' σ (hU (hcircle θ)))
  have hcenter := potential_eq_extension hρ hCD' σ (hU ha)
  change P a = _ at hcenter
  rw [hpush, integral_integral_swap hi, ← integral_smul, hcenter]
  exact integral_congr_ae (.of_forall fun w => by
    simpa only [Real.circleAverage_def, intervalIntegral.integral_of_le hπ] using hgreen w)

private def radialLog (ρ t : ℝ) := Real.log (2 * ρ / t)

private lemma radialLog_integrable {ρ : ℝ} (hρ : 0 < ρ) (a b : ℝ) :
    IntervalIntegrable (radialLog ρ) volume a b := by
  have he : (fun t : ℝ => Real.log (2 * ρ) - Real.log t) =ᵐ[
      (volume : Measure ℝ).restrict (uIoc a b)] radialLog ρ := by
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht
    exact (Real.log_div (by linarith) ht).symm
  exact (intervalIntegrable_congr_ae he).mp
    (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log')

private lemma radialLog_nonneg {ρ t : ℝ} (hρ : 0 < ρ) (ht : t ∈ Icc 0 ρ) :
    0 ≤ radialLog ρ t := by
  rcases ht.1.eq_or_lt with h | h
  · simp [← h, radialLog]
  · exact Real.log_nonneg ((le_div_iff₀ h).mpr (by linarith [ht.2]))

private lemma radialLog_integral {ρ : ℝ} (hρ : 0 < ρ) :
    (∫ t in 0..ρ, radialLog ρ t) = ρ * (1 + Real.log 2) := by
  calc
    (∫ t in 0..ρ, radialLog ρ t) = ∫ t in 0..ρ, Real.log (2 * ρ) - Real.log t := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [volume.ae_ne (0 : ℝ)] with t ht _
      exact Real.log_div (by linarith) ht
    _ = _ := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
        intervalIntegral.integral_const, integral_log, Real.log_mul (by norm_num) hρ.ne']
      simp [smul_eq_mul]
      ring

/-- Reflect the part below s and translate the part above s to intervals starting at zero. -/
private lemma radial_majorant_integral {ρ s : ℝ} (hρ : 0 < ρ) (hs : s ∈ Icc 0 ρ)
    {J : Set ℝ} (hJ : J ⊆ Icc 0 ρ) :
    IntegrableOn (fun t => radialLog ρ |s - t|) J volume ∧
      (∫ t in J, radialLog ρ |s - t|) ≤ 2 * (∫ t in 0..ρ, radialLog ρ t) := by
  let f := radialLog ρ
  let g := fun t => f |s - t|
  have hleft : EqOn g (fun t => f (s - t)) (Icc 0 s) :=
    fun t ht => by simp [g, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have hright : EqOn g (fun t => f (t - s)) (Icc s ρ) :=
    fun t ht => by rw [show g t = f |s - t| from rfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.1)]
  have hli : IntervalIntegrable g volume 0 s := by
    apply (intervalIntegrable_congr (fun t ht => hleft (Ioc_subset_Icc_self
      (by simpa only [uIoc_of_le hs.1] using ht)))).mpr
    simpa only [sub_self, sub_zero] using ((radialLog_integrable hρ 0 s).comp_sub_left s).symm
  have hri : IntervalIntegrable g volume s ρ := by
    apply (intervalIntegrable_congr (fun t ht => hright (Ioc_subset_Icc_self
      (by simpa only [uIoc_of_le hs.2] using ht)))).mpr
    simpa [sub_eq_add_neg, add_assoc] using
      (radialLog_integrable hρ 0 (ρ - s)).comp_add_right (-s)
  have hi : IntegrableOn g (Icc 0 ρ) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hρ.le).mp
      (hli.trans hri)
  refine ⟨hi.mono_set hJ, ?_⟩
  have hge : ∀ t ∈ Icc (0 : ℝ) ρ, 0 ≤ g t := by
    intro t ht
    apply radialLog_nonneg hρ
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ht.2, hs.1], by linarith [hs.2, ht.1]⟩⟩
  have hl : (∫ t in 0..s, g t) = ∫ t in 0..s, f t := by
    rw [intervalIntegral.integral_congr (fun t ht => hleft (by simpa only [uIcc_of_le hs.1] using ht)),
      intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  have hr : (∫ t in s..ρ, g t) = ∫ t in 0..ρ-s, f t := by
    rw [intervalIntegral.integral_congr (fun t ht => hright (by simpa only [uIcc_of_le hs.2] using ht)),
      intervalIntegral.integral_comp_sub_right, sub_self]
  have hmono (u : ℝ) (hu : u ∈ Icc 0 ρ) :
      (∫ t in 0..u, f t) ≤ ∫ t in 0..ρ, f t := by
    rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hρ.le]
    exact setIntegral_mono_set (radialLog_integrable hρ 0 ρ).1
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => radialLog_nonneg hρ (Ioc_subset_Icc_self ht))
      (Eventually.of_forall fun _ ht => ⟨ht.1, ht.2.trans hu.2⟩)
  calc
    (∫ t in J, g t) ≤ ∫ t in Icc 0 ρ, g t :=
      setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Icc).mono hge)
        (Eventually.of_forall hJ)
    _ = (∫ t in 0..s, f t) + ∫ t in 0..ρ-s, f t := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hρ.le,
        ← intervalIntegral.integral_add_adjacent_intervals hli hri, hl, hr]
    _ ≤ _ := by linarith [hmono s hs, hmono (ρ - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]

private lemma diskKernel_le_radialLog {p z w : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hz : z ∈ disk p ρ) (hw : w ∈ disk p ρ) (hne : ‖z - p‖ ≠ ‖w - p‖) :
    diskKernel p ρ z w ≤ radialLog ρ |‖z - p‖ - ‖w - p‖| := by
  let Z := diskCoordinate p ρ z
  let A := diskCoordinate p ρ w
  have hA : ‖A‖ < 1 := norm_diskCoordinate_lt hρ hw
  have hZ : ‖Z‖ < 1 := norm_diskCoordinate_lt hρ hz
  have hprod : ‖star A * Z‖ < 1 := by
    rw [norm_mul, norm_star]
    exact (mul_le_of_le_one_right (norm_nonneg A) hZ.le).trans_lt hA
  have hd : 0 < ‖1 - star A * Z‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (star A * Z)
    rw [norm_one] at h
    linarith
  have hd₂ : ‖1 - star A * Z‖ ≤ 2 := by
    have h := norm_sub_le (1 : ℂ) (star A * Z)
    rw [norm_one] at h
    linarith
  have hn : ‖Z - A‖ = ‖z - w‖ / ρ := by
    dsimp [Z, A, diskCoordinate]
    rw [← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have habs : 0 < |‖z - p‖ - ‖w - p‖| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have habs_le : |‖z - p‖ - ‖w - p‖| ≤ ‖z - w‖ := by
    simpa only [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z - p) (w - p)
  have hnpos : 0 < ‖Z - A‖ := by rw [hn]; exact div_pos (habs.trans_le habs_le) hρ
  change -Real.log ‖(Z - A) / (1 - star A * Z)‖ ≤ _
  rw [norm_div, ← Real.log_inv, inv_div]
  apply Real.log_le_log (div_pos hd hnpos)
  rw [hn, div_div_eq_mul_div]
  exact div_le_div_of_nonneg_left (by positivity) habs (by exact habs_le) |>.trans'
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd₂ hρ.le) (habs.trans_le habs_le).le)

theorem missing_radii_potential : missing_radii_potential_type := by
  intro p ρ U C hρ hU hUD hC hCD J hJpos σ hσ P
  have hCD' : C ⊆ disk p ρ := fun _ hw => (hCD hw).1
  have hJsub : J ⊆ Icc 0 ρ := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨norm_nonneg _, by simpa only [dist_eq_norm] using (mem_ball.mp (hCD' hw)).le⟩
  refine ⟨diskPotential_harmonic hρ hU.2.1 hUD hC hCD σ,
    diskPotential_uniform_boundary hρ hUD hC hCD σ, ?_⟩
  intro z hz
  let f (w : C) := ‖(w : ℂ) - p‖
  let s := ‖z - p‖
  let g (t : ℝ) := radialLog ρ |s - t|
  let K (w : C) := diskKernel p ρ z w
  have hs : s ∈ Icc 0 ρ :=
    ⟨norm_nonneg _, by simpa only [dist_eq_norm] using (mem_ball.mp (hUD hz)).le⟩
  have hf : Measurable f := by unfold f; fun_prop
  have hg : Measurable g := by unfold g radialLog; fun_prop
  have hpush : Measure.map f (σ : Measure C) = (volume J)⁻¹ • volume.restrict J := hσ
  -- Normalized Lebesgue measure assigns zero mass to the exceptional radius.
  have havoid : ∀ᵐ w ∂(σ : Measure C), f w ≠ s := by
    have hm : ∀ᵐ t ∂Measure.map f (σ : Measure C), t ≠ s := by
      rw [hpush]
      exact Measure.ae_smul_measure (ae_restrict_of_ae (volume.ae_ne s)) _
    exact (ae_map_iff hf.aemeasurable (measurableSet_singleton s).compl).mp hm
  have hKpos (w : C) : 0 < K w := by
    rw [show K w = planeGreen (disk p ρ) w z from diskKernel_eq hρ (hUD hz) (hCD' w.property)]
    have hw : (w : ℂ) ∈ ball p ρ := hCD' w.property
    have hzw : z ≠ (w : ℂ) := fun he => (hCD w.property).2 (he ▸ hz)
    apply planeGreen_pos (ball_riemann hρ hw) _ hzw
    rw [ball_component hw]
    exact hUD hz
  have hKint : Integrable K (σ : Measure C) := by
    let : CompactSpace C := isCompact_iff_compactSpace.mp hC
    have hcont : Continuous K := by
      apply (continuousOn_diskKernel hρ hCD').comp_continuous
        (f := fun w : C => (z, w))
      · fun_prop
      · exact fun w => ⟨⟨ball_subset_closedBall (hUD hz), fun hw => (hCD hw).2 hz⟩, mem_univ _⟩
    simpa [IntegrableOn] using hcont.continuousOn.integrableOn_compact
      (μ := (σ : Measure C)) (K := univ) isCompact_univ
  have hP : P z = ∫ w : C, K w ∂(σ : Measure C) :=
    potential_eq_extension hρ hCD' σ (hUD hz)
  have hpos : 0 < P z := by
    rw [hP, integral_pos_iff_support_of_nonneg (fun w => (hKpos w).le) hKint]
    have hfull : Function.support K = univ := eq_univ_of_forall fun w => (hKpos w).ne'
    simp [hfull]
  obtain ⟨hgint, hbound⟩ := radial_majorant_integral hρ hs hJsub
  have hmgi : Integrable g (Measure.map f (σ : Measure C)) := by
    rw [hpush]
    exact hgint.smul_measure (ENNReal.inv_ne_top.mpr hJpos.ne')
  refine ⟨hpos, ?_, ?_, ?_⟩
  · change P z ≤ (volume J).toReal⁻¹ * ∫ t in J, g t
    rw [hP]
    calc
      (∫ w : C, K w ∂(σ : Measure C)) ≤ ∫ w : C, g (f w) ∂(σ : Measure C) :=
        integral_mono_ae hKint (hmgi.comp_aemeasurable hf.aemeasurable)
          (havoid.mono fun w hw => diskKernel_le_radialLog hρ (hUD hz)
            (hCD' w.property) (Ne.symm hw))
      _ = ∫ t, g t ∂Measure.map f (σ : Measure C) :=
        (integral_map hf.aemeasurable hg.aestronglyMeasurable).symm
      _ = _ := by rw [hpush, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  · change (volume J).toReal⁻¹ * (∫ t in J, g t) ≤
      (2 / (volume J).toReal) * ∫ t in 0..ρ, radialLog ρ t
    have hnonneg : 0 ≤ (volume J).toReal⁻¹ := inv_nonneg.mpr ENNReal.toReal_nonneg
    have h := mul_le_mul_of_nonneg_left hbound hnonneg
    convert h using 1
    ring
  · change (2 / (volume J).toReal) * (∫ t in 0..ρ, radialLog ρ t) = _
    rw [radialLog_integral hρ]
    ring

end YeChenExp
