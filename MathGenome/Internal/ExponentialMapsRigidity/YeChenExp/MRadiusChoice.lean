import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRadiusChoice
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MStarBound
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Area
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Quarter
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.ChordalMetric
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.DominatedConvergence

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MCapEnergy
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MStarBound
noncomputable section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp
open Base MCap MCapEnergy MImages MRadiusChoice MSingularSet

private theorem continuous_direction : Continuous direction := by
  unfold direction
  fun_prop

private theorem norm_direction (θ : ℝ) : ‖direction θ‖ = 1 := by
  simp [direction, Complex.norm_exp, Complex.mul_re]

private theorem measurable_arcAngles {I : Set ℂ} (hI : IsClosedPositiveArc I) :
    MeasurableSet (arcAngles I) := by
  obtain ⟨x, y, _, _, rfl⟩ := hI
  exact measurableSet_Ioo.inter
    (continuous_direction.measurable (isCompact_Icc.image continuous_direction).measurableSet)

private theorem ae_lower_of_cap_energy {ι : Type} {E I : Set ℂ} {a c₁ : ℝ}
    {G : ι → ℂ → ℂ} (hI : IsClosedPositiveArc I) (hc : 0 < c₁) (he : CapEnergyBounds E I a c₁ G)
    (hn : ∀ θ ∈ arcAngles I, ∀ i ρ, ρ ∈ Ico a 1 → G i (radialPoint ρ θ) ≠ 0) :
    ∀ᵐ θ ∂(volume.restrict (arcAngles I)),
      ∃ b > 0, ∀ i ρ, ρ ∈ Ico a 1 → b ≤ ‖G i (radialPoint ρ θ)‖ := by
  classical
  let μ := volume.restrict (arcAngles I)
  let bad := {θ | θ ∈ arcAngles I ∧
    ¬ ∃ b > 0, ∀ i ρ, ρ ∈ Ico a 1 → b ≤ ‖G i (radialPoint ρ θ)‖}
  -- A direction in the bad set saturates at least one term of the sum for every L.
  have hmark (L : ℝ) (hL : 0 < L) :
      ENNReal.ofReal (L ^ 2) * μ bad ≤ ENNReal.ofReal (radialConstant a * L) := by
    obtain ⟨_, hm, _, hi⟩ := he L hL
    refine (mul_le_mul_right (measure_mono ?_) _).trans
      ((mul_meas_ge_le_lintegral₀ hm _).trans hi)
    intro θ hθ
    rcases hθ with ⟨hmem, hbad⟩
    obtain ⟨i, ρ, hr, hlt⟩ :
        ∃ i ρ, ρ ∈ Ico a 1 ∧ ‖G i (radialPoint ρ θ)‖ < c₁ / Real.exp L := by
      by_contra! h
      exact hbad ⟨_, div_pos hc (Real.exp_pos _), h⟩
    have hz := norm_pos_iff.mpr (hn θ hmem i ρ hr)
    have hl : L ≤ Real.log (c₁ / ‖G i (radialPoint ρ θ)‖) :=
      (Real.le_log_iff_exp_le (div_pos hc hz)).mpr (by
        rw [le_div_iff₀ hz, mul_comm, ← le_div_iff₀ (Real.exp_pos L)]
        exact hlt.le)
    have htr : truncLog c₁ L (G i) (radialPoint ρ θ) = L :=
      min_eq_left (hl.trans (le_max_right _ _))
    calc
      ENNReal.ofReal (L ^ 2) ≤ radialSup c₁ L a (G i) θ := by
        unfold radialSup
        simpa only [htr] using
          (le_iSup (fun t : Ico a 1 =>
            ENNReal.ofReal (truncLog c₁ L (G i) (radialPoint t θ) ^ 2)) ⟨ρ, hr⟩)
      _ ≤ ∑' j, radialSup c₁ L a (G j) θ :=
        ENNReal.le_tsum (f := fun j => radialSup c₁ L a (G j) θ) i
  have hfin : μ bad ≠ ∞ := by
    have h := hmark 1 one_pos
    simp at h
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hzero : μ bad = 0 := by
    by_contra h
    have hx : 0 < (μ bad).toReal := ENNReal.toReal_pos h hfin
    let L := (max (radialConstant a) 0 + 1) / (μ bad).toReal
    have hL : 0 < L := div_pos (by positivity) hx
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      ((hmark L hL).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left (radialConstant a) 0) hL.le)))
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg L),
      ENNReal.toReal_ofReal (mul_nonneg (le_max_right _ _) hL.le)] at hle
    have hfactor : L * (μ bad).toReal = max (radialConstant a) 0 + 1 :=
      div_mul_cancel₀ _ hx.ne'
    nlinarith [congrArg (L * ·) hfactor]
  have haway : ∀ᵐ θ ∂μ, θ ∉ bad := by rwa [ae_iff, show {θ | ¬ θ ∉ bad} = bad by simp]
  filter_upwards [ae_restrict_mem (measurable_arcAngles hI), haway] with θ hθ hb
  by_contra h
  exact hb ⟨hθ, h⟩

private theorem sector_with_positive_angle {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ T) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    ∃ I a, I ⊆ T ∩ disk ξ₀ s ∧ IsRadialSector (unitDisk ∩ disk ξ₀ s) I a ∧
      volume (arcAngles I) ≠ 0 := by
  have hn : ‖ξ₀‖ = 1 := by simpa [Base.T, dist_zero_right] using hξ₀
  have harg : direction (Complex.arg ξ₀) = ξ₀ := by
    simpa [direction, hn] using Complex.norm_mul_exp_arg_mul_I ξ₀
  let V := direction ⁻¹' disk ξ₀ (s / 2)
  have ho : IsOpen V := Metric.isOpen_ball.preimage continuous_direction
  have hv : Complex.arg ξ₀ ∈ V := by
    change direction (Complex.arg ξ₀) ∈ Metric.ball ξ₀ (s / 2)
    rw [harg]
    exact Metric.mem_ball_self (by positivity)
  have hcl : Complex.arg ξ₀ ∈ closure (Ioo (-Real.pi) Real.pi) := by
    rw [closure_Ioo (by linarith [Real.pi_pos])]
    exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  obtain ⟨θ, hθV, hθ⟩ := mem_closure_iff.mp hcl V ho hv
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.inter ho) θ ⟨hθ, hθV⟩
  let x := θ - ε / 2
  let y := θ + ε / 2
  have hxy : x < y := by dsimp [x, y]; linarith
  have hsub : Icc x y ⊆ Ioo (-Real.pi) Real.pi ∩ V := by
    intro t ht
    apply hball
    have ht₁ := ht.1
    have ht₂ := ht.2
    dsimp [x, y] at ht₁ ht₂
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  let I := direction '' Icc x y
  let a := 1 - s / 2
  have himg : I ⊆ T ∩ disk ξ₀ (s / 2) := by
    rintro ξ ⟨t, ht, rfl⟩
    refine ⟨?_, (hsub ht).2⟩
    change dist (direction t) 0 = 1
    rw [dist_zero_right, norm_direction]
  have ha : 0 < a := by dsimp [a]; linarith
  have ha' : a < 1 := by dsimp [a]; linarith
  refine ⟨I, a, fun ξ hξ => ⟨(himg hξ).1, Metric.ball_subset_ball (by linarith) (himg hξ).2⟩,
    ⟨⟨x, y, hxy, ?_, rfl⟩, ha, ha', ?_⟩, ?_⟩
  · have h₁ := (hsub (left_mem_Icc.mpr hxy.le)).1.1
    have h₂ := (hsub (right_mem_Icc.mpr hxy.le)).1.2
    linarith
  · intro ξ hξ ρ hρ
    have hnξ : ‖ξ‖ = 1 := by
      simpa [Base.T, dist_zero_right] using (himg hξ).1
    have hp : 0 < ρ := ha.trans_le hρ.1
    have hd₁ : dist ((ρ : ℂ) * ξ) ξ = 1 - ρ := by
      rw [dist_eq_norm, show (ρ : ℂ) * ξ - ξ = ((ρ : ℂ) - 1) * ξ by ring,
        norm_mul, hnξ, mul_one,
        ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hρ.2)]
      ring
    have hd₂ : dist ξ ξ₀ < s / 2 := (himg hξ).2
    constructor
    · simpa [Base.unitDisk, Base.disk, dist_zero_right, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp, hnξ] using hρ.2
    · change dist ((ρ : ℂ) * ξ) ξ₀ < s
      have hle := dist_triangle ((ρ : ℂ) * ξ) ξ ξ₀
      rw [hd₁] at hle
      have hρ' : 1 - s / 2 ≤ ρ := hρ.1
      linarith
  · have hsub' : Icc x y ⊆ arcAngles I :=
      fun t ht => ⟨(hsub ht).1, mem_image_of_mem direction ht⟩
    exact ne_of_gt ((by simpa [Real.volume_Icc] using
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)) : 0 < volume (Icc x y)).trans_le
        (measure_mono hsub'))

private theorem sourceImageLimit_eq_on_disk {c : ℂ} {U : Limits.FreeUltrafilter}
    {r : ℕ → ℝ} {H : SourceDiskData} {i j : ℕ → ℕ} {F G : ℂ → ℂ}
    (hi : IsSourceImageLimit c U r H i (D12Complex.sphereFinite ∘ F))
    (hj : IsSourceImageLimit c U r H j (D12Complex.sphereFinite ∘ G))
    (hij : i =ᶠ[Limits.freeFilter U] j) : EqOn F G unitDisk := by
  intro z hz
  apply D12Complex.sphereFinite_injective
  apply (D12Complex.Chordal.chordal_eq_zero_iff _ _).mp
  by_contra h
  let p := D12Complex.sphereFinite (F z)
  let q := D12Complex.sphereFinite (G z)
  have hpos : 0 < chordal p q :=
    lt_of_le_of_ne (D12Complex.Chordal.chordal_nonneg _ _) (Ne.symm h)
  have hs : ({z} : Set ℂ) ⊆ unitDisk := singleton_subset_iff.mpr hz
  have h₁ := hi.2 _ isCompact_singleton hs (chordal p q / 2) (by positivity)
  have h₂ := hj.2 _ isCompact_singleton hs (chordal p q / 2) (by positivity)
  let : (Limits.freeFilter U).NeBot := inferInstanceAs U.1.toFilter.NeBot
  obtain ⟨n, hn₁, hn₂, hnij⟩ := (h₁.and (h₂.and hij)).exists
  let u := D12Complex.sphereFinite (sourceImage c r H n (j n) z)
  have hh₁ : chordal p u < chordal p q / 2 := by
    simpa only [Function.comp_apply, hnij] using hn₁ z (mem_singleton z)
  have hh₂ : chordal q u < chordal p q / 2 := hn₂ z (mem_singleton z)
  let f := D12Complex.Chordal.stereographic
  have htri := dist_triangle (f p) (f u) (f q)
  have hdist (v w : Base.Sphere) : dist (f v) (f w) = 2 * chordal v w := by
    change dist (f v) (f w) = 2 * D12Complex.Chordal.chordal v w
    rw [D12Complex.Chordal.chordal_half_chord]
    ring
  rw [hdist, hdist, hdist] at htri
  have hcomm : chordal u q = chordal q u := D12Complex.Chordal.chordal_comm u q
  rw [hcomm] at htri
  linarith

private theorem ae_source_common_bound
    (henergy : source_cap_energy_type) (hlower : source_cap_lower_bound_type)
    {c μ Γ U r m H G₀} (hcap : HasForbiddenCap c μ Γ U r m H G₀)
    {ξ₀} (hξ₀ : ξ₀ ∈ T) {s} (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ i G, IsNonconstantEffectiveSourceImageLimit c U r H i G →
      UnivalentOn (unitDisk ∩ disk ξ₀ s) G)
    (hd : ∀ i j G J, IsNonconstantEffectiveSourceImageLimit c U r H i G →
      IsNonconstantEffectiveSourceImageLimit c U r H j J →
      ¬ (i =ᶠ[Limits.freeFilter U] j) →
      Disjoint (G '' (unitDisk ∩ disk ξ₀ s)) (J '' (unitDisk ∩ disk ξ₀ s)))
    {I a} (hsector : IsRadialSector (unitDisk ∩ disk ξ₀ s) I a) :
    ∀ᵐ θ ∂(volume.restrict (arcAngles I)),
      HasCommonRadialBound c U r H a (direction θ) := by
  classical
  let lags := NonconstantLags c U r H
  have hex (t : lags) := t.property
  change ∀ t : lags, ∃ i G, Filter.Germ.ofFun i = t.val ∧
    IsNonconstantEffectiveSourceImageLimit c U r H i G at hex
  choose i G hrep using hex
  obtain ⟨c₁, hc₁, he⟩ :=
    (henergy c μ Γ U r m H G₀ hcap).2.2 ξ₀ hξ₀ s hs hs' hu hd I a hsector
  have hn (θ : ℝ) (hθ : θ ∈ arcAngles I) (t : lags) (ρ : ℝ) (hρ : ρ ∈ Ico a 1) :
      G t (radialPoint ρ θ) ≠ 0 := by
    have hz : radialPoint ρ θ ∈ unitDisk := (hsector.2.2.2 _ hθ.2 _ hρ).1
    obtain ⟨d, hd, hb⟩ := hlower c μ Γ U r m H G₀ hcap
      {radialPoint ρ θ} isCompact_singleton (singleton_subset_iff.mpr hz)
    exact norm_pos_iff.mp (hd.trans_le (hb _ _ (hrep t).2.2.1 (hrep t).2.2.2.1 _
      (mem_singleton _)))
  have ha := ae_lower_of_cap_energy hsector.1 hc₁ (he i G hrep).2 hn
  have hk : IsCompact (((a : ℂ) * ·) '' I) := by
    obtain ⟨x, y, _, _, rfl⟩ := hsector.1
    exact (isCompact_Icc.image continuous_direction).image (continuous_const.mul continuous_id)
  have hsub : (((a : ℂ) * ·) '' I) ⊆ unitDisk := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (hsector.2.2.2 ξ hξ a ⟨le_rfl, hsector.2.2.1⟩).1
  obtain ⟨d, hdpos, hdconst⟩ := hlower c μ Γ U r m H G₀ hcap _ hk hsub
  filter_upwards [ha, ae_restrict_mem (measurable_arcAngles hsector.1)] with θ hb hθ
  obtain ⟨b, hbpos, hb⟩ := hb
  refine ⟨min b d, lt_min hbpos hdpos, ?_⟩
  intro j J hj hjq hjlim ρ hρ
  by_cases hnon : ∃ z ∈ unitDisk, ∃ w ∈ unitDisk, J z ≠ J w
  · let t : lags := ⟨Filter.Germ.ofFun j, j, J, rfl, hj, hjq, hjlim, hnon⟩
    have heq : i t =ᶠ[Limits.freeFilter U] j := Filter.Germ.coe_eq.mp (hrep t).1
    have heq' := sourceImageLimit_eq_on_disk (hrep t).2.2.2.1 hjlim heq
      (hsector.2.2.2 _ hθ.2 _ hρ).1
    change G t (radialPoint ρ θ) = J (radialPoint ρ θ) at heq'
    change min b d ≤ ‖J (radialPoint ρ θ)‖
    rw [← heq']
    exact (min_le_left _ _).trans (hb t ρ hρ)
  · push Not at hnon
    have hstart : radialPoint a θ ∈ ((a : ℂ) * ·) '' I := mem_image_of_mem _ hθ.2
    have heq := hnon (radialPoint a θ) (hsub hstart) (radialPoint ρ θ)
      (hsector.2.2.2 _ hθ.2 _ hρ).1
    change min b d ≤ ‖J (radialPoint ρ θ)‖
    rw [← heq]
    exact (min_le_right _ _).trans (hdconst j J hjq hjlim _ hstart)

private theorem ae_single_lower (hsingle : cap_single_energy_type)
    {E I : Set ℂ} {a : ℝ} {F : ℂ → ℂ} (hsec : IsRadialSector E I a)
    (hu : UnivalentOn E F) (hn : ∀ z ∈ E, F z ≠ 0) :
    ∀ᵐ θ ∂(volume.restrict (arcAngles I)),
      ∃ b > 0, ∀ ρ ∈ Ico a 1, b ≤ ‖F (radialPoint ρ θ)‖ := by
  obtain ⟨c₁, hc, _, he⟩ := hsingle E I a F hsec hu hn
  filter_upwards [ae_lower_of_cap_energy hsec.1 hc he
    (fun θ hθ _ ρ hρ => hn _ (hsec.2.2.2 _ hθ.2 _ hρ))] with θ hθ
  obtain ⟨b, hb, h⟩ := hθ
  exact ⟨b, hb, h ()⟩

private theorem ae_radial_deriv_on_bounded_image {E I : Set ℂ} {a : ℝ} {F : ℂ → ℂ}
    (hsec : IsRadialSector E I a) (hu : UnivalentOn E F) (R : ℝ) :
    ∀ᵐ θ ∂(volume.restrict (arcAngles I)),
      (∀ ρ ∈ Ico a 1, ‖F (radialPoint ρ θ)‖ < R) →
        IntegrableOn (fun ρ => deriv F (radialPoint ρ θ) * direction θ) (Ico a 1) := by
  -- Use finite Euclidean area on each bounded part of the image.
  let B := E ∩ F ⁻¹' Metric.ball 0 R
  have hcont : ContinuousOn F E :=
    fun z hz => (hu.1.2 z hz).continuousAt.continuousWithinAt
  have hB : IsOpen B := hcont.isOpen_inter_preimage hu.1.1 Metric.isOpen_ball
  let W := B.indicator (fun z => ENNReal.ofReal (‖deriv F z‖ ^ 2))
  have hmW : Measurable W :=
    ((measurable_deriv F).norm.pow_const 2).ennreal_ofReal.indicator hB.measurableSet
  have hW : (∫⁻ z, W z) < ∞ := by
    rw [show (∫⁻ z, W z) = (∫⁻ z in B, ENNReal.ofReal (‖deriv F z‖ ^ 2)) from
      lintegral_indicator hB.measurableSet _]
    have hC := conformal_change E B F hu.1 inter_subset_left hB.measurableSet.nullMeasurableSet
      (hu.2.mono inter_subset_left) (fun _ => 1)
    simp only [mul_one, one_mul, lintegral_const, Measure.restrict_apply_univ] at hC
    rw [← hC]
    exact (measure_mono (show F '' B ⊆ Metric.ball 0 R by
      rintro _ ⟨z, hz, rfl⟩
      exact hz.2)).trans_lt measure_ball_lt_top
  let P := fun p : ℝ × ℝ => ENNReal.ofReal p.1 * W (Complex.polarCoord.symm p)
  have hmp : Measurable P :=
    measurable_fst.ennreal_ofReal.mul
      (hmW.comp (by
        rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
          fun p => p.1 * (Real.cos p.2 + Real.sin p.2 * Complex.I) from
          funext Complex.polarCoord_symm_apply]
        exact (by fun_prop : Continuous _).measurable))
  have hpolar : ∀ ρ θ : ℝ, Complex.polarCoord.symm (ρ, θ) = radialPoint ρ θ := by
    intro ρ θ
    rw [Complex.polarCoord_symm_apply, radialPoint, direction, Complex.exp_mul_I]
    simp
  have hrect : Ico a 1 ×ˢ arcAngles I ⊆ Complex.polarCoord.target := by
    intro p hp
    exact ⟨hsec.2.1.trans_le hp.1.1, hp.2.1⟩
  have htotal : (∫⁻ θ in arcAngles I, ∫⁻ ρ in Ico a 1, P (ρ, θ)) < ∞ := by
    rw [← setLIntegral_prod_symm P hmp.aemeasurable, ← Measure.volume_eq_prod]
    refine (lintegral_mono_set hrect).trans_lt ?_
    change (∫⁻ p in Complex.polarCoord.target, ENNReal.ofReal p.1 •
      W (Complex.polarCoord.symm p)) < ∞
    exact (Complex.lintegral_comp_polarCoord_symm W).trans_lt hW
  have hae := ae_lt_top
    (hmp.lintegral_prod_left' (μ := volume.restrict (Ico a 1))) htotal.ne
  filter_upwards [hae, ae_restrict_mem (measurable_arcAngles hsec.1)] with θ hθ hmem hbounded
  have hsq : (∫⁻ ρ in Ico a 1, ENNReal.ofReal (‖deriv F (radialPoint ρ θ)‖ ^ 2)) < ∞ := by
    have hle : ENNReal.ofReal a *
        (∫⁻ ρ in Ico a 1, ENNReal.ofReal (‖deriv F (radialPoint ρ θ)‖ ^ 2)) ≤
        ∫⁻ ρ in Ico a 1, P (ρ, θ) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Ico
      intro ρ hρ
      have hb : radialPoint ρ θ ∈ B := ⟨hsec.2.2.2 _ hmem.2 _ hρ,
        by simpa [dist_zero_right] using hbounded ρ hρ⟩
      unfold P W
      rw [hpolar, indicator_of_mem hb]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hρ.1) _
    by_contra h
    have heq := top_le_iff.mp (le_of_not_gt h)
    rw [heq, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr hsec.2.1))] at hle
    exact hθ.not_ge hle
  have hmd : Measurable (fun ρ => deriv F (radialPoint ρ θ) * direction θ) :=
    ((measurable_deriv F).comp (by unfold radialPoint; fun_prop)).mul_const _
  refine ⟨hmd.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc
    _ ≤ ∫⁻ ρ in Ico a 1, (1 + ENNReal.ofReal (‖deriv F (radialPoint ρ θ)‖ ^ 2)) := by
      apply lintegral_mono
      intro ρ
      dsimp only
      rw [norm_mul, norm_direction, mul_one, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖deriv F (radialPoint ρ θ)‖ - 1)])
    _ < ∞ := by
      rw [lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ]
      exact ENNReal.add_lt_top.mpr ⟨measure_Ico_lt_top, hsq⟩

private theorem tendsto_radial_of_integrable {E I : Set ℂ} {a : ℝ} {F : ℂ → ℂ}
    (hsec : IsRadialSector E I a) (hu : UnivalentOn E F)
    {θ : ℝ} (hθ : θ ∈ arcAngles I)
    (hi : IntegrableOn (fun ρ => deriv F (radialPoint ρ θ) * direction θ) (Ico a 1)) :
    ∃ w, Tendsto (fun ρ => F (radialPoint ρ θ)) (𝓝[<] 1) (𝓝 w) := by
  let D := fun ρ => deriv F (radialPoint ρ θ) * direction θ
  let g := (Ico a 1).indicator D
  have hg : Integrable g := hi.integrable_indicator measurableSet_Ico
  have hend : ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ ∈ Ico a 1 := by
    filter_upwards [(eventually_gt_nhds hsec.2.2.1).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with ρ hρ hlt
    exact ⟨hρ.le, hlt⟩
  have hder (ρ : ℝ) (hρ : ρ ∈ Ico a 1) :
      HasDerivAt (fun t => F (radialPoint t θ)) (D ρ) ρ := by
    have h := ((hu.1.2 _ (hsec.2.2.2 _ hθ.2 _ hρ)).hasDerivAt.comp
      (ρ : ℂ) ((hasDerivAt_id (ρ : ℂ)).mul_const (direction θ))).comp_ofReal
    simpa [D, radialPoint] using h
  have hident : (fun ρ => F (radialPoint ρ θ)) =ᶠ[𝓝[<] 1]
      fun ρ => F (radialPoint a θ) + ∫ t in a..ρ, g t := by
    filter_upwards [hend] with ρ hρ
    have hsub : uIcc a ρ ⊆ Ico a 1 := by
      rw [uIcc_of_le hρ.1]
      exact fun _ ht => ⟨ht.1, ht.2.trans_lt hρ.2⟩
    have heq : EqOn g D (uIcc a ρ) := fun t ht => indicator_of_mem (hsub ht) _
    have hiD := (hg.intervalIntegrable (a := a) (b := ρ)).congr (heq.mono uIoc_subset_uIcc)
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hder t (hsub ht)) hiD]
    abel
  exact ⟨_, ((continuous_const.add (hg.continuous_primitive a)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' hident.symm⟩

private theorem radial_deriv_decay {ξ ξ₀ w : ℂ} {s : ℝ} {F : ℂ → ℂ}
    (hξ : ξ ∈ T ∩ disk ξ₀ s) (hu : UnivalentOn (unitDisk ∩ disk ξ₀ s) F)
    (hw : Tendsto (fun ρ : ℝ => F ((ρ : ℂ) * ξ)) (𝓝[<] 1) (𝓝 w)) :
    Tendsto (fun ρ : ℝ => (1 - ρ) * ‖deriv F ((ρ : ℂ) * ξ)‖) (𝓝[<] 1) (𝓝 0) := by
  have hn : ‖ξ‖ = 1 := by simpa [Base.T, dist_zero_right] using hξ.1
  have hξ' : dist ξ ξ₀ < s := hξ.2
  let E := unitDisk ∩ disk ξ₀ s
  let z := fun ρ : ℝ => (ρ : ℂ) * ξ
  have hzdist (ρ : ℝ) (hρ : ρ < 1) : dist (z ρ) ξ = 1 - ρ := by
    rw [dist_eq_norm, show z ρ - ξ = ((ρ : ℂ) - 1) * ξ by dsimp [z]; ring,
      norm_mul, hn, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hρ)]
    ring
  have hball : ∀ᶠ ρ : ℝ in 𝓝[<] 1, disk (z ρ) ((1 - ρ) / 2) ⊆ E := by
    have hp : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 0 < ρ :=
      (eventually_gt_nhds (show (0 : ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
    have ht : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 1 - (s - dist ξ ξ₀) / 2 < ρ :=
      (eventually_gt_nhds (show 1 - (s - dist ξ ξ₀) / 2 < 1 by linarith)).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hp, ht, self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with ρ hρ ht hlt y hy
    have hlt : ρ < 1 := hlt
    have hy : dist y (z ρ) < (1 - ρ) / 2 := hy
    have hz : dist (z ρ) 0 = ρ := by
      simp [z, dist_zero_right, hn, Complex.norm_real, abs_of_pos hρ]
    have h₁ := dist_triangle y (z ρ) 0
    have h₂ := dist_triangle y (z ρ) ξ
    have h₃ := dist_triangle y ξ ξ₀
    rw [hz] at h₁
    rw [hzdist ρ hlt] at h₂
    exact ⟨show dist y 0 < 1 by linarith, show dist y ξ₀ < s by linarith⟩
  -- A preimage of w in E is fixed and eventually lies outside the shrinking disk.
  have homit : ∀ᶠ ρ : ℝ in 𝓝[<] 1, w ∉ F '' disk (z ρ) ((1 - ρ) / 2) := by
    by_cases h : w ∈ F '' E
    · obtain ⟨v, hv, hvw⟩ := h
      have hne : v ≠ ξ := by
        intro h
        have hv' : dist v 0 < 1 := hv.1
        rw [h, dist_zero_right, hn] at hv'
        exact lt_irrefl _ hv'
      have hd : 0 < dist v ξ := dist_pos.mpr hne
      have ht : ∀ᶠ ρ : ℝ in 𝓝[<] 1, 1 - dist v ξ / 2 < ρ :=
        (eventually_gt_nhds (show 1 - dist v ξ / 2 < 1 by linarith)).filter_mono
          nhdsWithin_le_nhds
      filter_upwards [hball, ht, self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with ρ hb ht hlt
      rintro ⟨y, hy, hyw⟩
      have hyv := hu.2 (hb hy) hv (hyw.trans hvw.symm)
      have hy : dist y (z ρ) < (1 - ρ) / 2 := hy
      have htri := dist_triangle v (z ρ) ξ
      rw [hzdist ρ hlt] at htri
      rw [hyv] at hy
      linarith
    · exact hball.mono fun ρ hb hm => h (image_mono hb hm)
  have hbound : ∀ᶠ ρ : ℝ in 𝓝[<] 1,
      (1 - ρ) * ‖deriv F (z ρ)‖ ≤ 8 * dist w (F (z ρ)) := by
    filter_upwards [hball, homit, self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)]
      with ρ hb ho hlt
    have hlt : ρ < 1 := hlt
    have hu' : UnivalentOn (disk (z ρ) ((1 - ρ) / 2)) F :=
      ⟨⟨Metric.isOpen_ball, fun y hy => hu.1.2 y (hb hy)⟩, hu.2.mono hb⟩
    have h := quarter F (z ρ) ((1 - ρ) / 2) (by linarith) hu'
    have hle : (1 - ρ) / 2 * ‖deriv F (z ρ)‖ / 4 ≤ dist w (F (z ρ)) :=
      le_of_not_gt (fun hlt' => ho (h hlt'))
    linarith
  have ht : Tendsto (fun ρ => 8 * dist w (F (z ρ))) (𝓝[<] 1) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (8 : ℝ))).mul ((tendsto_const_nhds (x := w)).dist hw)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    ((show ∀ᶠ ρ : ℝ in 𝓝[<] 1, ρ < 1 from self_mem_nhdsWithin).mono
      fun ρ hρ => mul_nonneg (sub_nonneg.mpr hρ.le) (norm_nonneg _)) hbound

theorem source_cap_radius_choice_conditional
    (henergy : source_cap_energy_type) (hlower : source_cap_lower_bound_type)
    (hsingle : cap_single_energy_type)
    (hstar : MStarBound.singular_candidate_set_countable_and_cutoff_bound_type) :
    source_cap_radius_choice_type := by
  classical
  intro c μ Γ U r m H F hcap ξ₀ hξ₀ s hs hs'
  dsimp only
  intro hu hd
  let E := unitDisk ∩ disk ξ₀ s
  obtain ⟨I, a, hI, hsec, hpos⟩ := sector_with_positive_angle hξ₀ hs hs'
  have hf : UnivalentOn E F := hu _ _ (henergy c μ Γ U r m H F hcap).1
  have hcommon := ae_source_common_bound henergy hlower hcap hξ₀ hs hs' hu hd hsec
  have havoid (v : ℂ) (hv : v ∈ singularCandidateSet c U r) (z : ℂ) (hz : z ∈ E) :
      F z ≠ v := by
    intro heq
    exact Set.disjoint_left.mp hcap.2.1.2.2 (mem_image_of_mem F hz.1)
      (heq ▸ subset_closure hv)
  have hn (z : ℂ) (hz : z ∈ E) : F z ≠ 0 :=
    havoid 0 (mem_insert _ _) z hz
  have hinv : UnivalentOn E (fun z => (F z)⁻¹) :=
    ⟨⟨hf.1.1, fun z hz => (hf.1.2 z hz).inv (hn z hz)⟩,
      fun x hx y hy h => hf.2 hx hy (inv_injective h)⟩
  -- The reciprocal truncation bound makes the original radial image bounded.
  have hbounded : ∀ᵐ θ ∂(volume.restrict (arcAngles I)), ∃ N : ℕ,
      ∀ ρ ∈ Ico a 1, ‖F (radialPoint ρ θ)‖ < N := by
    filter_upwards [ae_single_lower hsingle hsec hinv (fun z hz => inv_ne_zero (hn z hz)),
      ae_restrict_mem (measurable_arcAngles hsec.1)] with θ hθ hmem
    obtain ⟨b, hb, h⟩ := hθ
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / b)
    refine ⟨N, fun ρ hρ => lt_of_le_of_lt ?_ hN⟩
    have hpos : 0 < ‖F (radialPoint ρ θ)‖ :=
      norm_pos_iff.mpr (hn _ (hsec.2.2.2 _ hmem.2 _ hρ))
    have hle := h ρ hρ
    rw [norm_inv, inv_eq_one_div, le_div_iff₀ hpos] at hle
    exact (le_div_iff₀ hb).mpr (by simpa [mul_comm] using hle)
  have hfinite := ae_all_iff.mpr (fun N : ℕ => ae_radial_deriv_on_bounded_image hsec hf N)
  have hcount := (hstar c μ hcap.1.1).1 U r hcap.1.2.2.1
  have haway : ∀ᵐ θ ∂(volume.restrict (arcAngles I)),
      ∀ v ∈ singularCandidateSet c U r,
        ∃ b > 0, ∀ ρ ∈ Ico a 1, b ≤ ‖F (radialPoint ρ θ) - v‖ := by
    apply (ae_ball_iff hcount).mpr
    intro v hv
    refine ae_single_lower hsingle hsec
      ⟨⟨hf.1.1, fun z hz => (hf.1.2 z hz).sub_const v⟩, ?_⟩
      (fun z hz => sub_ne_zero.mpr (havoid v hv z hz))
    intro z hz y hy h
    exact hf.2 hz hy (sub_left_inj.mp h)
  have hgood : ∀ᵐ θ ∂(volume.restrict (arcAngles I)),
      direction θ ∈ I ∧ HasCommonRadialBound c U r H a (direction θ) ∧
        ∃ w ∉ singularCandidateSet c U r,
          Tendsto (fun ρ : ℝ => F (radialPoint ρ θ)) (𝓝[<] 1) (𝓝 w) := by
    filter_upwards [ae_restrict_mem (measurable_arcAngles hsec.1), hcommon, hbounded, hfinite,
      haway] with θ hθ hc hb hi hv
    obtain ⟨N, hN⟩ := hb
    obtain ⟨w, hw⟩ := tendsto_radial_of_integrable hsec hf hθ (hi N hN)
    refine ⟨hθ.2, hc, w, ?_, hw⟩
    intro hmem
    obtain ⟨b, hb, h⟩ := hv w hmem
    have hnorm : Tendsto (fun ρ => ‖F (radialPoint ρ θ) - w‖) (𝓝[<] 1) (𝓝 0) := by
      simpa using (hw.sub (tendsto_const_nhds (x := w))).norm
    have hend : ∀ᶠ ρ : ℝ in 𝓝[<] (1 : ℝ), ρ ∈ Ico a 1 := by
      filter_upwards [(eventually_gt_nhds hsec.2.2.1).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin (a := (1 : ℝ)) (s := Iio 1)] with ρ hρ hlt
      exact ⟨hρ.le, hlt⟩
    exact hb.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hnorm (hend.mono h))
  have : NeZero (volume.restrict (arcAngles I)) := ⟨fun h =>
    hpos (by simpa using
      congrArg (fun ν : Measure ℝ => ν univ) h)⟩
  obtain ⟨θ, hθ, hc, w, hwmem, hw⟩ := hgood.exists
  exact ⟨I, a, hI, hsec, hcommon, direction θ, hθ, hc, w, hwmem, hw,
    radial_deriv_decay (hI hθ) hf hw⟩

end YeChenExp

theorem _root_.«YeChenExp».«source_cap_radius_choice» : _root_.«Specs».«YeChenExp».«MRadiusChoice».«source_cap_radius_choice_type» :=
  @_root_.«YeChenExp».«source_cap_radius_choice_conditional» (@_root_.«YeChenExp».«source_cap_energy») (@_root_.«YeChenExp».«source_cap_lower_bound») (@_root_.«YeChenExp».«cap_single_energy») (@_root_.«YeChenExp».«singular_candidate_set_countable_and_cutoff_bound»)
