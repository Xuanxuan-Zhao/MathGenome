import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.GreenDecay
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.GreenBounds

open Set Filter Metric MeasureTheory D12Complex D12Complex.Chordal InnerProductSpace
open scoped ENNReal Topology BigOperators

noncomputable section

namespace YeChenII

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_eq_infDist boundary_pos boundary_le_dist hyperbolic_of_triple
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private sphericalDist_le_half_pi chordal_le_one exists_rotation_center dist_zero_infty
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private log_moment_of_power_bound chordal_pos_of_ne chordal_continuous
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.GreenBounds
open private harmonic_restrict green_nonnegative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential

attribute [local instance] sphericalSpace

local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance

local notation "sphereGreen" => GreenSpec.sphereGreen

private theorem dist_spherical (x y : S) : dist x y = DiskSpec.sphericalDist x y :=
  sphericalSpace_dist x y

private theorem disk_eq_ball (b : S) (r : ℝ) : sphericalDisk b r = ball b r := by
  ext z
  simp [DiskSpec.sphericalDisk, Metric.mem_ball, dist_spherical, dist_comm z b]

private theorem exists_antipode (b : S) : ∃ a : S, dist b a = Real.pi / 2 := by
  obtain ⟨c, u, _, hc⟩ := exists_rotation_center b
  refine ⟨rotationAt c u b sphereInfty, ?_⟩
  rw [dist_spherical]
  nth_rw 1 [← hc]
  exact ((rotationAt_isometry c u b).2 _ _).trans dist_zero_infty

private theorem frostman_singleton_null {μ : Measure S} {t α K : ℝ}
    (hα : 0 < α)
    (hμ : ∀ (z : S) (s : ℝ), 0 < s →
      μ (sphericalDisk z s) ≤ ENNReal.ofReal (K * (s / t) ^ α)) (z : S) :
    μ {z} = 0 := by
  have hcont : Continuous (fun s : ℝ => ENNReal.ofReal (K * (s / t) ^ α)) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      ((Real.continuous_rpow_const hα.le).comp (continuous_id.div_const t)))
  have hlim := hcont.continuousAt (x := 0)
  have hlim' : Tendsto (fun s : ℝ => ENNReal.ofReal (K * (s / t) ^ α))
      (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using hlim.tendsto.mono_left nhdsWithin_le_nhds
  have hle : ∀ᶠ s in 𝓝[Set.Ioi (0 : ℝ)] 0,
      μ {z} ≤ ENNReal.ofReal (K * (s / t) ^ α) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (measure_mono (by rw [disk_eq_ball, singleton_subset_iff]; exact mem_ball_self hs)).trans
      (hμ z s hs)
  exact le_antisymm (ge_of_tendsto hlim' hle) bot_le

private theorem log_scaled_chordal_integrable {μ : Measure S} [IsProbabilityMeasure μ]
    {t : ℝ} (ht : 0 < t) (z : S)
    (hne : ∀ᵐ w ∂μ, z ≠ w)
    (hm : Integrable (fun w => max (Real.log (t / chordal z w)) 0) μ) :
    Integrable (fun w => Real.log (t / chordal z w)) μ := by
  have hm' : Measurable (fun w => Real.log (t / chordal z w)) :=
    (measurable_const.div
      (chordal_continuous.comp (continuous_const.prodMk continuous_id)).measurable).log
  apply (hm.add (integrable_const |Real.log t|)).mono' hm'.aestronglyMeasurable
  filter_upwards [hne] with w hw
  simp only [Real.norm_eq_abs, Pi.add_apply]
  have hl := Real.log_le_log ht (show t ≤ t / chordal z w from
    (le_div_iff₀ (chordal_pos_of_ne hw)).mpr (mul_le_of_le_one_right ht.le (chordal_le_one z w)))
  apply abs_le.mpr
  constructor
  · have hh := neg_abs_le (Real.log t)
    linarith [le_max_right (Real.log (t / chordal z w)) 0]
  · linarith [le_max_left (Real.log (t / chordal z w)) 0, abs_nonneg (Real.log t)]

open private sphereContinuousOn harmonicAt_of_mem harmonic_on_of_local
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

/-- The logarithmic barrier also extends harmonically across the outer circle inside the domain. -/
private theorem greenBarrierWithContinuity {𝒰 : Set (Set S)} (hthick : IsUniformlyThick 𝒰) :
    ∃ t₀ M c₀ : ℝ, 0 < t₀ ∧ 0 < M ∧ 0 < c₀ ∧ c₀ < 1 ∧
      ∀ U ∈ 𝒰, ∀ b ∈ Uᶜ, ∀ t : ℝ, 0 < t → t < t₀ →
        ∃ a : S, sphericalDist b a = Real.pi / 2 ∧
        ∃ μ : Measure S, IsProbabilityMeasure μ ∧
          μ ((Uᶜ ∩ closure (sphericalDisk b t))ᶜ) = 0 ∧
          let v : S → ℝ := fun z =>
            M⁻¹ * ∫ w, Real.log (4 * t * chordal z a / chordal z w) ∂μ
          SphereHarmonicOn (U ∩ sphericalDisk b (12 * t)) v ∧
            (∀ z, v z ≤ 1) ∧
            (∀ z ∈ sphericalDisk b t, c₀ ≤ v z) ∧
            (∀ z, sphericalDist b z = 12 * t → v z ≤ 0) ∧
            (∀ z ∈ U, sphericalDist b z ≤ 12 * t → ContinuousAt v z) := by
  obtain ⟨r₀, α, K, hr₀, hα, _, hK, hF⟩ := uniformlyThick_complementFrostman hthick
  obtain ⟨_, _, _, _, hopen⟩ := hthick.2
  let L := K * (Real.pi / 2) ^ α / α
  let M := L + Real.log 4 + 1
  let c := Real.log (4 / 3) / M
  have hL : 0 < L := by dsimp [L]; positivity
  have hlog : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog' : Real.log (4 / 3) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hM : 0 < M := by dsimp [M]; linarith
  refine ⟨min r₀ (Real.pi / 72), M, c, lt_min hr₀ (by positivity), hM,
    div_pos hlog hM, (div_lt_one hM).mpr (by dsimp [M]; linarith), ?_⟩
  intro U hU b hb t ht ht₀
  have htπ : t < Real.pi / 72 := ht₀.trans_le (min_le_right ..)
  have ho := (hopen U hU).1
  obtain ⟨a, ha⟩ := exists_antipode b
  obtain ⟨μ, hp, hsupp, hmass⟩ := hF U hU b hb t ht (ht₀.trans_le (min_le_left ..))
  let := hp
  have hw : ∀ᵐ w ∂μ, w ∈ Uᶜ ∧ dist b w ≤ t := by
    filter_upwards [mem_ae_iff.mpr hsupp] with w hw
    refine ⟨hw.1, ?_⟩
    have h := hw.2
    rw [disk_eq_ball] at h
    have hh := closure_ball_subset_closedBall h
    exact (dist_comm b w).le.trans hh
  have hne (z : S) : ∀ᵐ w ∂μ, z ≠ w :=
    mem_ae_iff.mpr (by
      convert frostman_singleton_null hα hmass z using 2
      ext w
      simp [eq_comm])
  have hmoment (z : S) := log_moment_of_power_bound ht ht hα hK
    (show 0 < Real.pi / 2 by positivity)
    (by rw [mul_div_assoc, div_self ht.ne', mul_one]) hmass z
  let J (z w : S) := Real.log (t / chordal z w)
  have hiJ (z : S) : Integrable (J z) μ :=
    log_scaled_chordal_integrable ht z (hne z) (hmoment z).1
  let F (z w : S) := Real.log (4 * t * chordal z a / chordal z w)
  let v (z : S) := M⁻¹ * ∫ w, F z w ∂μ
  have hFae {z : S} (hza : z ≠ a) :
      F z =ᵐ[μ] (fun w => Real.log (4 * chordal z a) + J z w) := by
    filter_upwards [hne z] with w hn
    dsimp [F, J]
    rw [show 4 * t * chordal z a / chordal z w = (4 * chordal z a) * (t / chordal z w) by ring,
      Real.log_mul (by positivity [chordal_pos_of_ne hza]) (div_ne_zero ht.ne' (chordal_pos_of_ne hn).ne')]
  have hi (z : S) : Integrable (F z) μ := by
    by_cases hza : z = a
    · subst z
      simp [F, chordal_self]
    · exact ((integrable_const _).add (hiJ z)).congr (hFae hza).symm
  have hvformula (z : S) (hza : z ≠ a) :
      v z = M⁻¹ * (Real.log (4 * chordal z a) + ∫ w, J z w ∂μ) := by
    dsimp [v]
    rw [integral_congr_ae (hFae hza), integral_add (integrable_const _) (hiJ z)]
    simp [probReal_univ]
  have hHol : SphereHarmonicOn ((U ∪ ball a (Real.pi / 6)) \ {a}) v := by
    -- A neighborhood of the antipode carries no mass, so it can be included in the log-ratio domain.
    let W := U ∪ ball a (Real.pi / 6)
    have hW : IsOpen W := ho.union isOpen_ball
    have haW : a ∈ W := Or.inr (mem_ball_self (by positivity))
    have hμW : μ W = 0 := by
      rw [← compl_compl W, ← mem_ae_iff]
      filter_upwards [hw] with w hw
      rintro (h | h)
      · exact hw.1 h
      · have hh := dist_triangle b w a
        rw [ha, dist_comm w a] at hh
        rw [mem_ball, dist_comm] at h
        linarith [Real.pi_pos]
    have hH := (chordalLogRatio_harmonic hW haW hp hμW (-Real.log (4 * t))).1
    refine ⟨hH.1, fun coord => ?_⟩
    apply HarmonicRemovable.harmonicOn_congr (u := fun z =>
      (-M⁻¹) * ((-Real.log (4 * t)) +
        ∫ w, Real.log (chordal ((sphereCoordinate coord).symm z) w /
          chordal ((sphereCoordinate coord).symm z) a) ∂μ))
    · apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _
        (Harmonic.chartRegionOpen _ hH.1 coord)).mpr
      intro z hz
      exact (harmonicAt_of_mem (hH.2 coord) hz).const_smul (c := -M⁻¹)
    · intro z hz
      let p := (sphereCoordinate coord).symm z
      have hpa : p ≠ a := hz.2.2
      have he : (fun w => Real.log (chordal p w / chordal p a)) =ᵐ[μ]
          (fun w => Real.log t - Real.log (chordal p a) - J p w) := by
        filter_upwards [hne p] with w hw
        dsimp [J]
        rw [Real.log_div (chordal_pos_of_ne hw).ne' (chordal_pos_of_ne hpa).ne',
          Real.log_div ht.ne' (chordal_pos_of_ne hw).ne']
        ring
      change (-M⁻¹) * (-Real.log (4 * t) +
        ∫ w, Real.log (chordal p w / chordal p a) ∂μ) = v p
      rw [hvformula p hpa, integral_congr_ae he, integral_sub (integrable_const _) (hiJ p)]
      simp only [integral_const, probReal_univ, one_smul]
      rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) ht.ne',
        Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (chordal_pos_of_ne hpa).ne']
      ring
  have hsub {z : S} (hz : z ∈ U) (hd : dist b z ≤ 12 * t) :
      z ∈ (U ∪ ball a (Real.pi / 6)) \ {a} := by
    refine ⟨Or.inl hz, ?_⟩
    intro he
    have he' : z = a := he
    rw [he', ha] at hd
    linarith [Real.pi_pos]
  refine ⟨a, (dist_spherical b a).symm.trans ha, μ, hp, hsupp, ?_, ?_, ?_, ?_, ?_⟩
  · apply harmonic_restrict hHol
    · rw [disk_eq_ball]
      exact ho.inter isOpen_ball
    · intro z hz
      have hz' := hz.2
      rw [disk_eq_ball, mem_ball, dist_comm] at hz'
      exact hsub hz.1 hz'.le
  · intro z
    change v z ≤ 1
    by_cases hza : z = a
    · subst z
      simp [v, F, chordal_self]
    rw [hvformula z hza, inv_mul_le_iff₀ hM, mul_one]
    have hlogz := Real.log_le_log (mul_pos (by norm_num) (chordal_pos_of_ne hza))
      (show 4 * chordal z a ≤ 4 by linarith [chordal_le_one z a])
    have hbJ := integral_mono_ae (hiJ z) (hmoment z).1
      (Eventually.of_forall (fun w => le_max_left (J z w) 0))
    dsimp [M, L]
    linarith [(hmoment z).2]
  · intro z hz
    rw [disk_eq_ball, mem_ball] at hz
    have hza : dist z a > Real.pi / 3 := by linarith [dist_triangle b z a, dist_comm b z, Real.pi_pos]
    have hcza : (2 : ℝ) / 3 ≤ chordal z a := by
      have h := (sphericalChordalBounds z a).2.1
      rw [← dist_spherical] at h
      have hq := mul_le_mul_of_nonneg_left hza.le (show 0 ≤ 2 / Real.pi by positivity)
      rw [show 2 / Real.pi * (Real.pi / 3) = 2 / 3 by field_simp] at hq
      exact hq.trans h
    rw [show c = M⁻¹ * Real.log (4 / 3) by dsimp [c]; ring]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hM.le)
    have hh := integral_mono_ae (integrable_const (Real.log (4 / 3))) (hi z) ?_
    · simpa [probReal_univ] using hh
    · filter_upwards [hne z, hw] with w hn hw
      have hc := (sphericalChordalBounds z w).2.2
      rw [← dist_spherical] at hc
      have hcw : chordal z w ≤ 2 * t := by linarith [dist_triangle z b w]
      apply Real.log_le_log (by norm_num : 0 < (4 : ℝ) / 3)
      apply (le_div_iff₀ (chordal_pos_of_ne hn)).mpr
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hcza)]
  · intro z hz
    have hz' : dist b z = 12 * t := (dist_spherical b z).trans hz
    apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hM.le)
    apply integral_nonpos_of_ae
    filter_upwards [hw] with w hw
    have h := (sphericalChordalBounds z w).2.1
    rw [← dist_spherical] at h
    have hzw : 11 * t ≤ dist z w := by linarith [dist_triangle b w z, dist_comm w z]
    have h₁ := mul_le_mul_of_nonneg_left hzw (show 0 ≤ 2 / Real.pi by positivity)
    have h₂ : 4 * t < 2 / Real.pi * (11 * t) := by
      have hπ : (4 : ℝ) < 22 / Real.pi :=
        (lt_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four])
      calc
        4 * t < (22 / Real.pi) * t := mul_lt_mul_of_pos_right hπ ht
        _ = 2 / Real.pi * (11 * t) := by ring
    have hpw : 0 < chordal z w := by linarith [h₁.trans h, h₂]
    apply Real.log_nonpos (div_nonneg (by positivity [chordal_nonneg z a]) hpw.le)
    apply (div_le_one hpw).mpr
    exact (mul_le_of_le_one_right (by positivity) (chordal_le_one z a)).trans
      (h₂.le.trans (h₁.trans h))

  · intro z hz hd
    rw [← dist_spherical] at hd
    exact (sphereContinuousOn hHol z (hsub hz hd)).continuousAt (hHol.1.mem_nhds (hsub hz hd))

theorem uniformlyThick_greenBarrier : GreenDecaySpec.uniformlyThick_greenBarrier_type := by
  intro 𝒰 hthick
  obtain ⟨t₀, M, c₀, ht₀, hM, hc₀, hc₁, hb⟩ := greenBarrierWithContinuity hthick
  refine ⟨t₀, M, c₀, ht₀, hM, hc₀, hc₁, fun U hU b hb' t ht ht' => ?_⟩
  obtain ⟨a, ha, μ, hp, hs, hh, h₁, h₂, h₃, _⟩ := hb U hU b hb' t ht ht'
  exact ⟨a, ha, μ, hp, hs, hh, h₁, h₂, h₃⟩


open private cover_maps cover_has_preimage cover_coordinate_pair harmonic_finset_sum diskSum_boundary
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelSeries
open private offFiber_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelSeries
open private coordinate_exists from MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private chart_mem norm_lt_one_of_mem from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Harmonic

private theorem harmonic_cover_preimage {V W : Set S} {p : ℂ → S} {f : S → ℝ}
    (hp : IsPlaneSphereHolomorphicCover unitDisk V p) (hf : SphereHarmonicOn W f) :
    HarmonicOn (unitDisk ∩ p ⁻¹' W) (f ∘ p) := by
  have ho := ContinuousOn.isOpen_inter_preimage
    (fun z hz => (hp.1.2 z hz).1.continuousWithinAt) (isOpen_ball : IsOpen unitDisk) hf.1
  apply harmonic_on_of_local ho
  intro z hz
  obtain ⟨c, hc⟩ := coordinate_exists (p z)
  obtain ⟨N, _, _, hzN, _, _, _, hpN, _, hpair⟩ := cover_coordinate_pair hp hz.1 c hc
  let T := N ∩ (unitDisk ∩ p ⁻¹' W)
  have hT := hpair.1.1.inter ho
  refine ⟨T, ⟨hzN, hz⟩, HarmonicRemovable.harmonicOn_congr
    (Harmonic.harmonicPullback _ T _ (sphereCoordinate c ∘ p) (hf.2 c)
      ⟨hT, fun w hw => hpair.1.2 w hw.1⟩
      (fun w hw => chart_mem hw.2.2 (hpN hw.1).2)) ?_⟩
  intro w hw
  exact congrArg f ((sphereCoordinate c).left_inv (hpN hw.1).2)

private theorem finite_green_comparison {V U : Set S} {p : ℂ → S} {x b : S} {R Q : ℝ}
    {f : S → ℝ} (hp : IsPlaneSphereHolomorphicCover unitDisk V p) (hVU : V ⊆ U)
    (hR : R < dist b x) (hQ : 0 ≤ Q)
    (hf : SphereHarmonicOn (U ∩ ball b R) f) (h₁ : ∀ z, f z ≤ 1)
    (h₂ : ∀ z, dist b z = R → f z ≤ 0)
    (hc : ∀ z ∈ U, dist b z ≤ R → ContinuousAt f z)
    (s : Finset (KernelSeries.PoleFiber p x))
    (hs : ∀ z ∈ unitDisk, p z ∈ ball b R → (∑ a ∈ s, diskGreen a.val z) ≤ Q) :
    ∀ z ∈ unitDisk, p z ∈ ball b R →
      (∑ a ∈ s, diskGreen a.val z) ≤ Q * (1 - f (p z)) := by
  let O : Set ℂ := unitDisk ∩ p ⁻¹' ball b R
  let A (z : ℂ) := ∑ a ∈ s, diskGreen a.val z
  let F (z : ℂ) := A z - Q * (1 - f (p z))
  have hpc : ContinuousOn p unitDisk := fun z hz => (hp.1.2 z hz).1.continuousWithinAt
  have hO : IsOpen O := hpc.isOpen_inter_preimage (isOpen_ball : IsOpen unitDisk) (isOpen_ball : IsOpen (ball b R))
  have havoid {z : ℂ} (hz : dist b (p z) ≤ R) (a : KernelSeries.PoleFiber p x) : z ≠ a.val := by
    intro he
    rw [he, a.property.2] at hz
    exact hR.not_ge hz
  have hA : HarmonicOn O A := harmonic_finset_sum hO s (fun a _ =>
    HarmonicRemovable.harmonicOn_mono (Harmonic.diskGreenHarmonic _ a.property.1)
      hO (fun z hz => ⟨hz.1, havoid (by exact (dist_comm b (p z)).le.trans (le_of_lt hz.2)) a⟩))
  have hf' := harmonic_cover_preimage hp hf
  have hF : HarmonicOn O F := by
    apply (HarmonicFoundation.harmonicOn_iff_harmonicOnNhd _ _ hO).mpr
    intro z hz
    have hh := harmonicAt_of_mem hf' (show z ∈ unitDisk ∩ p ⁻¹' (U ∩ ball b R) from
      ⟨hz.1, hVU (cover_maps hp hz.1), hz.2⟩)
    exact (harmonicAt_of_mem hA hz).sub (((harmonicAt_const 1).sub hh).const_smul (c := Q))
  -- Inside the covering disk, the boundary comparison comes from continuity and the outer sign.
  -- At its unit circle, the finite sum tends uniformly to zero.
  have hlim : BoundaryLimsupLE O F 0 := by
    intro ξ hξ ε hε
    have hξ' : ξ ∈ closure O ∧ ξ ∉ O := by
      rw [hO.frontier_eq] at hξ
      exact hξ
    have hB : ∀ᶠ z in 𝓝[O] ξ, F z ≤ ε := by
      by_cases hD : ξ ∈ unitDisk
      · have : (𝓝[O] ξ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hξ'.1
        have hpa := (hp.1.2 ξ hD).1.continuousWithinAt.continuousAt
          ((isOpen_ball : IsOpen unitDisk).mem_nhds hD)
        have hd : dist b (p ξ) ≤ R := by
          have hdist : ContinuousAt (fun z => dist b (p z)) ξ := continuousAt_const.dist hpa
          apply le_of_tendsto (hdist.tendsto.mono_left (nhdsWithin_le_nhds (s := O)))
          filter_upwards [self_mem_nhdsWithin (s := O)] with z hz
          exact (dist_comm b (p z)).le.trans (le_of_lt (show dist (p z) b < R from hz.2))
        have hde : dist b (p ξ) = R := le_antisymm hd (le_of_not_gt fun h =>
          hξ'.2 ⟨hD, by simpa only [mem_preimage, mem_ball, dist_comm] using h⟩)
        have hAc : ContinuousAt A ξ := by
          have hOpen := offFiber_open (x := x) hp
          have hAs := harmonic_finset_sum hOpen s (fun a _ =>
            HarmonicRemovable.harmonicOn_mono (Harmonic.diskGreenHarmonic a.val a.property.1)
              hOpen (fun w hw => ⟨hw.1, fun he => hw.2 ((congrArg p he).trans a.property.2)⟩))
          exact (harmonicAt_of_mem hAs ⟨hD, fun h => hR.not_ge (by rwa [h] at hd)⟩).1.continuousAt
        have hAS : A ξ ≤ Q := by
          apply le_of_tendsto (hAc.tendsto.mono_left (nhdsWithin_le_nhds (s := O)))
          filter_upwards [self_mem_nhdsWithin] with z hz
          exact hs z hz.1 hz.2
        have hFc : ContinuousAt F ξ :=
          hAc.sub (continuousAt_const.mul (continuousAt_const.sub
            ((hc (p ξ) (hVU (cover_maps hp hD)) hd).comp hpa)))
        have hFξ : F ξ ≤ 0 := by
          dsimp [F]
          have hprod := mul_le_mul_of_nonneg_left (h₂ (p ξ) hde) hQ
          linarith
        exact nhdsWithin_le_nhds (hFc (Iic_mem_nhds (hFξ.trans_lt hε)))
      · have hξC := closure_minimal
          (show O ⊆ closedBall (0 : ℂ) 1 from fun _ hz => ball_subset_closedBall hz.1)
          isClosed_closedBall hξ'.1
        have hξle : ‖ξ‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hξC
        have hξn : ‖ξ‖ = 1 := le_antisymm hξle (le_of_not_gt fun h =>
          hD (by simpa only [unitDisk, DiskSpec.unitDisk, DiskSpec.disk, mem_ball, dist_zero_right] using h))
        obtain ⟨r, hr, hrB⟩ := diskSum_boundary s
          (fun a : KernelSeries.PoleFiber p x => a.val) (fun a _ => a.property.1) hε
        filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (continuous_norm.continuousAt (Ioi_mem_nhds (hξn ▸ hr)))] with z hz hzn
        have hpos := mul_nonneg hQ (sub_nonneg.mpr (h₁ (p z)))
        have hbound := hrB z hz.1 hzn
        dsimp [F, A]
        linarith
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hB
    exact ⟨δ, hδ, fun z hz hd => by
      rw [zero_add]
      exact hsub ⟨hd, hz⟩⟩
  intro z hz hzp
  have hh := BoundaryMaximum.harmonic_boundary_maximum O F 0
    ((show Bornology.IsBounded (ball (0 : ℂ) 1) from isBounded_ball).subset (fun _ hw => hw.1)) hF hlim z ⟨hz, hzp⟩
  exact sub_nonpos.mp hh

theorem uniformlyThick_greenContraction : GreenDecaySpec.uniformlyThick_greenContraction_type := by
  intro 𝒰 hthick
  obtain ⟨t₀, M, c₀, ht₀, _, hc₀, hc₁, hB⟩ := greenBarrierWithContinuity hthick
  obtain ⟨_, _, _, _, _, _, _, _, hG, hfar⟩ := uniformlyThick_greenBounds hthick
  obtain ⟨σ, hσ, htriple⟩ := hthick.1
  refine ⟨t₀, c₀, ht₀, hc₀, hc₁, ?_⟩
  intro U hU x hx b hb t ht ht' hdist
  rw [← dist_spherical] at hdist
  rw [disk_eq_ball, disk_eq_ball]
  let R := 12 * t
  let Q := sSup (sphereGreen U x '' ball b R)
  have hg := (hG U hU x hx).1
  have hhyper := hyperbolic_of_triple hg.1 hσ (htriple U hU)
  have hr := boundary_pos hg.1 ⟨b, hb⟩ hx
  let τ := (dist b x - R) / boundaryDistance U x
  obtain ⟨Cτ, _, hCτ⟩ := hfar τ (div_pos (sub_pos.mpr hdist) hr)
  have hQbd : BddAbove (sphereGreen U x '' ball b R) := by
    refine ⟨Cτ, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    apply hCτ U hU x hx z
    rw [← dist_spherical]
    have h := (show dist z b < R from hz)
    have ht := dist_triangle b z x
    rw [dist_comm b z, dist_comm z x] at ht
    dsimp [τ]
    rw [div_mul_cancel₀ _ hr.ne']
    linarith
  have hQ₀ : 0 ≤ Q := (green_nonnegative U x b).trans
    (le_csSup hQbd ⟨b, mem_ball_self (by dsimp [R]; positivity), rfl⟩)
  obtain ⟨a, _, μ, _, _, hh, h₁, h₂, h₃, hc⟩ := hB U hU b hb t ht ht'
  let f : S → ℝ := fun z => M⁻¹ * ∫ w, Real.log (4 * t * chordal z a / chordal z w) ∂μ
  let V := connectedComponentIn U x
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hC : IsConnected V := isConnected_connectedComponentIn_iff.mpr hx
  obtain ⟨p, hp'⟩ := hhyper.2 x hx
  have hp := hp'.2.1
  have hxp := (sphereGreen_isLeast hg).1
  let g := sphereGreen U x
  have hMaj : KernelSeries.IsLogPoleMajorant V x g :=
    ⟨hxp.2.2.1, hxp.2.2.2.1, fun z hz => (hxp.2.2.2.2 z hz).le⟩
  obtain ⟨_, hLeast, hSeries⟩ := KernelSeries.green_eq_fiber_sum hC hxV hp hMaj
  have hGsum (z : ℂ) (hz : z ∈ unitDisk) (hne : p z ≠ x) :
      g (p z) = ∑' a : KernelSeries.PoleFiber p x, diskGreen a.val z :=
    (sphereGreen_eqOn_of_isLeast hg hLeast ⟨cover_maps hp hz, hne⟩).trans (hSeries z hz hne)
  have hne {z : ℂ} (hz : p z ∈ ball b R) : p z ≠ x := by
    intro he
    have h := (show dist (p z) b < R from hz)
    rw [he, dist_comm] at h
    exact (lt_irrefl _) (h.trans hdist)
  have hs (z : ℂ) (hz : z ∈ unitDisk) (hzp : p z ∈ ball b R) :
      Summable fun a : KernelSeries.PoleFiber p x => diskGreen a.val z :=
    (KernelSeries.kernel_convergence hxV hp hMaj).1 z ⟨hz, hne hzp⟩
  have hfin (s : Finset (KernelSeries.PoleFiber p x)) (z : ℂ) (hz : z ∈ unitDisk)
      (hzp : p z ∈ ball b R) : (∑ a ∈ s, diskGreen a.val z) ≤ Q := by
    have hle := KernelSeries.finiteSum_le_majorant hxV hp hMaj s z hz (hne hzp)
    exact hle.trans (le_csSup hQbd ⟨p z, hzp, rfl⟩)
  change sSup (g '' ball b t) ≤ (1 - c₀) * Q
  apply csSup_le (show (g '' ball b t).Nonempty from ⟨g b, ⟨b, mem_ball_self ht, rfl⟩⟩)
  rintro _ ⟨y, hy, rfl⟩
  by_cases hyV : y ∈ V
  · obtain ⟨z, hz, hzy⟩ := cover_has_preimage hp hyV
    have hyR : p z ∈ ball b R := by rw [hzy]; exact ball_subset_ball (by dsimp [R]; linarith) hy
    have hcomp (s : Finset (KernelSeries.PoleFiber p x)) :=
      finite_green_comparison hp (connectedComponentIn_subset U x) hdist hQ₀
        (by simpa only [disk_eq_ball] using hh) h₁ (fun w hw => h₃ w ((dist_spherical b w).symm.trans hw))
        (fun w hw hd => hc w hw ((dist_spherical b w).symm.trans_le hd))
        s (hfin s) z hz hyR
    have hsum := le_of_tendsto' (hs z hz hyR).hasSum hcomp
    rw [← hGsum z hz (hne hyR), hzy] at hsum
    have hf : c₀ ≤ f y := h₂ y (by simpa only [disk_eq_ball] using hy)
    calc
      g y ≤ Q * (1 - f y) := hsum
      _ ≤ (1 - c₀) * Q := by
        rw [mul_comm Q]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_left hf 1) hQ₀
  · have he : g y = 0 := sphereGreen_eq_zero (fun h => hyV h.1)
    rw [he]
    exact mul_nonneg (sub_nonneg.mpr hc₁.le) hQ₀

private theorem iterate_green_contraction {q R K : ℝ} (hq : 0 ≤ q) {H : ℝ → ℝ}
    (hstep : ∀ t : ℝ, 0 < t → 12 * t ≤ R → H t ≤ q * H (12 * t))
    (hbound : ∀ t : ℝ, 0 < t → t ≤ R → H t ≤ K) :
    ∀ (n : ℕ) (t : ℝ), 0 < t → 12 ^ n * t ≤ R → H t ≤ q ^ n * K := by
  intro n
  induction n with
  | zero =>
    intro t ht h
    simp only [pow_zero, one_mul] at h ⊢
    exact hbound t ht h
  | succ n ih =>
    intro t ht h
    have h' : (12 : ℝ) ^ n * (12 * t) ≤ R := by rw [pow_succ, mul_assoc] at h; exact h
    have h'' : 12 * t ≤ (12 : ℝ) ^ n * (12 * t) :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    calc
      H t ≤ q * H (12 * t) := hstep t ht (h''.trans h')
      _ ≤ q * (q ^ n * K) := mul_le_mul_of_nonneg_left (ih (12 * t) (by positivity) h') hq
      _ = q ^ (n + 1) * K := by rw [pow_succ]; ring

private theorem uniformlyThick_greenPower {𝒰 : Set (Set S)} (hthick : IsUniformlyThick 𝒰) :
    ∃ C ν : ℝ, 0 < C ∧ 0 < ν ∧
      ∀ U ∈ 𝒰, ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
        let r := min (boundaryDistance U x) (boundaryDistance U y)
        let d := sphericalDist x y
        4 * r ≤ d → sphereGreen U x y ≤ C * (r / d) ^ ν := by
  obtain ⟨t₀, c, ht₀, hc, hc₁, hcontract⟩ := uniformlyThick_greenContraction hthick
  obtain ⟨_, _, _, _, _, _, _, _, hG, hfar⟩ := uniformlyThick_greenBounds hthick
  obtain ⟨K, hK, hKfar⟩ := hfar (1 / 4) (by norm_num)
  obtain ⟨σ, hσ, htrip⟩ := hthick.1
  let q := 1 - c
  have hq : 0 < q := sub_pos.mpr hc₁
  have hq₁ : q < 1 := by dsimp [q]; linarith
  let ν := -Real.log q / Real.log 12
  have hν : 0 < ν := div_pos (neg_pos.mpr (Real.log_neg hq hq₁)) (Real.log_pos (by norm_num))
  have hqeq : (12 : ℝ) ^ (-ν) = q := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have hlog : Real.log (12 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have he : Real.log (12 : ℝ) * (-ν) = Real.log q := by dsimp [ν]; field_simp
    rw [he, Real.exp_log hq]
  let κ := min (1 / 4) (t₀ / Real.pi)
  have hκ : 0 < κ := lt_min (by norm_num) (by positivity)
  let C := K * (24 / κ) ^ ν
  have hC : 0 < C := by dsimp [C]; positivity
  have hmain (U : Set S) (hU : U ∈ 𝒰) (x : S) (hx : x ∈ U) (y : S) (hy : y ∈ U)
      (hxy : x ≠ y) (hsep : 4 * boundaryDistance U y ≤ dist x y) :
      sphereGreen U x y ≤ C * (boundaryDistance U y / dist x y) ^ ν := by
    let r := boundaryDistance U y
    let d := dist x y
    -- All comparison disks of radius at most R stay a definite distance from the pole.
    let R := min (d / 4) (t₀ / 2)
    have hd : 0 < d := dist_pos.mpr hxy
    have hR : 0 < R := lt_min (by positivity) (by positivity)
    have hRd : R ≤ d / 4 := min_le_left ..
    have hRt : R ≤ t₀ / 2 := min_le_right ..
    have hκR : κ * d ≤ R := by
      apply le_min
      · have h := mul_le_mul_of_nonneg_right (min_le_left (1 / 4) (t₀ / Real.pi)) hd.le
        linarith
      · have hh := sphericalDist_le_half_pi x y
        rw [← dist_spherical] at hh
        calc
          κ * d ≤ (t₀ / Real.pi) * d :=
            mul_le_mul_of_nonneg_right (min_le_right ..) hd.le
          _ ≤ (t₀ / Real.pi) * (Real.pi / 2) :=
            mul_le_mul_of_nonneg_left hh (by positivity)
          _ = t₀ / 2 := by field_simp
    have ho := (hG U hU y hy).1.1
    obtain ⟨a, ha, _⟩ := htrip U hU
    have hr := boundary_pos ho ⟨a, ha⟩ hy
    obtain ⟨b, hb, hby⟩ := ho.isClosed_compl.isCompact.exists_infDist_eq_dist ⟨a, ha⟩ y
    rw [← boundary_eq_infDist] at hby
    have hbxy : d ≤ dist b x + r := by
      have h := dist_triangle x b y
      rw [dist_comm x b, dist_comm b y, ← hby] at h
      exact h
    have hδ : boundaryDistance U x ≤ d + r := by
      have h := dist_triangle x y b
      rw [← hby] at h
      exact (boundary_le_dist hb).trans ((dist_spherical x b).symm.trans_le h)
    let H (t : ℝ) := sSup (sphereGreen U x '' ball b t)
    have hfar' (z : S) (hz : d / 2 ≤ dist x z) : sphereGreen U x z ≤ K := by
      apply hKfar U hU x hx
      rw [← dist_spherical]
      change 4 * r ≤ d at hsep
      linarith
    have hball (t : ℝ) (ht : t ≤ R) (z : S) (hz : z ∈ ball b t) : sphereGreen U x z ≤ K := by
      apply hfar'
      have htri := dist_triangle b z x
      rw [dist_comm z x, dist_comm b z] at htri
      have hz' : dist z b < t := hz
      change 4 * r ≤ d at hsep
      linarith
    have hbound (t : ℝ) (ht : 0 < t) (htR : t ≤ R) : H t ≤ K := by
      apply csSup_le (show (sphereGreen U x '' ball b t).Nonempty from ⟨_, b, mem_ball_self ht, rfl⟩)
      rintro _ ⟨z, hz, rfl⟩
      exact hball t htR z hz
    have hstep (t : ℝ) (ht : 0 < t) (htr : 12 * t ≤ R) : H t ≤ q * H (12 * t) := by
      have htx : 12 * t < dist b x := by
        change 4 * r ≤ d at hsep
        linarith
      have hsmall : t < t₀ := by linarith
      simpa only [disk_eq_ball, ← dist_spherical] using
        hcontract U hU x hx b hb t ht hsmall (htx.trans_le (dist_spherical b x).le)
    have hrescale : K * (24 * r / (κ * d)) ^ ν = C * (r / d) ^ ν := by
      have he : 24 * r / (κ * d) = (24 / κ) * (r / d) := by ring
      rw [he, Real.mul_rpow (by positivity) (by positivity)]
      dsimp [C]
      ring
    by_cases hsmall : 2 * r ≤ R
    · -- The first scale exceeding R identifies the last admissible scale.
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (R / (2 * r)) (show (1 : ℝ) < 12 by norm_num)
      have hex : ∃ n : ℕ, R < (12 : ℝ) ^ n * (2 * r) :=
        ⟨m, (div_lt_iff₀ (by positivity)).mp hm⟩
      let j := Nat.find hex
      have hj : R < (12 : ℝ) ^ j * (2 * r) := Nat.find_spec hex
      have hjpos : 0 < j := by
        apply Nat.pos_of_ne_zero
        intro he
        rw [he, pow_zero, one_mul] at hj
        exact hsmall.not_gt hj
      let n := j - 1
      have hn : n < j := Nat.sub_lt hjpos (by decide)
      have hn' : n + 1 = j := Nat.sub_add_cancel hjpos
      have hnr : (12 : ℝ) ^ n * (2 * r) ≤ R :=
        le_of_not_gt (Nat.find_min hex hn)
      have hyb : y ∈ ball b (2 * r) := by
        change dist y b < 2 * r
        rw [← hby]
        linarith
      have hLe : sphereGreen U x y ≤ H (2 * r) :=
        le_csSup ⟨K, by
          rintro _ ⟨z, hz, rfl⟩
          exact hball (2 * r) hsmall z hz⟩ ⟨y, hyb, rfl⟩
      have hqpower : q ^ n = ((12 : ℝ) ^ n)⁻¹ ^ ν := by
        rw [← hqeq, ← Real.rpow_neg_eq_inv_rpow,
          ← Real.rpow_natCast_mul (by norm_num : 0 ≤ (12 : ℝ)),
          ← Real.rpow_natCast (12 ^ (-ν)) n,
          ← Real.rpow_mul (by norm_num : 0 ≤ (12 : ℝ))]
        rw [mul_comm (-ν)]
      have hrat : ((12 : ℝ) ^ n)⁻¹ ≤ 24 * r / (κ * d) := by
        rw [← hn', pow_succ] at hj
        have hpos : 0 < κ * d := mul_pos hκ hd
        apply (le_div_iff₀ hpos).mpr
        calc
          ((12 : ℝ) ^ n)⁻¹ * (κ * d) ≤ ((12 : ℝ) ^ n)⁻¹ * R :=
            mul_le_mul_of_nonneg_left hκR (by positivity)
          _ ≤ 24 * r := by
            have hh : R ≤ (12 : ℝ) ^ n * (24 * r) := by linarith
            exact (inv_mul_le_iff₀ (by positivity)).2 hh
      calc
        sphereGreen U x y ≤ H (2 * r) := hLe
        _ ≤ q ^ n * K := iterate_green_contraction hq.le hstep hbound n _ (by positivity) hnr
        _ ≤ K * (24 * r / (κ * d)) ^ ν := by
          rw [hqpower, mul_comm K]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) hrat hν.le) hK.le
        _ = C * (r / d) ^ ν := hrescale
    · have hrat : 1 ≤ 24 * r / (κ * d) := by
        apply (le_div_iff₀ (mul_pos hκ hd)).mpr
        linarith
      calc
        sphereGreen U x y ≤ K := hfar' y (by dsimp [d]; linarith [dist_nonneg (x := x) (y := y)])
        _ ≤ K * (24 * r / (κ * d)) ^ ν :=
          le_mul_of_one_le_right hK.le (Real.one_le_rpow hrat hν.le)
        _ = C * (r / d) ^ ν := hrescale
  refine ⟨C, ν, hC, hν, fun U hU x hx y hy hxy hsep => ?_⟩
  rw [← dist_spherical] at hsep ⊢
  by_cases h : boundaryDistance U y ≤ boundaryDistance U x
  · rw [min_eq_right h] at hsep ⊢
    exact hmain U hU x hx y hy hxy hsep
  · rw [min_eq_left (le_of_not_ge h)] at hsep ⊢
    have hGsymm := (sphereGreenSymmetric
      (hyperbolic_of_triple (hG U hU x hx).1.1 hσ (htrip U hU)) hx hy (hG U hU x hx).1).2
    rw [hGsymm, dist_comm]
    exact hmain U hU y hy x hx hxy.symm (by rwa [dist_comm])

theorem uniformlyThick_greenDecay : GreenDecaySpec.uniformlyThick_greenDecay_type := by
  intro 𝒰 hthick
  obtain ⟨C, ν, hC, hν, hD⟩ := uniformlyThick_greenPower hthick
  obtain ⟨_, _, _, _, hUopen⟩ := hthick.2
  refine ⟨⟨C, ν, hC, hν, hD⟩, ?_, ?_⟩
  · intro U hU x hx b hb
    have ho := (hUopen U hU).1
    have hbU : b ∈ Uᶜ := ((ho.frontier_eq ▸ hb) : b ∈ closure U \ U).2
    have hxb : x ≠ b := fun h => hbU (h ▸ hx)
    let d := dist x b
    have hd : 0 < d := dist_pos.mpr hxb
    have hlim : Tendsto (fun z : S => C * (dist b z / (d / 2)) ^ ν) (𝓝 b) (𝓝 0) := by
      have hf : Continuous (fun z : S => C * (dist b z / (d / 2)) ^ ν) :=
        continuous_const.mul ((Real.continuous_rpow_const hν.le).comp
          ((continuous_const.dist continuous_id).div_const _))
      simpa [Real.zero_rpow hν.ne'] using hf.tendsto b
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall (green_nonnegative U x))
    filter_upwards [ball_mem_nhds b (show 0 < d / 10 by positivity)] with y hy
    by_cases hyU : y ∈ U
    · have hyb : dist y b < d / 10 := hy
      have hxy : d / 2 ≤ dist x y := by linarith [dist_triangle x y b]
      have hyx : x ≠ y := dist_pos.mp ((half_pos hd).trans_le hxy)
      have hr := boundary_le_dist (x := y) hbU
      rw [← dist_spherical] at hr
      have hsep : 4 * min (boundaryDistance U x) (boundaryDistance U y) ≤ sphericalDist x y := by
        rw [← dist_spherical]
        linarith [min_le_right (boundaryDistance U x) (boundaryDistance U y)]
      refine (hD U hU x hx y hyU hyx hsep).trans ?_
      apply mul_le_mul_of_nonneg_left _ hC.le
      apply Real.rpow_le_rpow
      · rw [← dist_spherical]
        exact div_nonneg (le_min (boundary_pos ho ⟨b, hbU⟩ hx).le
          (boundary_pos ho ⟨b, hbU⟩ hyU).le) dist_nonneg
      · rw [← dist_spherical, dist_comm b y]
        exact div_le_div₀ dist_nonneg ((min_le_right ..).trans hr) (half_pos hd) hxy
      · exact hν.le
    · rw [sphereGreen_eq_zero (fun h => hyU (connectedComponentIn_subset U x h.1))]
      positivity
  · intro χ hχ
    let B := (C / χ) ^ ν⁻¹
    have hB : 0 < B := by dsimp [B]; positivity
    refine ⟨max 4 B, by positivity, ?_⟩
    intro U hU x hx y hy hg
    have hxy : x ≠ y := by
      intro he
      subst y
      have he : sphereGreen U x x = 0 := sphereGreen_eq_zero (fun h => h.2 rfl)
      rw [he] at hg
      linarith
    let r := min (boundaryDistance U x) (boundaryDistance U y)
    let d := sphericalDist x y
    have hd : 0 < d := by dsimp [d]; rw [← dist_spherical]; exact dist_pos.mpr hxy
    have hr : 0 ≤ r := by
      obtain ⟨_, _, htr⟩ := hthick.1
      obtain ⟨b, hb, _⟩ := htr U hU
      exact le_min (boundary_pos (hUopen U hU).1 ⟨b, hb⟩ hx).le
        (boundary_pos (hUopen U hU).1 ⟨b, hb⟩ hy).le
    change d ≤ max 4 B * r
    by_contra! h
    have hsep : 4 * r ≤ d := (mul_le_mul_of_nonneg_right (le_max_left 4 B) hr).trans h.le
    have hbr : B * r ≤ d := (mul_le_mul_of_nonneg_right (le_max_right 4 B) hr).trans h.le
    have hrat : r / d ≤ B⁻¹ := by
      apply (div_le_iff₀ hd).mpr
      exact (le_inv_mul_iff₀ hB).mpr (by simpa using hbr)
    have hpow := Real.rpow_le_rpow (div_nonneg hr hd.le) hrat hν.le
    rw [Real.inv_rpow hB.le, show B ^ ν = C / χ from
      Real.rpow_inv_rpow (div_nonneg hC.le hχ.le) hν.ne'] at hpow
    have hh := (hD U hU x hx y hy hxy hsep).trans (mul_le_mul_of_nonneg_left hpow hC.le)
    have he : C * (C / χ)⁻¹ = χ := by field_simp
    rw [he] at hh
    exact (hg.trans_le hh).false

end YeChenII
