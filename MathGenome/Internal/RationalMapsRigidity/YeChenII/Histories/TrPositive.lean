import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Mergers
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.TrPositive
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRegularSource

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Mergers
open Set Filter Function Metric
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open DiskSpec (S UnitPhase A disk sphericalDisk)
open GermSpec (Model Holomorphic derivativeNorm coordinateMap)
open HiRescaledSpec Classical
open HiPatchesSpec (regularSource)
open HistorySpec (HistoryCriticalPoint)
open LimitSpec (FreeUltrafilter freeFilter chartInverse ScaleIsBigO)
open RatdefsSpec (Rat ratIterate)
open TrDefWitnessSpec (StrongWitness)
open CompactConvergenceSpec (HolomorphicConvergence coordinateDomain)
open TrPositiveSpec

open private rescaledKernel_domain rescaledLimit_nonconstant plane_holomorphic_analytic
  full_prefix_limit prefix_holomorphic terminalChart_injective physicalChart_holomorphic
  physicalChart_injective rescaled_prefix_link derivative_regular_degree
  positive_target_radius_tendsto eventual_tendsto_apply from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Relation
open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private sphericalDist_triangle sphericalDist_comm sphericalDist_nonneg
  sphericalDisk_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

variable {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : HiRescaledSpec.RescaledHistory f u}

private theorem regular_zeros (hp : IsPositiveRescaledHistory h)
    (hqc : h.q ∈ DegreeDefsSpec.criticalSet univ f.val) :
    ∀ z ∈ h.kernel, h.F z = 0 → deriv h.F z ≠ 0 := by
  intro z hz hzero
  have hF := hp.1.2.2.2.2.2.2.1.1
  have ha := plane_holomorphic_analytic hF
  obtain ⟨a, haB, b, hbB, hab⟩ := hp.1.2.2.2.2.2.2.2.1
  have hne : ∃ w ∈ h.kernel, h.F w ≠ 0 := by
    by_cases hfa : h.F a = 0
    · exact ⟨b, hbB, fun hfb => hab (hfa.trans hfb.symm)⟩
    · exact ⟨a, haB, hfa⟩
  obtain ⟨w, hw, hw0⟩ := hne
  have hfin := ha.analyticOrderAt_ne_top_of_isPreconnected
    (rescaledKernel_domain hp.1).2.isPreconnected hw hz (fun he =>
      hw0 ((show ∀ᶠ t in 𝓝 w, h.F t = 0 from analyticOrderAt_eq_top.mp he).self_of_nhds))
  have he : (analyticOrderNatAt h.F z : ℕ∞) = analyticOrderAt h.F z :=
    ENat.natCast_toNat hfin
  have hbound := rescaledPositiveLimit_extraDegree hp z hz hzero
  have hcritical : 1 < DegreeDefsSpec.localDegree f.val h.q := hqc.2
  intro hd
  have htwo : (2 : ℕ∞) ≤ analyticOrderAt h.F z :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (n := 2) (ha z hz)).2 (by
      intro k hk
      have hk' : k = 0 ∨ k = 1 := by omega
      rcases hk' with rfl | rfl
      · simpa using hzero
      · simpa using hd)
  rw [← he] at htwo
  have hk : 2 ≤ analyticOrderNatAt h.F z := by exact_mod_cast htwo
  have hl := Nat.mul_le_mul (show 2 ≤ DegreeDefsSpec.localDegree f.val h.q by omega) hk
  omega

private theorem target_degree_two (hp : IsPositiveRescaledHistory h)
    (hqc : h.q ∈ DegreeDefsSpec.criticalSet univ f.val) {z : ℂ} (hz : z ∈ h.kernel)
    (hzero : h.F z = 0) (hreg : deriv h.F z ≠ 0) :
    DegreeDefsSpec.localDegree f.val h.q = 2 := by
  have ha := plane_holomorphic_analytic hp.1.2.2.2.2.2.2.1.1 z hz
  have ho : analyticOrderNatAt h.F z = 1 := by
    simp [analyticOrderNatAt, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hreg]
  have hh := rescaledPositiveLimit_extraDegree hp z hz hzero
  rw [ho, mul_one] at hh
  have hl : 1 < DegreeDefsSpec.localDegree f.val h.q := hqc.2
  omega

private theorem full_history_convergence (hp : IsPositiveRescaledHistory h) :
    HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (h.prefixDomain 0) (h.prefix 0) h.kernel h.F :=
  ⟨(rescaledKernel_domain hp.1).1,
    (terminalChart_injective hp.1).mono fun _ hi => prefix_holomorphic 0 hi,
    full_prefix_limit hp.1⟩

private theorem physical_chart_derivative (c : SphereCoordinate) (ω : UnitPhase)
    (p : S) (hp : p ∈ (sphereCoordinate c).source) (r : ℝ) (hr : 0 < r) (z : ℂ) :
    derivativeNorm (M := .plane) (N := .sphere) (A c ω p r) z =
      r / (1 + r ^ 2 * ‖z‖ ^ 2) := by
  -- Restrict the metric derivative to the real line through the chart point.
  let g := fun t : ℝ => z + t • (1 : ℂ)
  have hg : HasDerivAt g (1 : ℂ) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add z using 1 <;> simp [g]
  have hg0 : g 0 = z := by simp [g]
  have ht : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝[≠] z) := by
    apply tendsto_nhdsWithin_iff.2
    refine ⟨hg0 ▸ hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    change t ≠ 0 at ht
    change z + t • (1 : ℂ) ≠ z
    simpa [Complex.real_smul] using (show (t : ℂ) ≠ 0 by exact_mod_cast ht)
  have hd := (Germs.derivative_norm_distance_limit (M := .plane) (N := .sphere)
    (physicalChart_holomorphic c ω p r) (mem_univ z)).comp ht
  have hs := physicalChartSpeed c ω p hp r hr g 0 1 hg
  simp only [hg0, norm_one, mul_one] at hs
  refine tendsto_nhds_unique (?_ : Tendsto _ _ _) hs
  apply hd.congr'
  filter_upwards with t
  have he : dist (g t) z = |t - 0| := by
    rw [Complex.dist_eq]
    simp [g, Complex.real_smul, Complex.norm_real]
  simp only [Function.comp_apply, GermSpec.distance, he]

private theorem arctan_scale_lower (hr : Tendsto h.r (freeFilter u) (𝓝 0))
    (hrpos : ∀ᶠ n in freeFilter u, 0 < h.r n) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in freeFilter u, h.r n * (a / 2) ≤ Real.arctan (h.r n * a) := by
  have hlim : Tendsto (fun x : ℝ => Real.arctan x / x) (𝓝[≠] 0) (𝓝 1) := by
    have hh : HasDerivAt Real.arctan 1 0 := by simpa using Real.hasDerivAt_arctan (0 : ℝ)
    simpa only [zero_add, Real.arctan_zero, sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm] using
      hh.tendsto_slope_zero
  have hsmall : Tendsto (fun n => h.r n * a) (freeFilter u) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.2
    exact ⟨by simpa using hr.mul_const a,
      hrpos.mono fun _ hn => (mul_pos hn ha).ne'⟩
  filter_upwards [(hlim.comp hsmall).eventually_const_lt (show (1 / 2 : ℝ) < 1 by norm_num),
    hrpos] with n hn hp
  have hineq := (lt_div_iff₀ (mul_pos hp ha)).mp hn
  linarith


private theorem physical_inverse_branch {n : ℕ} {a : ℝ} (ha : 0 < a)
    (hp : IsPositiveRescaledHistory h)
    (hx : (h.levels.history n).source ∈ (sphereCoordinate h.sourceCoord).source)
    (hq : h.q ∈ (sphereCoordinate h.targetCoord).source)
    (hρ : 0 < h.sourceScale n) (hr : 0 < h.r n) {g : ℂ → ℂ}
    (hg : Holomorphic (M := .plane) (N := .plane) (disk 0 a) g)
    (hgd : MapsTo g (disk 0 a) (h.prefixDomain 0 n))
    (hgr : EqOn (h.prefix 0 n ∘ g) id (disk 0 a)) :
    ∃ I : S → S,
      DiskSpec.SphereUnivalentOn (sphericalDisk h.q (Real.arctan (h.r n * a))) I ∧
      EqOn (ratIterate f (h.levels.history n).length ∘ I) id
        (sphericalDisk h.q (Real.arctan (h.r n * a))) ∧
      I h.q = h.sourceChart n (g 0) ∧
      h.r n * DiskSpec.sphereSphericalDeriv I h.q =
        h.sourceScale n * ‖deriv g 0‖ / (1 + h.sourceScale n ^ 2 * ‖g 0‖ ^ 2) := by
  let V := disk 0 a
  let T := h.referenceChart n
  let P := h.sourceChart n
  have hT : Holomorphic (M := .plane) (N := .sphere) univ T :=
    physicalChart_holomorphic _ _ _ _
  have hTi : Injective T := physicalChart_injective _ _ _ _ hr.ne'
  have hP : Holomorphic (M := .plane) (N := .sphere) univ P :=
    physicalChart_holomorphic _ _ _ _
  have h0 : (0 : ℂ) ∈ V := mem_ball_self ha
  have hcenter : T 0 = h.q := by
    change A h.targetCoord h.targetPhase h.q (h.r n) 0 = h.q
    simpa only [DiskSpec.A, mul_zero] using rotationAt_center _ _ _ hq
  have hTV : Holomorphic (M := .plane) (N := .sphere) V T :=
    holomorphic_restrict hT isOpen_ball (subset_univ _)
  -- The physical target disk is the image of the planar inverse disk.
  let J := chartInverse V T
  have hJ : Holomorphic (M := .sphere) (N := .plane) (T '' V) J :=
    inverse_holomorphic hTV hTi.injOn
  have hJT : LeftInvOn J T V := hTi.injOn.leftInvOn_invFunOn
  have hTJ : RightInvOn J T (T '' V) := (surjOn_image T V).rightInvOn_invFunOn
  let I := (P ∘ g) ∘ J
  have hPG := Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
    hg hP (mapsTo_univ g V)
  have hJmap : MapsTo J (T '' V) V := (surjOn_image T V).mapsTo_invFunOn
  have hI := Germs.holomorphic_comp (M := .sphere) (N := .plane) (P := .sphere) hJ hPG hJmap
  have hEq : EqOn (ratIterate f (h.levels.history n).length ∘ I) id (T '' V) := by
    intro y hy
    have he := rescaled_prefix_link (hgd (hJmap hy))
    rw [show h.terminalChart n = T by simp [T, HiRescaledSpec.RescaledHistory.terminalChart, hp.2.1],
      show h.prefix 0 n (g (J y)) = J y from hgr (hJmap hy)] at he
    change T (J y) = ratIterate f ((h.levels.history n).length - 0) (P (g (J y))) at he
    change ratIterate f (h.levels.history n).length (P (g (J y))) = y
    simpa only [Nat.sub_zero, hTJ hy] using he.symm
  have hIcenter : I h.q = P (g 0) := by
    rw [← hcenter]
    exact congrArg (P ∘ g) (hJT h0)
  have hU : T '' V = sphericalDisk h.q (Real.arctan (h.r n * a)) := by
    have hDisk := physicalChart_disk h.targetCoord h.targetPhase h.q hq (h.r n) hr
      (Real.arctan (h.r n * a)) (Real.arctan_nonneg.mpr (mul_nonneg hr.le ha.le))
      (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan, mul_div_cancel_left₀ _ hr.ne'] at hDisk
    exact hDisk
  refine ⟨I, ?_, hU ▸ hEq, hIcenter, ?_⟩
  · rw [← hU]
    exact ⟨hI, fun x hx y hy he => (hEq hx).symm.trans ((congrArg
      (ratIterate f (h.levels.history n).length) he).trans (hEq hy))⟩
  · have hIT := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      hTV hI (fun x hx => mem_image_of_mem T hx)
    have hITeq : EqOn (I ∘ T) (P ∘ g) V :=
      fun z hz => congrArg (P ∘ g) (hJT hz)
    have he : derivativeNorm (M := .plane) (N := .sphere) (I ∘ T) 0 =
        derivativeNorm (M := .plane) (N := .sphere) (P ∘ g) 0 := by
      apply tendsto_nhds_unique _
        (Germs.derivative_norm_distance_limit hPG h0)
      apply (Germs.derivative_norm_distance_limit hIT h0).congr'
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds h0)] with z hz
      rw [hITeq hz, hITeq h0]
    rw [Germs.derivative_norm_comp hTV hI (fun x hx => mem_image_of_mem T hx) h0,
      Germs.derivative_norm_comp hg hP (mapsTo_univ g V) h0, hcenter] at he
    have hdt : derivativeNorm (M := .plane) (N := .sphere) T 0 = h.r n := by
      simpa [T, HiRescaledSpec.RescaledHistory.referenceChart] using
        physical_chart_derivative h.targetCoord h.targetPhase h.q hq (h.r n) hr 0
    have hdp : derivativeNorm (M := .plane) (N := .sphere) P (g 0) =
        h.sourceScale n / (1 + h.sourceScale n ^ 2 * ‖g 0‖ ^ 2) :=
      physical_chart_derivative h.sourceCoord h.sourcePhase _ hx (h.sourceScale n) hρ (g 0)
    rw [hdt, hdp] at he
    change DiskSpec.sphereSphericalDeriv I h.q * h.r n =
      h.sourceScale n / (1 + h.sourceScale n ^ 2 * ‖g 0‖ ^ 2) * ‖deriv g 0‖ at he
    rw [mul_comm (h.r n), he]
    ring

private theorem source_scale_eventually_le_one (h : HiRescaledSpec.RescaledHistory f u) :
    ∀ᶠ n in freeFilter u, h.sourceScale n ≤ 1 := by
  obtain ⟨k, hk⟩ := h.levels.uniform_decay 1 one_pos
  filter_upwards [h.levels.base_tendsto (eventually_ge_atTop k)] with n hn
  let H := h.levels.history n
  have hh := hk n (H.base + H.length) ((show k ≤ H.base from hn).trans (Nat.le_add_right ..))
    H.source H.source_mem_julia
  have he : h.sourceScale n = LeveldefsSpec.levelRadius f H.seed (H.base + H.length) H.source := by
    simp [HiRescaledSpec.RescaledHistory.sourceScale, HiLevelSequenceSpec.LevelHistory.radius,
      HiLevelSequenceSpec.LevelHistory.mark, HiLevelSequenceSpec.LevelHistory.level, HistorySpec.historyLevel,
      LeveldefsSpec.levelRadius, RatdefsSpec.ratIterate, H]
  rw [he]
  exact (le_abs_self _).trans hh.le

private theorem positive_witness (hp : IsPositiveRescaledHistory h)
    {z : ℂ} (hz : z ∈ regularSource h) (hz0 : h.F z = 0) (xStar : S)
    (hxStar : ScaleIsBigO (freeFilter u)
      (fun n => DiskSpec.sphericalDist (h.levels.history n).source xStar) h.sourceScale) :
    Tendsto h.r (freeFilter u) (𝓝 0) ∧
    ∃ B : ℝ, 8 ≤ B ∧ ∀ᶠ n in freeFilter u, ∃ I : S → S,
      StrongWitness f xStar h.q (h.r n)
        (fun c => if hc : c ∈ DegreeDefsSpec.criticalSet univ f.val then
          (h.units n (⟨c, hc⟩ : HistoryCriticalPoint f)).val else 0)
        B (h.levels.history n).length I := by
  classical
  let _ : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨lo, hi, htarget⟩ := hp.1.2.2.2.2.2.1
  obtain ⟨x, hx, _, hsource⟩ := hp.1.2.2.1
  have hrpos := htarget.mono fun n hn => hn.2.2.2.1
  have hr0 := positive_target_radius_tendsto hp
  have hc := full_history_convergence hp
  have hpatch : HiPatchesSpec.HasRescaledPatchConvergence h :=
    ⟨hp.1.2.2.2.1, (hsource.and hrpos).mono fun _ he => by
      simpa only [hp.2.1] using And.intro he.1.2 he.2, hc.2.2⟩
  have hopen := (rescaledRegularSource hpatch hp.1.2.2.2.2.2.2.2.1).1
  have hsub : regularSource h ⊆ h.kernel := fun _ hw => hw.1
  have hc' : HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
      (h.prefixDomain 0) (h.prefix 0) (regularSource h) h.F :=
    ⟨hopen, hc.2.1,
      ⟨fun K hK hKR => hc.2.2.1 K hK (hKR.trans hsub),
        fun K hK hKR => hc.2.2.2 K hK (hKR.trans hsub)⟩⟩
  have hdeg := derivative_regular_degree hp.1.2.2.2.2.2.2.1.1
    (rescaledLimit_nonconstant hp.1) hz.1 hz.2
  -- Work inside the regular source so the inverse centers stay in a compact
  -- set on which the past clearance holds uniformly.
  obtain ⟨b, a, hb, ha, hK, _, hcov, hinv, hgc⟩ :=
    regularInverseGermConvergence (M := .plane) (N := .plane) () () hc' hz trivial trivial hdeg
  let K := closedBall z b
  let D := ball z b
  let V := disk 0 a
  let g := chartInverse D h.F
  let gn := fun n => chartInverse D (h.prefix 0 n)
  change K ⊆ coordinateDomain (M := .plane) (N := .plane) () () (regularSource h) h.F at hK
  have hKR : K ⊆ regularSource h := fun w hw => (hK hw).2.1
  change ball (h.F z) a ⊆ h.F '' D at hcov
  rw [hz0] at hcov
  change (∀ᶠ n in freeFilter u, K ⊆ coordinateDomain (M := .plane) (N := .plane) () () (h.prefixDomain 0 n) (h.prefix 0 n) ∧
    InjOn (h.prefix 0 n) D ∧ ball (h.F z) a ⊆ h.prefix 0 n '' D) at hinv
  rw [hz0] at hinv
  change HolomorphicConvergence (M := .plane) (N := .plane) (freeFilter u)
    (fun _ => ball (h.F z) a) gn (ball (h.F z) a) g at hgc
  rw [hz0] at hgc
  have h0 : (0 : ℂ) ∈ V := mem_ball_self ha
  have hgr := (show SurjOn h.F D V from hcov).rightInvOn_invFunOn
  have hgm := (show SurjOn h.F D V from hcov).mapsTo_invFunOn
  have hg := plane_holomorphic_analytic (holomorphicLimit hgc) 0 h0
  have hFa := plane_holomorphic_analytic hp.1.2.2.2.2.2.2.1.1 _ (hsub (hKR
    (ball_subset_closedBall (hgm h0))))
  have hdg : deriv g 0 ≠ 0 := by
    intro he
    have heq : (h.F ∘ g) =ᶠ[𝓝 (0 : ℂ)] id :=
      (show ∀ᶠ w in 𝓝 (0 : ℂ), w ∈ V from isOpen_ball.mem_nhds h0).mono
        fun w hw => hgr hw
    have hder := (hFa.differentiableAt.hasDerivAt.comp 0 hg.differentiableAt.hasDerivAt)
    have he' := hder.deriv
    change deriv (h.F ∘ g) 0 = deriv h.F (g 0) * deriv g 0 at he'
    rw [heq.deriv_eq, deriv_id, he, mul_zero] at he'
    exact one_ne_zero he'
  have hdconv := coordinateDerivativeConvergence hgc () () 1
  have hd0 : Tendsto (fun n => deriv (gn n) 0) (freeFilter u) (𝓝 (deriv g 0)) := by
    have hd := eventual_tendsto_apply hdconv
      (show (0 : ℂ) ∈ coordinateDomain (M := .plane) (N := .plane) () () V g from
        ⟨trivial, h0, trivial⟩)
    have he (F : ℂ → ℂ) : coordinateMap (M := .plane) (N := .plane) () () F = F := rfl
    simpa only [iteratedDeriv_one, he] using hd
  let m := ‖deriv g 0‖ / 2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr hdg)
  have hmBound : ∀ᶠ n in freeFilter u, m < ‖deriv (gn n) 0‖ :=
    hd0.norm.eventually_const_lt (by dsimp [m]; linarith [norm_pos_iff.mpr hdg])
  obtain ⟨γ, hγ, hclear⟩ :=
    rescaledPastClearanceOnCompacts (h := h) (Or.inl hp) K (isCompact_closedBall _ _) hKR
  obtain ⟨C, _, hC⟩ := hxStar.2.exists_nonneg
  let L := ‖z‖ + b
  let ε := m / (1 + L ^ 2)
  have hL : 0 < L := add_pos_of_nonneg_of_pos (norm_nonneg _) hb
  have hε : 0 < ε := div_pos hm (by positivity)
  -- One constant controls the physical disk, the clearance, and the distance.
  let B := max 8 (max (2 / a) (max (1 / γ) ((L + C) / ε)))
  have hB8 : 8 ≤ B := le_max_left ..
  have hB : 0 < B := by linarith
  have hBa : 2 / a ≤ B := (le_max_left ..).trans (le_max_right ..)
  have hBγ : 1 / γ ≤ B := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hBe : (L + C) / ε ≤ B := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  refine ⟨hr0, B, hB8, ?_⟩
  filter_upwards [hinv, hgc.2.1, htarget, hsource, hmBound, hclear, hC.bound,
    source_scale_eventually_le_one h, arctan_scale_lower hr0 hrpos ha] with
    n hn hgn ht hs hm' hcn hCn hρ1 harc
  have hsurj : SurjOn (h.prefix 0 n) D V := hn.2.2
  have hmap : MapsTo (gn n) V D := hsurj.mapsTo_invFunOn
  have hdom : MapsTo (gn n) V (h.prefixDomain 0 n) :=
    fun w hw => (hn.1 (ball_subset_closedBall (hmap hw))).2.1
  obtain ⟨I, hI, hright, hcenter, hscale⟩ :=
    physical_inverse_branch ha hp hs.1 ht.2.2.1 hs.2 ht.2.2.2.1 hgn hdom hsurj.rightInvOn_invFunOn
  have hBdisk : sphericalDisk h.q (h.r n / B) ⊆
      sphericalDisk h.q (Real.arctan (h.r n * a)) := by
    intro w hw
    change DiskSpec.sphericalDist h.q w < h.r n / B at hw
    change DiskSpec.sphericalDist h.q w < Real.arctan (h.r n * a)
    refine hw.trans_le ((div_le_iff₀ hB).2 ?_)
    have h₁ := (div_le_iff₀ ha).mp hBa
    have h₂ : 1 ≤ (a / 2) * B := by linarith
    exact (by nlinarith [mul_le_mul_of_nonneg_left h₂ ht.2.2.2.1.le,
      mul_le_mul_of_nonneg_right harc hB.le])
  have hnorm : ‖gn n 0‖ ≤ L := by
    have hnz := (mem_ball.mp (hmap h0)).le
    rw [Complex.dist_eq] at hnz
    calc
      ‖gn n 0‖ = ‖(gn n 0 - z) + z‖ := by rw [sub_add_cancel]
      _ ≤ ‖gn n 0 - z‖ + ‖z‖ := norm_add_le _ _
      _ ≤ L := by dsimp [L]; linarith
  have hweakDist : DiskSpec.sphericalDist (I h.q) xStar ≤ (L + C) * h.sourceScale n := by
    have hdx := sphericalDist_triangle (I h.q) (h.levels.history n).source xStar
    have hpart : DiskSpec.sphericalDist (I h.q) (h.levels.history n).source ≤ h.sourceScale n * L := by
      rw [hcenter, sphericalDist_comm]
      change DiskSpec.sphericalDist (h.levels.history n).source
        (A h.sourceCoord h.sourcePhase (h.levels.history n).source (h.sourceScale n) (gn n 0)) ≤ _
      rw [physicalChart_dist _ _ _ hs.1 _ hs.2]
      exact (Real.arctan_le_self (mul_nonneg hs.2.le (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left hnorm hs.2.le)
    have hCn' : DiskSpec.sphericalDist (h.levels.history n).source xStar ≤ C * h.sourceScale n := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sphericalDist_nonneg _ _), abs_of_pos hs.2] using hCn
    linarith
  have hfactor : ε * h.sourceScale n ≤ h.r n * DiskSpec.sphereSphericalDeriv I h.q := by
    rw [hscale]
    have hbound : h.sourceScale n ^ 2 * ‖gn n 0‖ ^ 2 ≤ L ^ 2 :=
      (mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_left₀ hs.2.le hρ1 2 : h.sourceScale n ^ 2 ≤ 1)
        (sq_nonneg ‖gn n 0‖)).trans (by simpa only [one_mul] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
    calc
      _ = h.sourceScale n * (m / (1 + L ^ 2)) := by ring
      _ ≤ h.sourceScale n * (‖deriv (gn n) 0‖ / (1 + h.sourceScale n ^ 2 * ‖gn n 0‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hs.2.le
        exact div_le_div₀ (norm_nonneg _) hm'.le (by positivity) (by linarith)
      _ = _ := by ring
  refine ⟨I, ⟨(h.levels.history n).admissible.1, ht.1, ht.2.1, ht.2.2.2.1, hB8,
      (h.levels.history n).length_pos, ⟨holomorphic_restrict (M := .sphere) (N := .sphere)
        hI.1 (sphericalDisk_open _ _) hBdisk,
        hI.2.mono hBdisk⟩, hright.mono hBdisk, ?_⟩, ?_, ?_⟩
  · have hle := (div_le_iff₀ hε).mp hBe
    calc
      _ ≤ (L + C) * h.sourceScale n := hweakDist
      _ ≤ (B * ε) * h.sourceScale n := mul_le_mul_of_nonneg_right hle hs.2.le
      _ ≤ B * (h.r n * DiskSpec.sphereSphericalDeriv I h.q) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hfactor hB.le
      _ = _ := by ring
  · intro c hc
    simpa only [dite_eq_left hc] using (h.units n (⟨c, hc⟩ : HistoryCriticalPoint f)).property
  · intro l hl c hc
    simp only [dite_eq_left hc, hcenter]
    have htime : h.startTime ≤ l := by simp [HiRescaledSpec.RescaledHistory.startTime, hp.2.1]
    refine le_trans ?_ (hcn _ (ball_subset_closedBall (hmap h0)) _ htime hl ⟨c, hc⟩)
    have hh := (div_le_iff₀ hγ).mp hBγ
    apply (div_le_iff₀ hB).2
    have hu := (h.units n (⟨c, hc⟩ : HistoryCriticalPoint f)).property
    nlinarith [mul_le_mul_of_nonneg_left hh hu.le]

theorem rescaledPositiveScale_conditional :
    MergersSpec.positiveComponentSurjective_type → rescaledPositiveScale_type := by
  intro hsurj d f u h hp
  let _ : (freeFilter u).NeBot := u.val.neBot
  obtain ⟨lo, hi, htarget⟩ := hp.1.2.2.2.2.2.1
  obtain ⟨n, hn⟩ := htarget.exists
  have hreg := regular_zeros hp hn.1
  have hcover : ∀ α : ℝ, ‖h.F 0‖ < α → α < h.α₀ →
      h.F '' h.positiveComponent α = disk 0 α :=
    fun α hα hα₀ => hsurj α hp hα hα₀
  let α := (‖h.F 0‖ + h.α₀) / 2
  have hα : ‖h.F 0‖ < α := by dsimp [α]; linarith [hp.2.2.1]
  have hα₀ : α < h.α₀ := by dsimp [α]; linarith [hp.2.2.1]
  have hmem : (0 : ℂ) ∈ h.F '' h.positiveComponent α := by
    rw [hcover α hα hα₀]
    exact mem_ball_self ((norm_nonneg _).trans_lt hα)
  obtain ⟨z, hz, hzero⟩ := hmem
  have hzK : z ∈ h.kernel := (connectedComponentIn_subset (h.kernel ∩ h.F ⁻¹' disk 0 α) 0 hz).1
  have hzR : z ∈ regularSource h := ⟨hzK, hreg z hzK hzero⟩
  exact ⟨hcover, hreg, target_degree_two hp hn.1 hzK hzero hzR.2, positive_witness hp hzR hzero⟩

end YeChenII

theorem _root_.«YeChenII».«rescaledPositiveScale» : _root_.«YeChenII».«TrPositiveSpec».«rescaledPositiveScale_type» :=
  @_root_.«YeChenII».«rescaledPositiveScale_conditional» (@_root_.«YeChenII».«positiveComponentSurjective»)
