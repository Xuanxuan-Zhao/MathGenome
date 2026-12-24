import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiFlightClear
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiCriticalSuffix
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrepended
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLogder
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiCriticalSuffix
noncomputable section

open Filter Set Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

namespace YeChenII

open DiskSpec GermSpec RatdefsSpec DegreeDefsSpec HistorySpec LimitSpec CompactConvergenceSpec
open HiFlightDataSpec HiFlightDataSpec.CriticalFlightSegment HiPrependedSpec HiCriticalSuffixSpec
open HiFlightClearSpec

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
attribute [local instance] sphericalSpace
open private physical_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private physical_holomorphic physical_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRotations
open private arctan_norm_bounds iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLogder
open private physical_squareForm scaled_square_convergence squareScaleRatio
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.TrAngular
open private compact_convergence_complex from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private exists_rotation_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

private theorem flight_iterate_add {d : ℕ} (f : Rat d) (j k : ℕ) (x : S) :
    ratIterate f (j + k) x = ratIterate f j (ratIterate f k x) :=
  Function.iterate_add_apply f.val j k x

private theorem chart_univalent (c : SphereCoordinate) (v : UnitPhase) (p : S)
    {s R : ℝ} (hs : 0 < s) : PlaneSphereUnivalentOn (disk 0 R) (A c v p s) :=
  ⟨holomorphic_restrict (M := .plane) (N := .sphere) (physical_holomorphic c v p s) Metric.isOpen_ball (subset_univ _),
    (physical_injective c v p hs).injOn⟩

private theorem physical_prefix_univalent {d : ℕ} (f : Rat d) (L : ℕ)
    {X : ℂ → S} {Y : ℂ → S} {R : ℝ}
    (hX : PlaneSphereUnivalentOn (disk 0 R) X)
    (hG : InjOn (chartInverse univ Y ∘ ratIterate f L ∘ X) (disk 0 R)) :
    PlaneSphereUnivalentOn (disk 0 R) (ratIterate f L ∘ X) := by
  refine ⟨Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere) hX.1 (iterate_holomorphic f L) (mapsTo_univ _ _), ?_⟩
  intro z hz t ht heq
  exact hG hz ht (congrArg (chartInverse univ Y) heq)

private theorem prefix_clearance_on_half_disk {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) :
    ∃ γ : ℝ, 0 < γ ∧
      ∀ {X : ℂ → S} {R : ℝ} (_hR : 0 < R) {L : ℕ},
        PlaneSphereUnivalentOn (disk 0 R) X →
        PlaneSphereUnivalentOn (disk 0 R) (ratIterate f L ∘ X) →
        ∀ l < L, ∀ c : HistoryCriticalPoint f, ∀ s : ℝ, 0 < s → s ≤ B →
        δ * s ≤ sphericalDist (ratIterate f l (X 0)) c.val →
        ∀ z : ℂ, ‖z‖ ≤ R / 2 →
          γ * s ≤ sphericalDist (ratIterate f l (X z)) c.val := by
  classical
  obtain ⟨pole, M, hcoord, hcomp⟩ := criticalMobius_uniform_coordinates hd f
  obtain ⟨K, hK, hc⟩ := hcomp B hB
  have hKp : 0 < K := zero_lt_one.trans_le hK
  refine ⟨min 1 δ / (16 * K * K), by positivity, ?_⟩
  intro X R hR L hX hLX l hl c s hs hsB hdist z hz
  let b := HiLogderSpec.scaledCriticalPrefix f X l (M c.val) s
  obtain ⟨hpole, _, hM, hzero, hinfty⟩ := hcoord c.val c.property
  have hzR : z ∈ disk 0 R := by
    change dist z 0 < R
    rw [dist_zero_right]
    exact hz.trans_lt (half_lt_self hR)
  have ho := (strictPrefix_univalent_omits f X 0 R L hX hLX l hl).2
  have hMi : Injective (M c.val) := by
    obtain ⟨coeff, hcoeff, hmap⟩ := hM
    rw [hmap]
    exact (D12Complex.Mobius.mobiusMap_bijective coeff hcoeff).1
  have hfinite (w : ℂ) (hw : w ∈ disk 0 R) :
      M c.val (ratIterate f l (X w)) ≠ sphereInfty := by
    intro he
    have heq := hMi (he.trans hinfty.symm)
    exact ho w hw (Eq.mpr (congrArg (fun x : S => x ∈ criticalSet univ f.val) heq) hpole)
  obtain ⟨hb, hlog⟩ := criticalPrefix_logDeriv f X 0 R L hX hLX l hl c.val
    (pole c.val) c.property hpole (M c.val) hM hzero hinfty s hs
  have hrad := (logNorm_radial_distortion b 0 R hR hb.1 hlog z hzR).2
    (by simpa using hz) |>.2
  have hc0 := (hc c.val c.property s hs hsB _ (hfinite 0 (Metric.mem_ball_self hR))).1
  have hcz := (hc c.val c.property s hs hsB _ (hfinite z hzR)).2
  have hq : min 1 δ ≤ min 1 (sphericalDist (ratIterate f l (X 0)) c.val / s) :=
    min_le_min_left _ ((le_div_iff₀ hs).2 hdist)
  have hb_norm (w : ℂ) : ‖b w‖ =
      ‖D12Complex.finiteCoordinate (M c.val (ratIterate f l (X w)))‖ / s := by
    change ‖D12Complex.finiteCoordinate (M c.val (ratIterate f l (X w))) / (s : ℂ)‖ = _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  rw [← hb_norm 0] at hc0
  rw [← hb_norm z] at hcz
  apply (le_div_iff₀ hs).mp
  calc
    min 1 δ / (16 * K * K) = ((min 1 δ / K) / 16) / K := by ring
    _ ≤ (min 1 ‖b 0‖ / 16) / K := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hq hKp.le).trans hc0)
        (by norm_num)) hKp.le
    _ ≤ min 1 ‖b z‖ / K := by gcongr
    _ ≤ min 1 (sphericalDist (ratIterate f l (X z)) c.val / s) := (div_le_iff₀ hKp).2
      (by simpa only [mul_comm] using hcz)
    _ ≤ _ := min_le_right _ _

private theorem flight_small_critical_image {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) (hreg : criticalFlightRegularSource_type)
    (hsquare : criticalFlightSquareScales_type) (c : SphereCoordinate) (v : UnitPhase)
    (hc : a.toCriticalFlightSegment.criticalValue ∈ (sphereCoordinate c).source)
    {R : ℝ} (hR : 0 < R) :
    ∃ η > 0, ∀ᶠ n in freeFilter u, ∀ z ∈ disk 0 η,
      ∃ w : ℂ, ‖w‖ ≤ R / 2 ∧
        A c v a.toCriticalFlightSegment.criticalValue (a.toCriticalFlightSegment.suffixRadius n) w =
          f.val (A a.pCoord a.pPhase a.p.val (a.toCriticalFlightSegment.sourceRadius n) z) := by
  let s := a.toCriticalFlightSegment.sourceRadius
  let t := a.toCriticalFlightSegment.suffixRadius
  obtain ⟨hpos, hs, _, he, _⟩ := hreg a
  obtain ⟨b, B, hb, _, hbt⟩ := hsquare a
  obtain ⟨ht, scale, _, hr⟩ := squareScaleRatio u.val
    (hpos.mono fun _ h => h.1) ⟨b, B, hb, hbt⟩
  obtain ⟨W, φ, k, hW, hφ, hφ0, hφ', _, hnormal⟩ :=
    physical_squareForm f a.pPhase v a.p_in_chart hc he
  let q : ℂ → ℂ := fun z => ((scale : ℂ) * k^2) * z^2
  have hq : Continuous q := continuous_const.mul (continuous_id.pow 2)
  have hsmall : ∀ᶠ z : ℂ in 𝓝 0, ‖q z‖ < R / 4 :=
    (hq.continuousAt.norm.tendsto).eventually (gt_mem_nhds (by
      simpa [q] using (show 0 < R / 4 by positivity)))
  obtain ⟨r, hr0, hrsmall⟩ := Metric.eventually_nhds_iff.mp hsmall
  let η := r / 2
  have hη : 0 < η := half_pos hr0
  have hconv := scaled_square_convergence hs (hpos.mono fun _ h => h.1) hr
    (D := univ) isOpen_univ hW hφ hφ0 hφ'
  let K := Metric.closedBall (0 : ℂ) η
  have hK : IsCompact K := isCompact_closedBall _ _
  refine ⟨η, hη, ?_⟩
  filter_upwards [ht, hconv.2.2.1 K hK (subset_univ _),
    hconv.2.2.2 K hK (subset_univ _) (R / 4) (by positivity)] with n htn hdom hnear z hz
  have hzK : z ∈ K := Metric.ball_subset_closedBall hz
  have hz0 : dist z 0 < r := (show dist z 0 < η from hz).trans (by dsimp [η]; linarith)
  let w := φ ((s n : ℂ) * z)^2 / (t n : ℂ)
  have hclose : dist w (q z) < R / 4 := hnear z hzK
  have hbnd : ‖w‖ ≤ R / 2 := by
    have htri := dist_triangle w (q z) 0
    rw [dist_zero_right, dist_zero_right] at htri
    linarith [hrsmall hz0]
  refine ⟨w, hbnd, ?_⟩
  have htn' : (t n : ℂ) ≠ 0 := by exact_mod_cast htn.ne'
  change rotationAt c v (f.val a.p.val) (sphereFinite ((t n : ℂ) * w)) =
    f.val (rotationAt a.pCoord a.pPhase a.p.val (sphereFinite ((s n : ℂ) * z)))
  rw [show (t n : ℂ) * w = φ ((s n : ℂ) * z)^2 from mul_div_cancel₀ _ htn']
  simpa only [DiskSpec.A, Complex.ofReal_one, one_mul] using (hnormal (hdom hzK)).symm

open private injective_of_near_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPrepended

private theorem eventual_univalence_near_zero {l : Filter ℕ}
    {D : ℕ → Set ℂ} {F : ℕ → ℂ → ℂ} {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : HolomorphicOn (disk 0 R) g) (hd : deriv g 0 ≠ 0)
    (h : HolomorphicConvergence (M := .plane) (N := .plane) l D F (disk 0 R) g) :
    ∃ r > 0, ∀ᶠ n in l, disk 0 r ⊆ D n ∧ UnivalentOn (disk 0 r) (F n) := by
  have hlim := compact_convergence_complex h.1 h.2.2
  let V := disk (0 : ℂ) (R / 2)
  let K := Metric.closedBall (0 : ℂ) (R / 2)
  have hK : K ⊆ disk 0 R := Metric.closedBall_subset_ball (by linarith)
  have hV : V ⊆ K := Metric.ball_subset_closedBall
  have hF : ∀ᶠ n in l, HolomorphicOn V (F n) := by
    filter_upwards [h.2.1, h.2.2.1 K (isCompact_closedBall _ _) hK] with n hn hkn
    exact ⟨Metric.isOpen_ball, fun z hz => hn.2 z (hkn (hV hz))⟩
  have hlim' := (hlim.mono (hV.trans hK)).deriv
    (hF.mono fun _ hn z hz => (hn.2 z hz).differentiableWithinAt) Metric.isOpen_ball
  have hdiff : DifferentiableOn ℂ g (disk 0 R) := fun z hz => (hg.2 z hz).differentiableWithinAt
  have han := hdiff.analyticOnNhd hg.1 0 (Metric.mem_ball_self hR)
  have hpos : 0 < ‖deriv g 0‖ / 4 := div_pos (norm_pos_iff.mpr hd) (by norm_num)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp han.deriv.continuousAt _ hpos
  let r := min (R / 2) δ / 2
  have hr : 0 < r := by positivity
  have hrV : r < R / 2 := by dsimp [r]; linarith [min_le_left (R / 2) δ]
  have hrδ : r < δ := by dsimp [r]; linarith [min_le_right (R / 2) δ]
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ V := Metric.closedBall_subset_ball hrV
  have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact
    (Metric.isOpen_ball : IsOpen V)).mp hlim' _ hsub (isCompact_closedBall _ _)
  refine ⟨r, hr, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif _ hpos, hF,
    h.2.2.1 K (isCompact_closedBall _ _) hK] with n hu hn hk
  have hsub' : disk 0 r ⊆ V := fun _ hz => hsub (Metric.ball_subset_closedBall hz)
  refine ⟨hsub'.trans (hV.trans hk), injective_of_near_derivative hd
    ⟨Metric.isOpen_ball, fun z hz => hn.2 z (hsub' hz)⟩ ?_⟩
  intro z hz
  have h1 := hu z (Metric.ball_subset_closedBall hz)
  have h2 := hnear ((show dist z 0 < r from hz).trans hrδ)
  have h3 := dist_triangle (deriv (F n) z) (deriv g z) (deriv g 0)
  rw [dist_comm] at h1
  simp only [dist_eq_norm, Function.comp_apply] at h1 h2 h3
  linarith

private theorem time_at_critical_clearance {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (a : CriticalFlightData f u) {G : ℕ → ℂ} {g : ℂ} (hg : g ≠ 0)
    (hG : Tendsto G (freeFilter u) (𝓝 g))
    (hs : Tendsto a.toCriticalFlightSegment.sourceRadius (freeFilter u) (𝓝 0))
    (hsp : ScaleIsBigO (freeFilter u) (fun n => (a.units n a.p).val)
      a.toCriticalFlightSegment.sourceRadius) :
    ∃ γ > 0, ∀ᶠ n in freeFilter u, ∀ k : HistoryCriticalPoint f,
      γ * (a.units n k).val ≤ sphericalDist
        (A a.pCoord a.pPhase a.p.val (a.toCriticalFlightSegment.sourceRadius n) (G n)) k.val := by
  classical
  let s := a.toCriticalFlightSegment.sourceRadius
  let p := a.p.val
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hsp.2
  let C₁ := max 1 C
  have hC₁ : 0 < C₁ := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨B, hB, hlate⟩ := a.late
  obtain ⟨F, hF, _⟩ := rat_total_ramification a.degree_ge_two f
  have havoid : ∀ᶠ x : S in 𝓝 p, x ∈ (↑(F.erase p) : Set S)ᶜ :=
    (F.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp havoid
  let m := ‖g‖ / 2
  have hm : 0 < m := half_pos (norm_pos_iff.mpr hg)
  let γ := min (m / (2 * C₁)) (δ / (2 * B))
  refine ⟨γ, by positivity, ?_⟩
  have hlim : Tendsto (fun n => s n * ‖G n‖) (freeFilter u) (𝓝 0) := by
    simpa using hs.mul hG.norm
  have hmG : ∀ᶠ n in freeFilter u, m < ‖G n‖ :=
    hG.norm.eventually_const_lt (by dsimp [m]; linarith [norm_pos_iff.mpr hg])
  filter_upwards [hsp.1, hC, hlate, hmG,
    hlim.eventually_lt_const (lt_min one_pos (half_pos hδ))] with n hs0 hcn hln hgn hsn k
  let y := A a.pCoord a.pPhase p (s n) (G n)
  have hd : sphericalDist p y = Real.arctan (s n * ‖G n‖) :=
    physicalChart_dist a.pCoord a.pPhase p a.p_in_chart _ hs0 _
  have har := arctan_norm_bounds (s n * ‖G n‖) (by positivity)
  by_cases hk : k = a.p
  · subst k
    have hunit : (a.units n a.p).val ≤ C₁ * s n := by
      have h' : (a.units n a.p).val ≤ C * s n := by
        simpa [abs_of_pos hs0, abs_of_pos (a.units n a.p).property] using hcn
      exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hs0.le)
    change γ * _ ≤ sphericalDist y p
    rw [← sphericalSpace_dist, dist_comm, sphericalSpace_dist, hd]
    have halft : s n * ‖G n‖ / 2 ≤ Real.arctan (s n * ‖G n‖) := by
      have h' := har.2
      rw [min_eq_right (hsn.trans_le (min_le_left _ _)).le] at h'
      linarith
    calc
      γ * _ ≤ (m / (2 * C₁)) * (C₁ * s n) :=
        mul_le_mul (min_le_left _ _) hunit (a.units n a.p).property.le (by positivity)
      _ = s n * m / 2 := by field_simp
      _ ≤ s n * ‖G n‖ / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hgn.le hs0.le) (by norm_num)
      _ ≤ _ := halft
  · have hkp : k.val ∈ F.erase p := Finset.mem_erase.mpr
      ⟨fun e => hk (Subtype.ext e), (hF k.val).2 k.property⟩
    have hsep : δ ≤ dist k.val p := by
      apply le_of_not_gt
      intro h
      exact hball h hkp
    have hy : dist y p < δ / 2 := by
      rw [dist_comm, sphericalSpace_dist, hd]
      exact har.1.trans_lt (hsn.trans_le (min_le_right _ _))
    rw [← sphericalSpace_dist]
    have htri := dist_triangle k.val y p
    rw [dist_comm k.val y] at htri
    calc
      γ * (a.units n k).val ≤ (δ / (2 * B)) * B :=
        mul_le_mul (min_le_right _ _) (hln.1 k) (a.units n k).property.le (by positivity)
      _ = δ / 2 := by field_simp
      _ ≤ dist y k.val := by linarith

theorem criticalFlightClearance_conditional
    (hreg : criticalFlightRegularSource_type)
    (hsquare : criticalFlightSquareScales_type)
    (hsuffix : criticalFlightSuffixLimit_type) : criticalFlightClearance_type := by
  classical
  intro d f u a c phase R g hR hc P X H D G hg0 hgu hg hGuniv
  let A₀ := a.toCriticalFlightSegment
  let L := a.prefixLength
  let M := A₀.length
  let t := A₀.suffixRadius
  let v := A₀.criticalValue
  obtain ⟨vc, vp, hv, _⟩ := exists_rotation_center v
  let Q := fun n => A vc vp v (t n)
  let yp : UnitPhase := ⟨1, norm_one⟩
  obtain ⟨_, ⟨R₁, hR₁, T, hT, hTu, _, hTd⟩, _, _⟩ := hsuffix a vc vp yp hv
  have hTder : deriv T 0 ≠ 0 := by
    intro h
    simp [h] at hTd
  obtain ⟨r₁, hr₁, hTun⟩ := eventual_univalence_near_zero hR₁ hTu.1 hTder hT
  obtain ⟨η, hη, hmiddle⟩ := flight_small_critical_image a hreg hsquare vc vp hv hr₁
  obtain ⟨hpos, hs, _, _, _⟩ := hreg a
  obtain ⟨hgeometry, _, _⟩ := prependedGeometry a
  obtain ⟨B, hB, hlate⟩ := a.late
  obtain ⟨δ, hδ, hflight⟩ := a.intermediate_clearance
  obtain ⟨γ₁, hγ₁, hrad₁⟩ := prefix_clearance_on_half_disk f a.degree_ge_two hB hδ
  let r₀ := R / 2
  have hr₀ : 0 < r₀ := half_pos hR
  have hK : Metric.closedBall (0 : ℂ) r₀ ⊆ disk 0 R :=
    Metric.closedBall_subset_ball (by dsimp [r₀]; linarith)
  have hsub : ∀ᶠ n in freeFilter u, disk 0 r₀ ⊆ D n :=
    (hg.2.2.1 _ (isCompact_closedBall 0 r₀) hK).mono fun _ hn =>
      Metric.ball_subset_closedBall.trans hn
  have hgnear : ∀ᶠ z : ℂ in 𝓝 0, ‖g z‖ < η / 2 :=
    ((hgu.1.2 0 (Metric.mem_ball_self hR)).continuousAt.norm.tendsto).eventually
      (gt_mem_nhds (by rw [hg0, norm_zero]; positivity))
  obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.mp hgnear
  let ε := min (r₀ / 2) e
  have hε : 0 < ε := by positivity
  refine ⟨ε, hε, (min_le_left _ _).trans (by dsimp [r₀]; linarith), ?_⟩
  intro z hz hzne
  have hzn : ‖z‖ ≤ r₀ / 2 := by
    rw [← dist_zero_right]
    exact (show dist z 0 < ε from hz).le.trans (min_le_left _ _)
  have hzr₀ : z ∈ disk 0 r₀ := by
    change dist z 0 < r₀
    rw [dist_zero_right]
    linarith
  have hzR := hK (Metric.ball_subset_closedBall hzr₀)
  have hgz : g z ≠ 0 := fun h => hzne (hgu.2 hzR (Metric.mem_ball_self hR) (h.trans hg0.symm))
  have hlim := (compact_convergence_complex hg.1 hg.2.2).tendsto_at hzR
  have hGn : ∀ᶠ n in freeFilter u, G n z ∈ disk 0 η := by
    apply hlim.eventually
    have h : ‖g z‖ < η / 2 := he' ((show dist z 0 < ε from hz).trans_le (min_le_right _ _))
    exact Metric.isOpen_ball.mem_nhds (by change dist (g z) 0 < η; rw [dist_zero_right]; linarith)
  have hpref : ∀ᶠ n in freeFilter u,
      PlaneSphereUnivalentOn (disk 0 r₀) (X n) ∧
      PlaneSphereUnivalentOn (disk 0 r₀) (H n) ∧
      X n 0 = a.source n ∧ P n (G n z) = H n z := by
    filter_upwards [hsub, hGuniv, hgeometry, hc, hpos] with n hDn hGn' hgeom hnC hp
    have hX : PlaneSphereUnivalentOn (disk 0 r₀) (X n) :=
      chart_univalent c phase (a.source n) hgeom.2.2.2
    have hH : PlaneSphereUnivalentOn (disk 0 r₀) (H n) :=
      physical_prefix_univalent f (L n) hX
        (hGn'.2.mono (Metric.ball_subset_closedBall.trans hK))
    have hinv : P n (G n z) = H n z :=
      invFunOn_eq (hDn hzr₀)
    refine ⟨hX, hH, physical_center c phase _ hnC _, hinv⟩
  have hafter : ∀ᶠ n in freeFilter u, ∀ l : ℕ, L n < l → l < a.totalLength n →
      ∀ k : HistoryCriticalPoint f,
        γ₁ * (a.units n k).val ≤ sphericalDist (ratIterate f l (X n z)) k.val := by
    filter_upwards [hGn, hmiddle, hpref, hpos, hTun, hlate, hflight] with
      n hGz hm hn hpn hTn hBn hfn l hl hlN k
    obtain ⟨w, hw, hwEq⟩ := hm (G n z) hGz
    let j := l - (L n + 1)
    have hj : j < M n - 1 := by
      change l < L n + M n at hlN
      omega
    have htime : j + (L n + 1) = l := by omega
    have htime' : 1 ≤ j + 1 := by omega
    have hQ : PlaneSphereUnivalentOn (disk 0 r₁) (Q n) := chart_univalent vc vp v hpn.2
    have hFQ : PlaneSphereUnivalentOn (disk 0 r₁) (ratIterate f (M n - 1) ∘ Q n) :=
      physical_prefix_univalent f (M n - 1) hQ hTn.2.2
    have hcenter : Q n 0 = v := physical_center vc vp v hv _
    have hmark : ratIterate f j v = ratIterate f (j + 1) a.p.val := by
      rw [flight_iterate_add]
      rfl
    have hcentral : δ * (a.units n k).val ≤ sphericalDist (ratIterate f j (Q n 0)) k.val := by
      rw [hcenter, hmark]
      exact hfn (j + 1) htime' (show j + 1 < M n by omega) k
    have hr := hrad₁ hr₁ hQ hFQ j hj k _ (a.units n k).property (hBn.1 k) hcentral w hw
    have hwEq' : Q n w = ratIterate f (L n + 1) (X n z) := by
      rw [show L n + 1 = 1 + L n by omega, flight_iterate_add]
      exact (hwEq.trans (congrArg f.val hn.2.2.2))
    rw [hwEq', ← flight_iterate_add, htime] at hr
    exact hr
  cases hcase : a.witnessPrefix with
  | none =>
    refine ⟨γ₁, hγ₁, ?_⟩
    filter_upwards [hafter] with n hn l hl hlN k
    have hL : L n = 0 := by simp [L, CriticalFlightData.prefixLength, hcase]
    have hfirst : a.firstClearanceTime = 1 := by simp [CriticalFlightData.firstClearanceTime, hcase]
    exact hn l (by omega) hlN k
  | some b =>
    have hwitness := a.source_case
    rw [hcase] at hwitness
    obtain ⟨hB₀, hwit, hsp⟩ := hwitness
    have hB₀' : 0 < b.bound := by linarith
    obtain ⟨γ₀, hγ₀, hrad₀⟩ :=
      prefix_clearance_on_half_disk f a.degree_ge_two hB (one_div_pos.mpr hB₀')
    obtain ⟨γp, hγp, hp⟩ := time_at_critical_clearance a hgz hlim hs hsp
    let γ := min γ₀ (min γp γ₁)
    refine ⟨γ, by positivity, ?_⟩
    filter_upwards [hpref, hafter, hlate, hwit, hp] with n hpre hpost hBn hwn hpn l hl hlN k
    have hL : L n = b.time n := by simp [L, CriticalFlightData.prefixLength, hcase]
    obtain hlt | heq | hgt := lt_trichotomy l (L n)
    · have hx : X n 0 = b.inverse n a.p.val := by
        rw [hpre.2.2.1]
        simp [CriticalFlightData.source, hcase]
      have hc0 := hwn.2.2 l (by rwa [← hL]) k.val k.property
      have hunit : flightUnitsOnSphere (a.units n) k.val = (a.units n k).val := by
        unfold flightUnitsOnSphere
        rw [dite_eq_left k.property]
        congr
      rw [hunit] at hc0
      have hr : (1 / b.bound) * (a.units n k).val ≤
          sphericalDist (ratIterate f l (X n 0)) k.val := by
        rw [hx, one_div_mul_eq_div]
        exact hc0
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (a.units n k).property.le).trans
        (hrad₀ hr₀ hpre.1 hpre.2.1 l hlt k _ (a.units n k).property (hBn.1 k) hr z hzn)
    · subst l
      have h := hpn k
      change γp * (a.units n k).val ≤ sphericalDist (P n (G n z)) k.val at h
      rw [hpre.2.2.2] at h
      exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
        (a.units n k).property.le).trans h
    · exact (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _))
        (a.units n k).property.le).trans (hpost l hgt hlN k)

end YeChenII

theorem _root_.«YeChenII».«criticalFlightClearance» : _root_.«YeChenII».«HiFlightClearSpec».«criticalFlightClearance_type» :=
  @_root_.«YeChenII».«criticalFlightClearance_conditional» (@_root_.«YeChenII».«criticalFlightRegularSource») (@_root_.«YeChenII».«criticalFlightSquareScales») (@_root_.«YeChenII».«criticalFlightSuffixLimit»)
