import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiInterior
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRoot
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiShiftCut

open Set Filter Function
open scoped Topology ENNReal
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open DiskSpec CoverdefsSpec KerneldefsSpec LimitSpec RatdefsSpec
open HiRescaledSpec HiFactoringSpec HiManyLiftsSpec HistorySpec
open RadiusSpec GermSpec MetricSpec

set_option maxHeartbeats 900000

open private tanh_derivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private diskDistance_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz
open private cover_mapsTo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private lift_distance_witness from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
open private lag_coord_eventually lag_geometry moving_point_limit pointwise_limit
  apply_coordinate_inverse from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiFactoring
open private physical_dist_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness

/-- Integrate the lifted density along a radial disk geodesic. The
boundary distance is 1-Lipschitz, so the displacement satisfies a
Gronwall inequality with initial value zero. -/
private theorem plane_displacement {U : Set ℂ} (hU : IsPlaneHyperbolic U)
    (hconn : IsPreconnected U) {l : ℝ} (hl : 0 < l)
    (hcmp : ∀ z ∈ U, l * planeCoveringRadius U z ≤ Metric.infDist z Uᶜ)
    {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    dist x y ≤ Metric.infDist x Uᶜ *
      (Real.exp ((planeHyperbolicDistance U x y).toReal / l) - 1) := by
  obtain ⟨p, hp⟩ := hU.2 x hx
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self one_pos
  have hy' := hconn.subset_connectedComponentIn hx Subset.rfl hy
  obtain ⟨b, hb, hd⟩ :=
    (lift_distance_witness distance_lift (M := .plane) hp ⟨0, h0⟩ hy').1
  let e : ℂ := if b.val = 0 then 1 else b.val / (‖b.val‖ : ℂ)
  have he : ‖e‖ = 1 := by
    by_cases h : b.val = 0
    · simp [e, h]
    · simp [e, h, Complex.norm_real, norm_ne_zero_iff.mpr h]
  have heb : ‖b.val‖ • e = b.val := by
    by_cases h : b.val = 0
    · simp [e, h]
    · simp only [e, ite_eq_right h, Complex.real_smul]
      field_simp [show (‖b.val‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr h]
  let w : ℝ → ℂ := fun t => Real.tanh t • e
  have hw (t : ℝ) : w t ∈ unitDisk := by
    change dist (w t) 0 < 1
    simpa only [w, dist_zero_right, norm_smul, he, mul_one, Real.norm_eq_abs] using
      Real.abs_tanh_lt_one t
  have hw0 : w 0 = 0 := by simp [w]
  have hb' : ‖b.val‖ < 1 := by
    have hbmem : dist b.val 0 < 1 := b.property
    rwa [dist_zero_right] at hbmem
  let T := Real.artanh ‖b.val‖
  have hT : 0 ≤ T := Real.artanh_nonneg (norm_nonneg _)
  have hwT : w T = b := by
    change Real.tanh (Real.artanh ‖b.val‖) • e = b.val
    rw [Real.tanh_artanh ⟨by linarith [norm_nonneg b.val], hb'⟩, heb]
  let F (t : ℝ) := p (w t) - x
  let v (t : ℝ) := deriv p (w t) * ((1 - Real.tanh t ^ 2) • e)
  have hder (t : ℝ) : HasDerivAt F (v t) t := by
    have hp' := (hp.2.1.1.2 _ (hw t)).hasDerivAt
    have hchain := (hp'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      ((tanh_derivative t).smul_const e)
    convert hchain.sub_const x using 1
    · rfl
    change deriv p (w t) * ((1 - Real.tanh t ^ 2) • e) =
      ((1 - Real.tanh t ^ 2) • e) * deriv p (w t)
    exact mul_comm _ _
  let K := 2 / l
  have hK : 0 < K := div_pos (by norm_num) hl
  have hbound (t : ℝ) : ‖v t‖ ≤ K * ‖F t‖ + K * Metric.infDist x Uᶜ := by
    have ht := sub_pos.mpr (Real.tanh_sq_lt_one t)
    have hnorm : ‖w t‖ ^ 2 = Real.tanh t ^ 2 := by
      simp only [w, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    have hR := coveringRadius_liftedDensity (M := .plane) hp (w t) (hw t)
    change (2 / planeCoveringRadius U (p (w t))) * ‖deriv p (w t)‖ =
      2 / (1 - ‖w t‖ ^ 2) at hR
    have hmem := connectedComponentIn_subset U x (cover_mapsTo (M := .plane) (N := .plane) hp.2.1 (hw t))
    obtain ⟨q, hq⟩ := hU.2 _ hmem
    have hpos := (pointedDiskCover_radius (M := .plane) hq).2
    change 0 < planeCoveringRadius U (p (w t)) at hpos
    rw [hnorm] at hR
    have hcalc : ‖deriv p (w t)‖ * (1 - Real.tanh t ^ 2) =
        planeCoveringRadius U (p (w t)) := by
      field_simp [hpos.ne', ht.ne'] at hR
      linarith
    have hv : ‖v t‖ = planeCoveringRadius U (p (w t)) := by
      simp only [v, norm_mul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, he, mul_one]
      exact hcalc
    have hdist : Metric.infDist (p (w t)) Uᶜ ≤ Metric.infDist x Uᶜ + ‖F t‖ := by
      simpa only [dist_eq_norm, F] using
        (Metric.infDist_le_infDist_add_dist (x := p (w t)) (y := x) (s := Uᶜ))
    have hc := (hcmp _ hmem).trans hdist
    rw [hv]
    dsimp [K]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hl]
    nlinarith [Metric.infDist_nonneg (x := x) (s := Uᶜ), norm_nonneg (F t)]
  have hzero : F 0 = 0 := by simp [F, hw0, hp.2.2]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := 0) (b := T) («δ» := 0) (K := K) (ε := K * Metric.infDist x Uᶜ)
    (fun t _ => (hder t).continuousAt.continuousWithinAt)
    (fun t _ => (hder t).hasDerivWithinAt) (by simp [hzero])
    (fun t _ => hbound t) T ⟨hT, le_rfl⟩
  simp only [gronwallBound_of_K_ne_0 hK.ne', sub_zero, zero_mul, zero_add] at hg
  have hcancel : K * Metric.infDist x Uᶜ / K = Metric.infDist x Uᶜ := by field_simp [hK.ne']
  rw [hcancel] at hg
  change planeHyperbolicDistance U (p 0) y = _ at hd
  rw [hp.2.2, show (⟨0, h0⟩ : unitDisk).val = 0 by rfl, diskDistance_zero] at hd
  have heq : K * T = (planeHyperbolicDistance U x y).toReal / l := by
    rw [hd, ENNReal.toReal_ofReal (by positivity)]
    dsimp [K, T]
    ring
  rw [heq] at hg
  rw [dist_comm, dist_eq_norm]
  simpa only [F, hwT, hb] using hg

/-- A vanishing hyperbolic displacement under a nonidentity rotation
forces the orbit points inside a shrinking Euclidean neighborhood of
the rotation center, even on an unbounded domain. -/
private theorem rotation_center_limit {U : Set ℂ} (hU : IsPlaneHyperbolic U)
    (ho : IsOpen U) (hc : Uᶜ.Nonempty) (hconn : IsPreconnected U) {l : ℝ} (hl : 0 < l)
    (hcmp : ∀ z ∈ U, l * planeCoveringRadius U z ≤ Metric.infDist z Uᶜ)
    {w v : ℝ → ℂ} {ζ ξ : ℂ} (hξ : ξ ≠ 1)
    (hmem : ∀ᶠ t in atTop, w t ∈ U ∧ v t ∈ U ∧ v t = ζ + ξ * (w t - ζ))
    (hd : Tendsto (fun t => planeHyperbolicDistance U (w t) (v t)) atTop (𝓝 0)) :
    ζ ∈ U ∧ Tendsto w atTop (𝓝 ζ) := by
  let k := ‖1 - ξ‖
  have hk : 0 < k := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hξ))
  let e t := (Real.exp ((planeHyperbolicDistance U (w t) (v t)).toReal / l) - 1) / k
  have he : Tendsto e atTop (𝓝 0) := by
    have hh := (ENNReal.continuousAt_toReal (show (0 : ℝ≥0∞) ≠ ⊤ by simp)).tendsto.comp hd
    have hh' := ((Real.continuous_exp.continuousAt.tendsto.comp (hh.div_const l)).sub_const 1).div_const k
    simpa [e, Function.comp_def] using hh'
  have hbound : ∀ᶠ t in atTop, w t ∈ U ∧
      dist (w t) ζ ≤ Metric.infDist (w t) Uᶜ * e t := by
    filter_upwards [hmem] with t ht
    refine ⟨ht.1, ?_⟩
    dsimp only [e]
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hk).mpr
    have hdist : dist (w t) (v t) = dist (w t) ζ * k := by
      rw [ht.2.2, dist_eq_norm, dist_eq_norm, mul_comm, ← norm_mul]
      congr 1
      ring
    rw [← hdist]
    exact plane_displacement hU hconn hl hcmp (by simpa using ht.1) ht.2.1
  have hζ : ζ ∈ U := by
    obtain ⟨t, ht, hsmall⟩ := (hbound.and (he.eventually_lt_const (by norm_num : (0 : ℝ) < 1))).exists
    have hp : 0 < Metric.infDist (w t) Uᶜ := ho.isClosed_compl.notMem_iff_infDist_pos hc |>.mp (by simpa using ht.1)
    have hh := ht.2.trans_lt ((mul_lt_mul_of_pos_left hsmall hp).trans_eq (mul_one _))
    exact Metric.ball_infDist_compl_subset (Metric.mem_ball'.mpr hh)
  refine ⟨hζ, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let δ := Metric.infDist ζ Uᶜ
  have hδ : 0 < δ := ho.isClosed_compl.notMem_iff_infDist_pos hc |>.mp (by simpa using hζ)
  filter_upwards [hbound, he.eventually_lt_const (show (0 : ℝ) < min (1 / 2) (ε / (2 * δ)) by positivity)]
    with t ht hs
  have hs₁ := hs.trans_le (min_le_left _ _)
  have hs₂ := hs.trans_le (min_le_right _ _)
  have hle : Metric.infDist (w t) Uᶜ ≤ δ + dist (w t) ζ :=
    Metric.infDist_le_infDist_add_dist
  have hne : 0 ≤ e t := by
    by_contra! hn
    have hp : 0 < Metric.infDist (w t) Uᶜ := ho.isClosed_compl.notMem_iff_infDist_pos hc |>.mp (by simpa using ht.1)
    exact (not_lt_of_ge ((dist_nonneg : 0 ≤ dist (w t) ζ).trans ht.2)) (mul_neg_of_pos_of_neg hp hn)
  have h₁ := ht.2.trans (mul_le_mul_of_nonneg_right hle hne)
  have h₂ := mul_lt_mul_of_pos_left hs₁ (show 0 < δ + dist (w t) ζ by positivity)
  have h₃ : dist (w t) ζ ≤ δ := by nlinarith
  have h₄ := mul_le_mul_of_nonneg_right (show δ + dist (w t) ζ ≤ 2 * δ by linarith) hne
  have h₅ := (lt_div_iff₀ (show 0 < 2 * δ by positivity)).mp hs₂
  nlinarith

/-- Sample the free filter with arbitrary additional frequent and
eventual conditions so the ordinary pointed-limit theorem applies. -/
private theorem sample_lag_kernel {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : RescaledHistory f u} (i : RescaledLagSequence h) (c : SphereCoordinate)
    (p : UnitPhase) (E : Set S) (hi : ∀ᶠ n in freeFilter u, 0 < i.val n)
    (hc : ∀ᶠ n in freeFilter u, lagCenter i n ∈ (sphereCoordinate c).source)
    (hE : IsLagKernel i c p E) {P : ℕ → Prop} (hP : ∃ᶠ n in freeFilter u, P n)
    {Q : ℕ → ℕ → Prop} (hQ : ∀ k, ∀ᶠ n in freeFilter u, Q k n) :
    ∃ τ : ℕ → ℕ, (∀ k, P (τ k) ∧ Q k (τ k)) ∧
      KernelDistanceSpec.PointedScales (lagLevel i ∘ τ) (lagCenter i ∘ τ)
        (lagRadius i ∘ τ) (fun _ => c) ∧
      TendstoSphericalHausdorff atTop
        (fun k => scaledComplement c p (lagCenter i (τ k)) (lagRadius i (τ k))
          (lagLevel i (τ k))) E := by
  obtain ⟨hr, hr₀, _⟩ := lag_geometry i hi c p hc
  let G n := scaledComplement c p (lagCenter i n) (lagRadius i n) (lagLevel i n)
  let e k := (1 : ℝ) / ((k : ℕ) + 1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have he₀ : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (k : ℕ) : ∃ n, P n ∧ Q k n ∧
      (lagCenter i n ∈ lagLevel i n ∧ lagCenter i n ∈ (sphereCoordinate c).source ∧
        0 < lagRadius i n) ∧ dist (lagRadius i n) 0 < e k ∧
      (∀ a ∈ G n, ∃ b ∈ E, sphericalDist a b < e k) ∧
      (∀ b ∈ E, ∃ a ∈ G n, sphericalDist b a < e k) := by
    apply Frequently.exists
    apply hP.and_eventually
    filter_upwards [i.property, hc, hr, Metric.tendsto_nhds.mp hr₀ _ (he k),
      hE.2.2 _ (he k), hQ k] with n hin hcn hrn hd hg hqn
    exact ⟨hqn, ⟨LevelHistory.mark_mem_level (h.levels.history n) ⟨i.val n, Nat.lt_succ_of_le hin⟩,
      hcn, hrn⟩, hd, hg⟩
  choose τ hτ using hex
  have hdata k := (hτ k).2.2
  refine ⟨τ, fun k => ⟨(hτ k).1, (hτ k).2.1⟩, ⟨?_, fun k => (hdata k).1, ?_,
    1, 1, one_pos, one_pos, Eventually.of_forall fun k => by simp [lagRadius]⟩, ?_⟩
  · obtain ⟨⟨σ, hσ, ht⟩, l, b, hl, hb, hbds⟩ := h.levels.uniform_thickness
    have hm : range (lagLevel i ∘ τ) ⊆ range (fun z : ℕ × ℕ =>
        LeveldefsSpec.levelDomain f (h.levels.history z.1).seed z.2) := by
      rintro V ⟨k, rfl⟩
      exact ⟨(τ k, (h.levels.history (τ k)).base + i.val (τ k)), rfl⟩
    exact ⟨⟨σ, hσ, fun V hv => ht V (hm hv)⟩, l, b, hl, hb, fun V hv => hbds V (hm hv)⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he₀.eventually_lt_const hε] with k hk
    exact (hdata k).2.1.trans hk
  · intro ε hε
    filter_upwards [he₀.eventually_lt_const hε] with k hk
    constructor
    · intro a ha
      obtain ⟨b, hb, hab⟩ := (hdata k).2.2.1 a ha
      exact ⟨b, hb, hab.trans hk⟩
    · intro b hb
      obtain ⟨a, ha, hba⟩ := (hdata k).2.2.2 b hb
      exact ⟨a, ha, hba.trans hk⟩

open private movingRadiusConvergence from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel

/-- Transfer moving-point radius convergence back to the original filter
by selecting an ordinary sequence of counterexamples if it fails. -/
private theorem lag_radius_limit {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    {h : RescaledHistory f u} (i : RescaledLagSequence h) (c : SphereCoordinate)
    (p : UnitPhase) {E : Set S} (hi : ∀ᶠ n in freeFilter u, 0 < i.val n)
    (hc : ∀ᶠ n in freeFilter u, lagCenter i n ∈ (sphereCoordinate c).source)
    (hE : IsLagKernel i c p E) {z : ℂ} (hz : z ∈ pointedKernel E)
    {w : ℕ → ℂ} (hw : Tendsto w (freeFilter u) (𝓝 z)) :
    Tendsto (fun n => coveringRadius (lagLevel i n) (lagChart i c p n (w n)) / lagRadius i n)
      (freeFilter u) (𝓝 (planeCoveringRadius (pointedKernel E) z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hh
  let r k := (1 : ℝ) / ((k : ℕ) + 1)
  have hr (k : ℕ) : 0 < r k := by dsimp [r]; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨τ, hτ, hsc, hG⟩ := sample_lag_kernel i c p E hi hc hE (not_eventually.mp hh)
    (fun k => Metric.tendsto_nhds.mp hw _ (hr k))
  have hw' : Tendsto (w ∘ τ) atTop (𝓝 z) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hr₀.eventually_lt_const hδ] with k hk
    exact (hτ k).2.trans hk
  have ht := movingRadiusConvergence hsc hE.1 hG hz hw'
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp ht ε hε).exists
  exact (hτ k).1 hk

open private biholomorphic_cover rightHalfPlane_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiManyLifts

private theorem compose_plane_pairs {U V W : Set ℂ} {P Pinv Q Qinv : ℂ → ℂ}
    (hP : D12Complex.BiholomorphicPair U V P Pinv)
    (hQ : D12Complex.BiholomorphicPair V W Q Qinv) :
    D12Complex.BiholomorphicPair U W (Q ∘ P) (Pinv ∘ Qinv) := by
  refine ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
    hP.1 hQ.1 hP.2.2.1,
    Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
    hQ.2.1 hP.2.1 hQ.2.2.2.1, hQ.2.2.1.comp hP.2.2.1,
    hP.2.2.2.1.comp hQ.2.2.2.1, ?_, ?_⟩
  · intro z hz
    change Pinv (Qinv (Q (P z))) = z
    rw [hQ.2.2.2.2.1 (hP.2.2.1 hz), hP.2.2.2.2.1 hz]
  · intro z hz
    change Q (P (Pinv (Qinv z))) = z
    rw [hP.2.2.2.2.2 (hQ.2.2.2.1 hz), hQ.2.2.2.2.2 hz]

private theorem puncture_hyperbolic {C : Set ℂ} {Φ Ψ : ℂ → ℂ}
    (hΦ : D12Complex.BiholomorphicPair C rightHalfPlane Φ Ψ)
    (hC : IsPreconnected C) : IsPlaneHyperbolic C := by
  let P := SchwarzSpec.halfPlaneFromDisk 0 Complex.I
  let Q := SchwarzSpec.halfPlaneToDisk 0 Complex.I
  have hpq : D12Complex.BiholomorphicPair unitDisk rightHalfPlane P Q := by
    rw [rightHalfPlane_eq]
    have h := (halfPlaneMetric 0 Complex.I (by simp)).1
    exact ⟨h.2.1, h.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2.2, h.2.2.2.2.1⟩
  have hψ : D12Complex.BiholomorphicPair rightHalfPlane C Ψ Φ :=
    ⟨hΦ.2.1, hΦ.1, hΦ.2.2.2.1, hΦ.2.2.1, hΦ.2.2.2.2.2, hΦ.2.2.2.2.1⟩
  have hPC := compose_plane_pairs hpq hψ
  refine ⟨hΦ.1.1, fun x hx => ?_⟩
  let a := Q (Φ x)
  obtain ⟨ha, _, hzero⟩ := diskAutomorphism_normalized a (hPC.2.2.2.1 hx)
  have ha' : D12Complex.BiholomorphicPair unitDisk unitDisk
      (D12Complex.DiskPhiInv a) (D12Complex.DiskPhi a) :=
    ⟨ha.2.1, ha.1, ha.2.2.2.1, ha.2.2.1, ha.2.2.2.2.2, ha.2.2.2.2.1⟩
  refine ⟨(Ψ ∘ P) ∘ D12Complex.DiskPhiInv a, hx, ?_, ?_⟩
  · rw [hC.connectedComponentIn hx]
    exact biholomorphic_cover (compose_plane_pairs ha' hPC)
  · change (Ψ ∘ P) (D12Complex.DiskPhiInv a 0) = x
    rw [hzero]
    exact hPC.2.2.2.2.2 hx

theorem historyMergerInterior : HiInteriorSpec.historyMergerInterior_type := by
  intro d f u h α a M MInv Φ Ψ i c p x E g H ζ ξ m Zstar γ
    hpos hFα hα ha hMa hM hΦ he hx hcenter hi hE hg hH hmaps hfactor
    hxRange hζ hξ hm hrot hZ hZregular hγ hpast
  have : (freeFilter u).NeBot := u.val.neBot
  let B := pointedKernel E
  let C := h.positiveComponent α
  have hCB : C ⊆ h.kernel := (connectedComponentIn_subset _ _).trans inter_subset_left
  have hFC : MapsTo h.F C (disk 0 α) :=
    fun _ hz => (connectedComponentIn_subset _ _ hz).2
  have hc := lag_coord_eventually i ⟨x.val, hx, hcenter⟩
  obtain ⟨τ, _, hs, hhaus⟩ := sample_lag_kernel i c p E hi hc hE
    (Eventually.of_forall (fun _ => True.intro)).frequently
    (fun _ => Eventually.of_forall fun _ => True.intro)
  obtain ⟨_, _, ⟨R, η, hR, hη, z, w, v, hz, _, _, _⟩, hB, hBh⟩ :=
    scaledComplements_limit_geometry (lagLevel i ∘ τ) (lagCenter i ∘ τ) (lagRadius i ∘ τ)
      (fun _ => c) (fun _ => p) E hs hE.1 hhaus
  have hEc : (sphereFinite ⁻¹' E).Nonempty := ⟨z, hz⟩
  have hBc : Bᶜ.Nonempty := ⟨z, fun hz' => connectedComponentIn_subset (planeComplement E) 0 hz' hz⟩
  obtain ⟨_, l, b, hl, hb, hcmp⟩ := hs.1
  have hbounds := (pointedLimits _ _ _ _ _ E hs hE.1 hhaus).2.2.2.2.2 l b hl hb
    (fun n y hy => (hcmp _ (mem_range_self n)).2 y hy)
  have hcomp : ∀ z ∈ B, l * planeCoveringRadius B z ≤ Metric.infDist z Bᶜ := by
    intro z hz
    change l * planeCoveringRadius B z ≤ pointedKernelBoundaryDistance E z
    rw [pointedKernelBoundaryDistance_eq_infDist_frontier hE.1 hEc hz]
    exact (hbounds z hz).1
  have hCconn : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCh := puncture_hyperbolic hΦ hCconn
  obtain ⟨hFa, _, hd⟩ := puncturePath ha hMa hM hΦ hFC he
  have hzmem : ∀ᶠ ν : ℝ in atTop, Ψ (ν : ℂ) ∈ C := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ν hν
    exact hΦ.2.2.2.1 (by simpa [rightHalfPlane] using hν)
  have hdeck := ((punctureDeckTransformations hΦ).2.1 m).1.2.2.1
  let D (ν : ℝ) := planeHyperbolicDistance B (g (Ψ (ν : ℂ)))
    (g (deckPower Φ Ψ m (Ψ (ν : ℂ))))
  have hgC : HolomorphicOn C g := ⟨hCh.1, fun z hz => hg.1.2 z (hCB hz)⟩
  have hD : Tendsto D atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' (hd m) (Eventually.of_forall fun _ => bot_le) ?_
    filter_upwards [hzmem] with ν hν
    exact distance_contract (M := .plane) (N := .plane) hCh hBh hgC
      (hmaps.mono hCB Subset.rfl) _ hν _ (hdeck hν)
  obtain ⟨hζB, hlim⟩ := rotation_center_limit hBh hB.2.1 hBc hB.2.2 hl hcomp hξ
    (hzmem.mono fun _ hz => ⟨hmaps (hCB hz), hmaps (hCB (hdeck hz)), hrot _ hz⟩) hD
  have hHa : H ζ = a := by
    have hlimH := (hH.1.2 ζ hζB).continuousAt.tendsto.comp hlim
    exact tendsto_nhds_unique hlimH (hFa.congr' (hzmem.mono fun _ hz => hfactor (hCB hz)))
  let W n := chartInverse univ (lagChart i c p n) x.val
  have hmove := moving_point_limit hH.2 hB.2.1
    (fun z hz => (hH.1.2 z hz).continuousAt.continuousWithinAt) hζB hζ
  have hxmem : ∀ᶠ n in freeFilter u, x.val ∈ lagLevel i n := by
    filter_upwards [hmove.1, hxRange] with n hn hr
    have h := hn.1
    change lagChart i c p n (W n) ∈ lagLevel i n at h
    rwa [apply_coordinate_inverse hr] at h
  have hlanding : Tendsto (fun n => chartInverse univ (h.terminalChart n)
      (ratIterate f (i.val n) x.val)) (freeFilter u) (𝓝 a) := by
    rw [← hHa]
    refine hmove.2.congr' ?_
    filter_upwards [hxRange] with n hn
    simp only [Function.comp_apply, apply_coordinate_inverse hn]
    rfl
  have hart : ∀ᶠ n in freeFilter u, ratIterate f (i.val n) x.val ∈ h.terminalChart n '' disk 0 h.α₀ := by
    have ha' : a ∈ disk 0 h.α₀ :=
      Metric.mem_ball.mpr ((Metric.mem_ball.mp ha).trans hα)
    have he := hlanding.eventually (Metric.isOpen_ball.mem_nhds ha')
    filter_upwards [he, hmove.1, hxRange] with n hn hdom hx'
    have hr := hdom.2
    change ratIterate f (i.val n) (lagChart i c p n (W n)) ∈ range (h.terminalChart n) at hr
    rw [apply_coordinate_inverse hx'] at hr
    exact ⟨_, hn, apply_coordinate_inverse hr⟩
  have hcut : ∀ᶠ n in freeFilter u, h.cutoffs n x ≤ (i.val n : ℕ∞) := by
    filter_upwards [hart, hpos.2.2.2, hi] with n hn he hn'
    exact le_of_not_gt fun hlt => he x (i.val n) hn' hlt hn
  obtain ⟨_, _, hlate⟩ := hpos.1.2.1
  have hlate' : ∀ᶠ n in freeFilter u, coveringRadius (lagLevel i n) x.val ≤ (h.units n x).val := by
    filter_upwards [hlate, hcut] with n hn hc'
    exact historyCutoffBounds (LevelHistorySequence.history_system h.levels n)
      (h.cutoffs n) (h.units n) hn.2 x (i.val n) hc'
  have hlow : ∀ᶠ n in freeFilter u, γ * (h.units n x).val ≤
      sphericalDist (h.physicalPrefix (i.val n) n Zstar) x.val := by
    have hstart : h.startTime = 0 := by
      unfold HiRescaledSpec.RescaledHistory.startTime
      rw [hpos.2.1]
    filter_upwards [hpast, i.property, hi] with n hn hin hip
    exact hn _ (hstart ▸ Nat.zero_le _) (Nat.sub_lt (hip.trans_le hin) hip) x
  let G n := chartInverse univ (lagChart i c p n) (h.physicalPrefix (i.val n) n Zstar)
  have hG : Tendsto G (freeFilter u) (𝓝 (g Zstar)) := pointwise_limit hg.2 hZ
  have hgrange : ∀ᶠ n in freeFilter u, h.physicalPrefix (i.val n) n Zstar ∈ range (lagChart i c p n) :=
    (hg.2.1 {Zstar} isCompact_singleton (singleton_subset_iff.mpr hZ)).mono
      (fun n hn => (hn (mem_singleton Zstar)).2)
  have hGW : ∀ᶠ n in freeFilter u, ‖G n - W n‖ ≤ (dist (g Zstar) ζ + 2) := by
    filter_upwards [Metric.tendsto_nhds.mp hG 1 one_pos,
      Metric.tendsto_nhds.mp hζ 1 one_pos] with n hn hn'
    change dist (W n) ζ < 1 at hn'
    rw [← dist_eq_norm]
    have ht := dist_triangle (G n) (g Zstar) (W n)
    have ht' := dist_triangle (g Zstar) ζ (W n)
    rw [dist_comm ζ (W n)] at ht'
    linarith
  have hrp := (lag_geometry i hi c p hc).1
  let K := Real.pi / 2 * (dist (g Zstar) ζ + 2)
  have hK : 0 < K := by dsimp [K]; positivity
  have hu : ∀ᶠ n in freeFilter u, sphericalDist (h.physicalPrefix (i.val n) n Zstar) x.val ≤
      K * lagRadius i n := by
    filter_upwards [hrp, hxRange, hgrange, hGW] with n hn hx' hg' hGW'
    have hle := physical_dist_le c p (lagCenter i n) hn.le (G n) (W n)
    change sphericalDist (lagChart i c p n (G n)) (lagChart i c p n (W n)) ≤ _ at hle
    rw [show G n = chartInverse univ (lagChart i c p n)
      (h.physicalPrefix (i.val n) n Zstar) from rfl, show W n = _ from rfl,
      apply_coordinate_inverse hg', apply_coordinate_inverse hx'] at hle
    refine hle.trans ?_
    calc
      _ ≤ (Real.pi / 2 * lagRadius i n) * (dist (g Zstar) ζ + 2) :=
        mul_le_mul_of_nonneg_left hGW'
          (mul_nonneg (div_nonneg Real.pi_pos.le (by norm_num)) hn.le)
      _ = K * lagRadius i n := by dsimp [K]; ring
  refine ⟨hζB, hlim, hHa, hlanding, ⟨K, hK, ?_⟩, ?_⟩
  · filter_upwards [hxmem, hcut, hlow, hu, hlate'] with n h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  have hratio := lag_radius_limit i c p hi hc hE hζB hζ
  have hratio' : Tendsto (fun n => coveringRadius (lagLevel i n) x.val / lagRadius i n)
      (freeFilter u) (𝓝 (planeCoveringRadius B ζ)) := by
    refine hratio.congr' ?_
    filter_upwards [hxRange] with n hn
    simp only [apply_coordinate_inverse hn]
  obtain ⟨q, hq⟩ := hBh.2 ζ hζB
  let A₀ := planeCoveringRadius B ζ
  have hA : 0 < A₀ := (pointedDiskCover_radius (M := .plane) hq).2
  have hAB := (hratio'.eventually_const_lt (show A₀ / 2 < A₀ by linarith)).and
    (hratio'.eventually_lt_const (show A₀ < 2 * A₀ by linarith))
  have hcr : ∀ᶠ n in freeFilter u, 0 < coveringRadius (lagLevel i n) x.val := by
    filter_upwards [hrp, hAB] with n hp' hab
    exact (div_pos_iff.mp ((half_pos hA).trans hab.1)).resolve_right (by simp [hp'.not_gt]) |>.1
  refine ⟨⟨hcr, Asymptotics.IsBigO.of_bound (2 / A₀) ?_⟩,
    ⟨hrp, Asymptotics.IsBigO.of_bound (2 * A₀) ?_⟩⟩
  · filter_upwards [hrp, hAB, hcr] with n hp' hab hcr'
    change ‖lagRadius i n‖ ≤ (2 / A₀) * ‖coveringRadius (lagLevel i n) x.val‖
    rw [Real.norm_of_nonneg hp'.le, Real.norm_of_nonneg hcr'.le, div_mul_eq_mul_div, le_div_iff₀ hA]
    have hh := (lt_div_iff₀ hp').mp hab.1
    linarith
  · filter_upwards [hrp, hAB, hcr] with n hp' hab hcr'
    change ‖coveringRadius (lagLevel i n) x.val‖ ≤ (2 * A₀) * ‖lagRadius i n‖
    rw [Real.norm_of_nonneg hp'.le, Real.norm_of_nonneg hcr'.le]
    exact ((div_lt_iff₀ hp').mp hab.2).le

end YeChenII
