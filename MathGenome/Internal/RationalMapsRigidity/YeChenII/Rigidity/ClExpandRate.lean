import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClExpandRate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Uniform
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Dyn
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section

namespace YeChenII

open Set Function Topology
open ClExpandRateSpec
open D12Complex (sphereCoordinate)
open DiskSpec
open CoverdefsSpec (IsPlaneHyperbolic IsHyperbolic)
open RatdefsSpec (Rat)

private theorem finite_source (z : ℂ) : sphereFinite z ∈ (sphereCoordinate .finite).source :=
  OnePoint.coe_ne_infty z

private theorem finite_image_open {V : Set ℂ} (hV : IsOpen V) :
    IsOpen (sphereFinite '' V) :=
  OnePoint.isOpenEmbedding_coe.isOpenMap V hV

private theorem finite_image_hyperbolic {V : Set ℂ} (hV : IsOpen V)
    (hb : Bornology.IsBounded V) : IsHyperbolic (sphereFinite '' V) := by
  obtain ⟨R, hR, hball⟩ := hb.subset_ball_lt 0 (0 : ℂ)
  have hnorm (z : ℂ) (hz : z ∈ V) : ‖z‖ < R := by
    simpa [Metric.mem_ball, dist_zero_right] using hball hz
  have hout (z : ℂ) (hz : R ≤ ‖z‖) : sphereFinite z ∉ sphereFinite '' V := by
    rintro ⟨w, hw, he⟩
    rw [← D12Complex.sphereFinite_injective he] at hz
    exact (hnorm w hw).not_ge hz
  have hp : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
  have hn : ‖-(R : ℂ)‖ = R := by rw [norm_neg, hp]
  refine isHyperbolic_of_omitsThree _ (finite_image_open hV)
    ⟨sphereFinite (R : ℂ), hout _ hp.ge, sphereFinite (-(R : ℂ)), hout _ hn.ge,
      sphereInfty, ?_, ?_, OnePoint.coe_ne_infty _, OnePoint.coe_ne_infty _⟩
  · rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  · intro h
    have he := congrArg Complex.re (D12Complex.sphereFinite_injective h)
    simp at he
    linarith

private theorem finite_image_coordinates (V : Set ℂ) :
    sphereCoordinate .finite '' (sphereFinite '' V) = V := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact hw
  · intro hz
    exact ⟨sphereFinite z, mem_image_of_mem _ hz, rfl⟩

private theorem finite_image_radius {V : Set ℂ} (hV : IsHyperbolic (sphereFinite '' V)) :
    IsPlaneHyperbolic V ∧ ∀ z ∈ V,
      coveringRadius (sphereFinite '' V) (sphereFinite z) =
        sphericalDensity z * planeCoveringRadius V z := by
  have hsource : sphereFinite '' V ⊆ (sphereCoordinate .finite).source := by
    rintro _ ⟨z, _, rfl⟩
    exact finite_source z
  obtain ⟨hplane, heq⟩ := coveringRadius_coordinate .finite hV hsource
  rw [finite_image_coordinates] at hplane heq
  refine ⟨hplane, fun z hz => ?_⟩
  have h := (heq (sphereFinite z) (mem_image_of_mem _ hz)).1
  change coveringRadius (sphereFinite '' V) (sphereFinite z) / sphericalDensity z =
    planeCoveringRadius V z at h
  have hd : 0 < sphericalDensity z := by
    unfold DiskSpec.sphericalDensity
    positivity
  exact (div_eq_iff hd.ne').mp h |>.trans (mul_comm _ _)

private theorem bounded_plane_hyperbolic {V : Set ℂ} (hV : IsOpen V)
    (hb : Bornology.IsBounded V) : IsPlaneHyperbolic V :=
  (finite_image_radius (finite_image_hyperbolic hV hb)).1

theorem planeRadius_isGreatest : planeRadius_isGreatest_type := by
  intro V hV hb z hz
  exact coveringRadius_isGreatest (M := .plane) (bounded_plane_hyperbolic hV hb) hz

theorem planeRadius_cover : planeRadius_cover_type := by
  intro U V f hU hV hf z hz
  exact (coveringRadius_comp_eq (M := .plane) (N := .plane)
    (bounded_plane_hyperbolic hf.1.1 hU) (bounded_plane_hyperbolic hf.2.1 hV) hf z hz).symm

private theorem zero_mem_unitDisk : (0 : ℂ) ∈ unitDisk :=
  Metric.mem_ball_self zero_lt_one

theorem planeRadius_gain : planeRadius_gain_type := by
  intro U V hU hV hb hc hcl
  have hsub : U ⊆ V := subset_closure.trans hcl
  obtain ⟨δ, hδ, hthick⟩ := hc.exists_thickening_subset_open hV hcl
  obtain ⟨R, hR, hball⟩ := hb.subset_ball_lt 0 (0 : ℂ)
  let η := δ / (2 * R)
  have hη : 0 < η := by dsimp [η]; positivity
  have hηδ : η * (2 * R) = δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨η, hη, fun z hz => ?_⟩
  obtain ⟨g, hg, hmap, hgz, hderiv⟩ := (planeRadius_isGreatest hU (hb.subset hsub) z hz).1
  let G : ℂ → ℂ := fun w => z + ((1 + η : ℝ) : ℂ) * (g w - z)
  have hG (w : ℂ) (hw : w ∈ unitDisk) :
      HasDerivAt G (((1 + η : ℝ) : ℂ) * deriv g w) w :=
    (((hg.2 w hw).hasDerivAt.sub_const z).const_mul _).const_add z
  have hmapG : MapsTo G unitDisk V := by
    intro w hw
    apply hthick
    refine Metric.mem_thickening_iff.mpr ⟨g w, subset_closure (hmap hw), ?_⟩
    have hwR : ‖g w‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hball (hsub (hmap hw))
    have hzR : ‖z‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hball (hsub hz)
    have hdist : ‖g w - z‖ < 2 * R :=
      (norm_sub_le _ _).trans_lt (by linarith)
    have he : G w - g w = (η : ℂ) * (g w - z) := by
      dsimp [G]
      push_cast
      ring
    rw [dist_eq_norm, he, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, ← hηδ]
    exact mul_lt_mul_of_pos_left hdist hη
  apply (planeRadius_isGreatest hV hb z (hsub hz)).2
  refine ⟨G, ⟨Metric.isOpen_ball, fun w hw => (hG w hw).differentiableAt⟩,
    hmapG, by simp [G, hgz], ?_⟩
  rw [(hG 0 zero_mem_unitDisk).deriv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < 1 + η), hderiv]

theorem planeRadius_bounds : planeRadius_bounds_type := by
  intro V K hV hb hK hKV
  obtain ⟨a, ha, hthick⟩ := hK.exists_thickening_subset_open hV hKV
  obtain ⟨R, hR, hball⟩ := hb.subset_ball_lt 0 (0 : ℂ)
  refine ⟨a, 2 * R, ha, by positivity, fun z hz => ?_⟩
  have hrad := planeRadius_isGreatest hV hb z (hKV hz)
  constructor
  · let g : ℂ → ℂ := fun w => z + (a : ℂ) * w
    have hd (w : ℂ) : HasDerivAt g (a : ℂ) w := by
      simpa [g] using ((hasDerivAt_id w).const_mul (a : ℂ)).const_add z
    apply hrad.2
    refine ⟨g, ⟨Metric.isOpen_ball, fun w _ => (hd w).differentiableAt⟩, ?_,
      by simp [g], ?_⟩
    · intro w hw
      apply hthick
      apply Metric.ball_subset_thickening hz a
      rw [Metric.mem_ball, dist_eq_norm]
      have hw' : ‖w‖ < 1 := by simpa [unitDisk, disk, Metric.mem_ball, dist_zero_right] using hw
      rw [show g w - z = (a : ℂ) * w by simp [g], norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos ha]
      simpa only [mul_one] using mul_lt_mul_of_pos_left hw' ha
    · rw [(hd 0).deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  · obtain ⟨g, hg, hmap, hgz, hderiv⟩ := hrad.1
    rw [hderiv, ← div_one (2 * R)]
    apply Complex.norm_deriv_le_div_of_mapsTo_ball (fun w hw => (hg.2 w hw).differentiableWithinAt)
      _ zero_lt_one
    intro w hw
    have hwR : ‖g w‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hball (hmap hw)
    have hzR : ‖z‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hball (hKV hz)
    rw [Metric.mem_closedBall, dist_eq_norm, hgz]
    exact (norm_sub_le _ _).trans (by linarith)

private theorem finite_derivative_norm {F : S → S} (hF : SphereHolomorphicOn univ F)
    {z w : ℂ} (hw : F (sphereFinite z) = sphereFinite w) :
    sphereSphericalDeriv F (sphereFinite z) =
      ‖deriv (fun t => finiteChart (F (sphereFinite t))) z‖ *
        sphericalDensity w / sphericalDensity z := by
  have h := Germs.derivative_norm_in_charts (M := .sphere) (N := .sphere)
    (U := univ) (x := sphereFinite z) .finite .finite hF (mem_univ _)
    (finite_source z) (by rw [hw]; exact finite_source w)
  change sphereSphericalDeriv F (sphereFinite z) =
    ‖deriv (fun t => finiteChart (F (sphereFinite t))) z‖ *
      sphericalDensity (finiteChart (F (sphereFinite z))) / sphericalDensity z at h
  rwa [hw] at h

private theorem julia_isClosed {d : ℕ} (f : Rat d) : IsClosed (juliaSet f) := by
  apply isOpen_compl_iff.mp
  change IsOpen (DynSpec.fatouSet f)ᶜᶜ
  rw [compl_compl]
  exact isOpen_sUnion fun _ h => h.1

theorem expansionRate : expansionRate_type := by
  intro d f U V hU hV hb hc hcl hf hJ hinv
  let J := juliaSet f
  let K := sphereFinite ⁻¹' J
  have hsub : U ⊆ V := subset_closure.trans hcl
  have hKU : K ⊆ U := by
    intro z hz
    obtain ⟨w, hw, he⟩ := hJ hz
    simpa only [D12Complex.sphereFinite_injective he] using hw
  have hK : IsCompact K :=
    hc.of_isClosed_subset ((julia_isClosed f).preimage D12Complex.continuous_sphereFinite)
      (hKU.trans subset_closure)
  have hU' := finite_image_hyperbolic hU (hb.subset hsub)
  have hV' := finite_image_hyperbolic hV hb
  have hUrad := (finite_image_radius hU').2
  have hVrad := (finite_image_radius hV').2
  let r := coveringRadius (sphereFinite '' V)
  obtain ⟨η, hη, hgain⟩ := planeRadius_gain hU hV hb hc hcl
  let Λ := 1 + η
  have hΛ : 1 < Λ := by dsimp [Λ]; linarith
  have hstep (x : S) (hx : x ∈ J) :
      Λ * r (f.val x) ≤ sphereSphericalDeriv f.val x * r x := by
    obtain ⟨z, hz, rfl⟩ := hJ hx
    have hcover : sphereSphericalDeriv f.val (sphereFinite z) *
        coveringRadius (sphereFinite '' U) (sphereFinite z) = r (f.val (sphereFinite z)) :=
      coveringRadius_comp_eq (M := .sphere) (N := .sphere) hU' hV' hf _ (mem_image_of_mem _ hz)
    have hr : Λ * coveringRadius (sphereFinite '' U) (sphereFinite z) ≤ r (sphereFinite z) := by
      dsimp [r]
      rw [hUrad z hz, hVrad z (hsub hz), mul_left_comm Λ]
      exact mul_le_mul_of_nonneg_left (hgain z hz)
        (by unfold DiskSpec.sphericalDensity; positivity)
    obtain ⟨w, hw, he⟩ := hJ (hinv hx)
    have hn : 0 ≤ sphereSphericalDeriv f.val (sphereFinite z) := by
      rw [finite_derivative_norm (rat_holomorphic f) he.symm]
      unfold DiskSpec.sphericalDensity
      positivity
    rw [← hcover, mul_left_comm Λ]
    exact mul_le_mul_of_nonneg_left hr hn
  obtain ⟨a, b, ha, hb', hbounds⟩ := planeRadius_bounds hV hb hK (hKU.trans hsub)
  obtain ⟨R, hR, hball⟩ := hb.subset_ball_lt 0 (0 : ℂ)
  let m : ℝ := (1 + R ^ 2)⁻¹
  have hm : 0 < m := by dsimp [m]; positivity
  have hrbounds (x : S) (hx : x ∈ J) : m * a ≤ r x ∧ r x ≤ b := by
    obtain ⟨z, hz, rfl⟩ := hJ hx
    obtain ⟨hlow, hupp⟩ := hbounds z hx
    have hzR : ‖z‖ < R := by
      simpa [Metric.mem_ball, dist_zero_right] using hball (hsub hz)
    have hdlo : m ≤ sphericalDensity z := by
      unfold m DiskSpec.sphericalDensity
      apply inv_anti₀ (by positivity)
      gcongr
    have hdhi : sphericalDensity z ≤ 1 := by
      unfold DiskSpec.sphericalDensity
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg ‖z‖] : 1 ≤ 1 + ‖z‖ ^ 2)
    dsimp [r]
    rw [hVrad z (hsub hz)]
    constructor
    · exact mul_le_mul hdlo hlow ha.le (hm.le.trans hdlo)
    · calc
        _ ≤ sphericalDensity z * b := mul_le_mul_of_nonneg_left hupp (hm.le.trans hdlo)
        _ ≤ b := by simpa using mul_le_mul_of_nonneg_right hdhi hb'.le
  have hiterJ (n : ℕ) : MapsTo (RatdefsSpec.ratIterate f n) J J := by
    intro x hx
    exact hinv.iterate n hx
  have hhol (n : ℕ) : SphereHolomorphicOn univ (RatdefsSpec.ratIterate f n) := by
    obtain ⟨q, hq⟩ := rat_iterate f n
    rw [← hq]
    exact rat_holomorphic q
  have hnonneg (n : ℕ) (x : S) (hx : x ∈ J) :
      0 ≤ sphereSphericalDeriv (RatdefsSpec.ratIterate f n) x := by
    obtain ⟨z, _, rfl⟩ := hJ hx
    obtain ⟨w, _, he⟩ := hJ (hiterJ n hx)
    rw [finite_derivative_norm (hhol n) he.symm]
    unfold DiskSpec.sphericalDensity
    positivity
  have htel (n : ℕ) (x : S) (hx : x ∈ J) :
      Λ ^ n * r (RatdefsSpec.ratIterate f n x) ≤ sphereSphericalDeriv (RatdefsSpec.ratIterate f n) x * r x := by
    induction n generalizing x with
    | zero =>
      obtain ⟨z, _, rfl⟩ := hJ hx
      have hbase := finite_derivative_norm (hhol 0) (rfl :
        RatdefsSpec.ratIterate f 0 (sphereFinite z) = sphereFinite z)
      change sphereSphericalDeriv id (sphereFinite z) = ‖deriv id z‖ *
        sphericalDensity z / sphericalDensity z at hbase
      have hd : sphericalDensity z ≠ 0 := by
        unfold DiskSpec.sphericalDensity
        positivity
      rw [(hasDerivAt_id z).deriv, norm_one, one_mul, div_self hd] at hbase
      change Λ ^ 0 * r (sphereFinite z) ≤ sphereSphericalDeriv id (sphereFinite z) * r (sphereFinite z)
      simp [hbase]
    | succ n ih =>
      have hchain : sphereSphericalDeriv (RatdefsSpec.ratIterate f n.succ) x =
          sphereSphericalDeriv (RatdefsSpec.ratIterate f n) (f.val x) * sphereSphericalDeriv f.val x :=
        Germs.derivative_norm_comp (M := .sphere) (N := .sphere) (P := .sphere)
          (rat_holomorphic f) (hhol n) (mapsTo_univ _ _) (mem_univ _)
      change Λ ^ n.succ * r (RatdefsSpec.ratIterate f n (f.val x)) ≤ _
      rw [hchain]
      calc
        _ = Λ * (Λ ^ n * r (RatdefsSpec.ratIterate f n (f.val x))) := by rw [pow_succ]; ring
        _ ≤ Λ * (sphereSphericalDeriv (RatdefsSpec.ratIterate f n) (f.val x) * r (f.val x)) :=
          mul_le_mul_of_nonneg_left (ih _ (hinv hx)) (zero_lt_one.trans hΛ).le
        _ = sphereSphericalDeriv (RatdefsSpec.ratIterate f n) (f.val x) * (Λ * r (f.val x)) := by ring
        _ ≤ sphereSphericalDeriv (RatdefsSpec.ratIterate f n) (f.val x) *
            (sphereSphericalDeriv f.val x * r x) :=
          mul_le_mul_of_nonneg_left (hstep x hx) (hnonneg n _ (hinv hx))
        _ = _ := (mul_assoc _ _ _).symm
  refine ⟨m * a / b, Λ, by positivity, hΛ, fun n x hx => ?_⟩
  have he : Λ ^ n * (m * a) ≤ sphereSphericalDeriv (RatdefsSpec.ratIterate f n) x * b :=
    ((mul_le_mul_of_nonneg_left (hrbounds _ (hiterJ n hx)).1
      (pow_nonneg (zero_lt_one.trans hΛ).le n)).trans (htel n x hx)).trans
      (mul_le_mul_of_nonneg_left (hrbounds x hx).2 (hnonneg n x hx))
  rw [div_mul_eq_mul_div, div_le_iff₀ hb']
  rw [mul_comm (m * a) (Λ ^ n)]
  exact he

end YeChenII
