import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnPullthick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.CoverFill
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Quarter
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.Algebra.GroupWithZero

noncomputable section

open Set Function
open scoped Topology
open Filter

namespace YeChenII

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private triple_of_separation hyperbolic_of_triple boundary_le_dist boundary_pos
  le_boundary half_le_arctan
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private sphericalDiam_le sphericalDiam_mono small_ball_exterior
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill
open private exists_rotation_center sphericalDist_comm sphericalDist_triangle dist_zero_finite dist_zero_infty
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private rational_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnFill
open private locallyPathConnected_of_basis model_basis from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Lift
open private disk_cover_injective_of_simply_connected_image from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.CoverFill
open private holomorphic_restrict holomorphic_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private disk_mapsTo_component from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private sphere_distance_control diskDistance_zero_upper from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick

local notation "S" => DiskSpec.S
local notation "sphereFinite" => DiskSpec.sphereFinite
local notation "sphereInfty" => DiskSpec.sphereInfty
local notation "disk" => DiskSpec.disk
local notation "unitDisk" => DiskSpec.unitDisk
local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "sphericalDiam" => DiskSpec.sphericalDiam
local notation "sphericalDensity" => DiskSpec.sphericalDensity
local notation "rotationAt" => DiskSpec.rotationAt
local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
local notation "ratIterate" => RatdefsSpec.ratIterate

private abbrev pullbackSphericalMetric : MetricSpace S := sphericalSpace
attribute [local instance] pullbackSphericalMetric

namespace EnPullthick

open DiskSpec CoverdefsSpec GermSpec Germs RatdefsSpec RadiusSpec
open D12Complex (SphereCoordinate sphereCoordinate finiteCoordinate)

private def Omissions (σ : ℝ) (U : Set S) : Prop :=
  ∃ a ∉ U, ∃ b ∉ U, ∃ c ∉ U,
    σ ≤ sphericalDist a b ∧ σ ≤ sphericalDist a c ∧ σ ≤ sphericalDist b c

private theorem Omissions.nonempty {σ : ℝ} {U : Set S} (h : Omissions σ U) : Uᶜ.Nonempty :=
  ⟨h.choose, h.choose_spec.1⟩

/-- Normality gives one disk of small spherical oscillation for the whole family. -/
private theorem omitted_disk_images {σ ε : ℝ} (hσ : 0 < σ) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ {p : ℂ → S},
      PlaneSphereHolomorphicOn unitDisk p → Omissions σ (p '' unitDisk) →
      MapsTo p (Metric.closedBall 0 r) (sphericalDisk (p 0) ε) := by
  let family : Set (ℂ → S) :=
    {p | Holomorphic (M := .plane) (N := .sphere) unitDisk p ∧
      ∃ t : MobiusSpec.MobiusTriple, MobiusSpec.tripleSeparation σ t ∧
        MovingSpec.OmitsTriple unitDisk p (fun _ => t)}
  have hn : NormalSpec.NormalOn unitDisk family :=
    (separatedOmissions (M := .plane) (U := unitDisk) σ Metric.isOpen_ball hσ).1
  by_contra! h
  have hw (n : ℕ) : ∃ p ∈ family, ∃ z ∈ Metric.closedBall (0 : ℂ) (1 / (n + 2 : ℝ)),
      ε ≤ sphericalDist (p 0) (p z) := by
    let r : ℝ := 1 / (n + 2 : ℝ)
    have hr : 0 < r := by positivity
    have hr₁ : r < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    obtain ⟨p, hp, ho, hbad⟩ := h r hr hr₁
    have hbad' : ∃ z ∈ Metric.closedBall (0 : ℂ) r, p z ∉ sphericalDisk (p 0) ε := by
      simpa only [MapsTo, not_forall, exists_prop] using hbad
    obtain ⟨z, hz, hz'⟩ := hbad'
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := ho
    obtain ⟨t, ht, hsep⟩ := triple_of_separation hσ hab hac hbc
    refine ⟨p, ⟨hp, t, hsep, ?_⟩, z, hz, ?_⟩
    · intro w hw
      simpa only [ht] using
        (show p w ≠ a ∧ p w ≠ b ∧ p w ≠ c from
          ⟨fun e => ha ⟨w, hw, e⟩, fun e => hb ⟨w, hw, e⟩, fun e => hc ⟨w, hw, e⟩⟩)
    · exact le_of_not_gt hz'
  choose p hp z hz hz' using hw
  obtain ⟨n, g, hnmono, hg, hlim⟩ := hn.2 p hp
  let K := Metric.closedBall (0 : ℂ) (1 / 2)
  have hK : K ⊆ unitDisk := Metric.closedBall_subset_ball (by norm_num)
  have h0 : (0 : ℂ) ∈ K := Metric.mem_closedBall_self (by norm_num)
  have hzlim : Filter.Tendsto (z ∘ n) Filter.atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hupper : Filter.Tendsto (fun m : ℕ => 1 / ((n m : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      simp only [one_div]
      change Tendsto ((fun a : ℝ => a⁻¹) ∘ (fun m : ℕ => (n m : ℝ) + 2)) atTop (𝓝 0)
      exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (2 : ℝ)
        (tendsto_natCast_atTop_atTop.comp hnmono.tendsto_atTop))
    exact squeeze_zero (fun _ => dist_nonneg) (fun m => hz (n m)) hupper
  have hzk (m : ℕ) : z (n m) ∈ K := by
    refine (Metric.mem_closedBall.mp (hz (n m))).trans ?_
    change 1 / ((n m : ℝ) + 2) ≤ (1 : ℝ) / 2
    exact (div_le_div_iff_of_pos_left one_pos (by positivity : 0 < (n m : ℝ) + 2) (by norm_num)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) (n m)])
  have hgz := (hg.continuousAt (Metric.isOpen_ball.mem_nhds (hK h0))).tendsto.comp hzlim
  have hsmall : ∀ᶠ m in Filter.atTop, dist (g (z (n m))) (g 0) < ε / 3 :=
    (Metric.tendsto_nhds.mp hgz) _ (by positivity)
  obtain ⟨m, hm, hmg⟩ := ((hlim.2 K (isCompact_closedBall _ _) hK (ε / 3) (by positivity)).and
    hsmall).exists
  have hnear (w : ℂ) (hw : w ∈ K) : dist (p (n m) w) (g w) < ε / 3 := by
    rw [sphericalSpace_dist]
    exact hm w hw
  have ht := dist_triangle (p (n m) 0) (g 0) (p (n m) (z (n m)))
  have ht' := dist_triangle (g 0) (g (z (n m))) (p (n m) (z (n m)))
  rw [dist_comm (g 0) (g (z (n m))), dist_comm (g (z (n m))) (p (n m) (z (n m)))] at ht'
  have hfar := hz' (n m)
  rw [sphericalSpace_dist] at ht
  linarith only [ht, ht', hmg, hfar, hnear 0 h0, hnear _ (hzk m)]

private theorem centered_ball {x : S} {t : ℝ} (ht : 0 < t) (htπ : t < Real.pi / 4) :
    Nonempty (↥(sphericalDisk x t) ≃ₜ ↥unitDisk) ∧
      Real.pi / 3 ≤ sphericalDiam (sphericalDisk x t)ᶜ := by
  obtain ⟨c, u, hcx, _⟩ := exists_rotation_center x
  have hπ : t < Real.pi / 2 := by linarith only [htπ, Real.pi_pos]
  have htan := Real.tan_pos_of_pos_of_lt_pi_div_two ht hπ
  let R := rotationAt c u x
  have hi : Isometry R := Isometry.of_dist_eq fun a b => by
    simp only [sphericalSpace_dist]
    exact (rotationAt_isometry c u x).2 a b
  let e := Homeomorph.mulLeft₀ (Real.tan t : ℂ) (by exact_mod_cast htan.ne')
  have he : Topology.IsEmbedding (A c u x (Real.tan t)) :=
    hi.isEmbedding.comp ((OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding.comp e.isEmbedding)
  have hball : DiskSpec.A c u x (Real.tan t) '' unitDisk = sphericalDisk x t := by
    simpa only [div_self htan.ne', DiskSpec.unitDisk] using physicalChart_disk c u x hcx _ htan t ht.le hπ
  refine ⟨⟨((he.homeomorphImage unitDisk).trans (.setCongr hball)).symm⟩, ?_⟩
  obtain ⟨hconn, hdiam⟩ := small_ball_exterior x ht htπ
  exact hdiam.trans (sphericalDiam_mono hconn.nonempty fun y hy hyt =>
    (not_lt_of_ge (show t ≤ sphericalDist x y from le_of_lt hy)) hyt)

/-- Apply the plane quarter theorem after rotating the center to zero. -/
private theorem quarter_cover {U : Set S} {x : S} {p : ℂ → S} {r : ℝ}
    (hp : IsPointedDiskCover U x p) (hr : 0 < r) (hr₁ : r < 1)
    (hcompl : Uᶜ.Nonempty) (hinj : InjOn p (disk 0 r))
    (hsmall : MapsTo p (disk 0 r) (sphericalDisk x (Real.pi / 4))) :
    (r / 8) * coveringRadius U x ≤ boundaryDistance U x := by
  obtain ⟨c, u, hcx, hcenter⟩ := exists_rotation_center x
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u x
  let R := D12Complex.Mobius.mobiusMap M
  let Q := D12Complex.Mobius.mobiusMap (D12Complex.Mobius.inverseCoefficients M)
  have hInv := D12Complex.Mobius.mobiusMap_inverse M hM
  have hR : ∀ a b, sphericalDist (R a) (R b) = sphericalDist a b := by
    rw [show R = rotationAt c u x from hrot.symm]
    exact (rotationAt_isometry c u x).2
  have hR0 : R (sphereFinite 0) = x := by rw [show R = rotationAt c u x from hrot.symm]; exact hcenter
  let q := Q ∘ p
  let g := finiteCoordinate ∘ q
  have hsub : disk 0 r ⊆ unitDisk := Metric.ball_subset_ball hr₁.le
  have hp' := holomorphic_restrict (M := .plane) (N := .sphere) hp.2.1.1 Metric.isOpen_ball hsub
  have hq : Holomorphic (M := .plane) (N := .sphere) (disk 0 r) q :=
    holomorphic_comp hp' (D12Complex.Mobius.mobiusMap_holomorphic _
      (D12Complex.Mobius.regular_inverseCoefficients M hM)) (mapsTo_univ _ _)
  have h0 : (0 : ℂ) ∈ disk 0 r := Metric.mem_ball_self hr
  have hq0 : q 0 = sphereFinite 0 := by
    change Q (p 0) = _
    rw [hp.2.2, ← hR0]
    exact hInv.1 _
  have hdist (z : ℂ) : sphericalDist (sphereFinite 0) (q z) = sphericalDist x (p z) := by
    rw [← hR, hR0]
    exact congrArg (sphericalDist x) (hInv.2 (p z))
  have hfin {z : ℂ} (hz : z ∈ disk 0 r) : q z ≠ sphereInfty := by
    have hs := hsmall hz
    change sphericalDist x (p z) < Real.pi / 4 at hs
    intro he
    rw [← hdist z, he, dist_zero_infty] at hs
    linarith only [hs, Real.pi_pos]
  have hco {z : ℂ} (hz : z ∈ disk 0 r) : sphereFinite (g z) = q z := by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp (hfin hz)
    change sphereFinite (finiteCoordinate (q z)) = q z
    rw [← hw]
    rfl
  have hg0 : g 0 = 0 := by change finiteCoordinate (q 0) = _; rw [hq0]; rfl
  have hg : UnivalentOn (disk 0 r) g := by
    refine ⟨⟨Metric.isOpen_ball, fun z hz => ?_⟩, fun z hz w hw eq => ?_⟩
    · have h := ((holomorphic_iff _ _).mp hq).2 z hz
      exact (h.2 () .finite (mem_univ _) (hfin hz)).differentiableAt
    · apply hinj hz hw
      calc
        p z = R (q z) := (hInv.2 _).symm
        _ = R (q w) := by rw [← hco hz, ← hco hw, eq]
        _ = p w := hInv.2 _
  have hder : derivativeNorm (M := .plane) (N := .sphere) p 0 = ‖deriv g 0‖ := by
    have hlim := derivative_norm_distance_limit hp' h0
    have hlim' := derivative_norm_distance_limit hq h0
    have heq : (fun y : ℂ => sphericalDist (q y) (q 0) / dist y 0) =
        (fun y : ℂ => sphericalDist (p y) (p 0) / dist y 0) := by
      funext y
      rw [hq0, sphericalDist_comm (q y), hdist, hp.2.2, sphericalDist_comm x]
    change Filter.Tendsto (fun y : ℂ => sphericalDist (q y) (q 0) / dist y 0) _ _ at hlim'
    rw [heq] at hlim'
    have he := tendsto_nhds_unique hlim hlim'
    rw [he]
    have hd := derivative_norm_in_charts (M := .plane) (N := .sphere) () .finite hq h0 (mem_univ _) (hfin h0)
    change derivativeNorm (M := .plane) (N := .sphere) q 0 = ‖deriv g 0‖ * sphericalDensity (g 0) / 1 at hd
    simpa [hg0, DiskSpec.sphericalDensity] using hd
  let ρ := r * ‖deriv g 0‖ / 4
  have hρ : 0 ≤ ρ := by positivity
  have hquarter : disk 0 ρ ⊆ g '' disk 0 r := by
    simpa only [hg0] using quarter g 0 r hr hg
  have hgsize {z : ℂ} (hz : z ∈ disk 0 r) : ‖g z‖ < 1 := by
    have hh := hsmall hz
    change sphericalDist x (p z) < Real.pi / 4 at hh
    rwa [← hdist, ← hco hz, dist_zero_finite, ← Real.arctan_one, Real.arctan_strictMono.lt_iff_lt] at hh
  have hρ₁ : ρ ≤ 1 := by
    by_contra! h
    have h1 : (1 : ℂ) ∈ disk 0 ρ := by simpa [DiskSpec.disk, Metric.mem_ball] using h
    obtain ⟨z, hz, he⟩ := hquarter h1
    simpa [he] using hgsize hz
  have hball : sphericalDisk x (Real.arctan ρ) ⊆ U := by
    have h := physicalChart_disk c u x hcx 1 one_pos (Real.arctan ρ)
      (Real.arctan_nonneg.mpr hρ) (Real.arctan_lt_pi_div_two _)
    rw [Real.tan_arctan, div_one] at h
    rw [← h]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hquarter hw
    have hAz : DiskSpec.A c u x 1 (g z) = p z := by
      change rotationAt c u x (sphereFinite ((↑(1 : ℝ) : ℂ) * g z)) = p z
      rw [Complex.ofReal_one, one_mul]
      change YeChenII.rotationAt c u x (sphereFinite (g z)) = p z
      rw [hrot, hco hz]
      exact hInv.2 _
    rw [hAz]
    exact connectedComponentIn_subset U x (hp.2.1.2.2.1.choose (hsub hz))
  have hb := le_boundary hcompl fun a ha => le_of_not_gt fun h => ha (hball h)
  have hradius := (pointedDiskCover_radius (M := .sphere) hp).1
  change coveringRadius U x = derivativeNorm (M := .plane) (N := .sphere) p 0 at hradius
  rw [hradius, hder]
  exact (show r / 8 * ‖deriv g 0‖ = ρ / 2 by dsimp [ρ]; ring).le.trans
    ((half_le_arctan hρ hρ₁).trans hb)

/-- A cover of a simply connected target is injective on each smaller disk. -/
private theorem simply_connected_radius {σ : ℝ} (hσ : 0 < σ) :
    ∃ l : ℝ, 0 < l ∧ ∀ {U : Set S}, IsOpen U → IsSimplyConnected U → Omissions σ U →
      ∀ x ∈ U, l * coveringRadius U x ≤ boundaryDistance U x := by
  obtain ⟨r, hr, hr₁, hsmall⟩ := omitted_disk_images hσ (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 4))
  refine ⟨r / 8, by positivity, ?_⟩
  intro U ho hs hU x hx
  obtain ⟨p, hp⟩ := (hyperbolic_of_triple ho hσ hU).2 x hx
  have hcomp : connectedComponentIn U x = U :=
    hs.isPathConnected.isConnected.2.connectedComponentIn hx
  have hcover : IsPlaneSphereHolomorphicCover unitDisk U p := hcomp ▸ hp.2.1
  have hsub : disk 0 r ⊆ unitDisk := Metric.ball_subset_ball hr₁.le
  have hm : MapsTo p unitDisk U := hcover.2.2.1.choose
  have hinj := disk_cover_injective_of_simply_connected_image hcover hr₁ ho hs
    (Subset.rfl : U ⊆ U) (hm.mono_left hsub)
  have hO : Omissions σ (p '' unitDisk) := by
    obtain ⟨a, ha, b, hb, c, hc, hsep⟩ := hU
    exact ⟨a, fun ⟨z, hz, e⟩ => ha (e ▸ hm hz), b, fun ⟨z, hz, e⟩ => hb (e ▸ hm hz),
      c, fun ⟨z, hz, e⟩ => hc (e ▸ hm hz), hsep⟩
  apply quarter_cover hp hr hr₁ hU.nonempty hinj
  rw [← hp.2.2]
  exact (hsmall hcover.1 hO).mono_left Metric.ball_subset_closedBall

/-- Lift the terminal map to the pointed cover and apply Schwarz–Pick there. -/
private theorem terminal_image {U : Set S} {y : S} {q : ℂ → S} {l r : ℝ}
    (hU : IsHyperbolic U) (hy : y ∈ U) (hc : Uᶜ.Nonempty)
    (hl : 0 < l) (hcmp : ∀ x ∈ U, l * coveringRadius U x ≤ boundaryDistance U x)
    (hq : PlaneSphereHolomorphicOn unitDisk q) (hm : MapsTo q unitDisk U) (hq0 : q 0 = y)
    (hr : r ≤ 1 / 2) (hrl : 4 * r < l * Real.log (3 / 2)) :
    MapsTo q (Metric.closedBall 0 r) (sphericalDisk y (boundaryDistance U y / 2)) := by
  have hδ := boundary_pos hU.1 hc hy
  obtain ⟨p, hp⟩ := hU.2 y hy
  have hmC := disk_mapsTo_component (M := .sphere) hq hm
  rw [hq0] at hmC
  have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self one_pos
  obtain ⟨g, hg, hgD, hg0, hpg, _⟩ := Lift.pointed_holomorphic_lift
    (A := .plane) (E := .plane) («B» := .sphere) Lift.unitDisk_simplyConnected hp.2.1
    hq hmC h0 h0 (hp.2.2.trans hq0.symm)
  intro z hz
  have hzn : ‖z‖ ≤ r := by simpa [Metric.mem_closedBall] using hz
  have hzD : z ∈ unitDisk := by
    change dist z 0 < 1
    rw [dist_zero_right]
    exact hzn.trans_lt (hr.trans_lt (by norm_num))
  have hSP := (diskSchwarzPick g hg hgD 0 h0).1 z hzD
  rw [hg0] at hSP
  have hdist := sphere_distance_control hl hcmp hp (hgD hzD)
  have hupper := hSP.trans (diskDistance_zero_upper (hzn.trans hr))
  have he : Real.exp (SchwarzSpec.diskDistance 0 (g z) / l) < 3 / 2 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2), Real.exp_lt_exp, div_lt_iff₀ hl]
    linarith only [hupper, hzn, hrl]
  change sphericalDist y (q z) < boundaryDistance U y / 2
  rw [← hpg hzD, sphericalDist_comm y]
  have hfactor : Real.exp (SchwarzSpec.diskDistance 0 (g z) / l) - 1 < 1 / 2 := by
    linarith only [he]
  exact hdist.trans_lt ((mul_lt_mul_of_pos_left hfactor hδ).trans_eq (by ring))

private theorem ratIterate_holomorphic {d : ℕ} (f : Rat d) (j : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f j) := by
  change Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[j])
  induction j with
  | zero => exact holomorphic_id
  | succ j ih =>
    rw [iterate_succ]
    exact holomorphic_comp (rat_holomorphic f) ih (mapsTo_univ _ _)

private theorem terminal_eq {d : ℕ} (f : Rat d) {k : ℕ} {V : Set S} {x : S}
    (hV : IsOpen V) (hx : ratIterate f k x ∈ V) :
    ratIterate f k '' connectedComponentIn ((ratIterate f k) ⁻¹' V) x =
      connectedComponentIn V (ratIterate f k x) := by
  have hn : ∃ a b, f.val a ≠ f.val b := by
    by_contra! h
    exact rat_nonconstant f ⟨f.val sphereInfty, funext fun a => h a sphereInfty⟩
  have h := Proper.iterate_components (j := k) (rat_holomorphic f) hn hV (le_refl k) hx
  change (f.val^[k]) '' connectedComponentIn ((f.val^[k]) ⁻¹' V) x =
    connectedComponentIn V ((f.val^[k]) x)
  simpa only [Nat.sub_self, iterate_zero, preimage_id] using h.2.image_eq_of_mapsTo h.1.choose

end EnPullthick

open EnPullthick
open DiskSpec CoverdefsSpec GermSpec Germs RatdefsSpec RadiusSpec

theorem en_pullthick : EnPullthickSpec.en_pullthick_type := by
  intro d hd f 𝒱 h𝒱 σ hσ
  let : LocallyPathConnectedSpace S :=
    locallyPathConnected_of_basis (model_basis (M := .sphere))
  obtain ⟨ν, hν, _, hfill⟩ := cover_fill hd f
  let ε := min (ν / 3) (Real.pi / 8)
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨r₀, hr₀, hr₀₁, hsmall⟩ := omitted_disk_images hσ hε
  obtain ⟨ls, hls, hsc⟩ := simply_connected_radius hσ
  obtain ⟨_, lt, _, hlt, _, hct⟩ := enThick_stable h𝒱
  let l := min ls lt
  have hl : 0 < l := lt_min hls hlt
  let r := min r₀ (min (1 / 2) (l * Real.log (3 / 2) / 8))
  have hr : 0 < r := lt_min hr₀ (lt_min (by norm_num)
    (div_pos (mul_pos hl (Real.log_pos (by norm_num))) (by norm_num)))
  have hr₀' : r ≤ r₀ := min_le_left _ _
  have hrhalf : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁ : r < 1 := hr₀'.trans_lt hr₀₁
  have hrl : 4 * r < l * Real.log (3 / 2) := by
    have hh : r ≤ l * Real.log (3 / 2) / 8 := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [hh, hr]
  have hO {W : Set S} (hW : W ∈ EnPullthickSpec.pullbackFamily f 𝒱 σ) : Omissions σ W := by
    obtain ⟨V, k, x, hV, htV, hx, hw, ho⟩ := hW
    simpa [Omissions, RatdefsSpec.ratIterate] using ho 0 (Nat.zero_le k)
  refine ⟨⟨σ, hσ, fun U hU => hO hU⟩, r / 8, 1, by positivity, one_pos, ?_⟩
  intro W hW
  have hOW := hO hW
  obtain ⟨V, k, a, hV, htV, ha, rfl, ho⟩ := hW
  let W := connectedComponentIn ((ratIterate f k) ⁻¹' V) a
  have hWopen : IsOpen W := (hV.preimage ((rational_continuous f).iterate k)).connectedComponentIn
  have hWh := hyperbolic_of_triple hWopen hσ hOW
  refine ⟨hWopen, fun x hx => ⟨?_, ?_⟩⟩
  · have hxV := connectedComponentIn_subset _ _ hx
    have hWx : connectedComponentIn ((ratIterate f k) ⁻¹' V) x = W :=
      (connectedComponentIn_eq hx).symm
    have hWconn : IsConnected W :=
      isConnected_connectedComponentIn_iff.mpr (show a ∈ (ratIterate f k) ⁻¹' V from ha)
    have hxC : connectedComponentIn W x = W := hWconn.2.connectedComponentIn hx
    let y := ratIterate f k x
    let T := connectedComponentIn V y
    have hyT : y ∈ T := mem_connectedComponentIn hxV
    have hTo : IsOpen T := hV.connectedComponentIn
    have himage : ratIterate f k '' W = T := by
      rw [← hWx]; exact terminal_eq f hV hxV
    have hOT : Omissions σ T := himage ▸ ho k le_rfl
    have hTh := hyperbolic_of_triple hTo hσ hOT
    have hTcmp : ∀ z ∈ T, l * coveringRadius T z ≤ boundaryDistance T z := by
      intro z hz
      have hR : 0 ≤ coveringRadius T z := by
        obtain ⟨p, hp⟩ := hTh.2 z hz
        exact (pointedDiskCover_radius (M := .sphere) hp).2.le
      rcases htV with hmem | hs
      · have hm := hct T (Or.inl ⟨V, hmem, y, hxV, rfl⟩)
        exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hR).trans (hm.2 z hz).1
      · have he : T = V := hs.isPathConnected.isConnected.2.connectedComponentIn hxV
        have hh : l * coveringRadius T z ≤ ls * coveringRadius T z :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hR
        rw [he] at hh hz ⊢
        exact hh.trans (hsc hV hs (he ▸ hOT) z hz)
    obtain ⟨p, hp⟩ := hWh.2 x hx
    have hpW : IsPlaneSphereHolomorphicCover unitDisk W p := hxC ▸ hp.2.1
    have hpmap : MapsTo p unitDisk W := hpW.2.2.1.choose
    let g (j : ℕ) := ratIterate f j ∘ p
    have hgh (j : ℕ) : PlaneSphereHolomorphicOn unitDisk (g j) :=
      holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
        hpW.1 (ratIterate_holomorphic f j) (mapsTo_univ _ _)
    have hgsmall (j : ℕ) (hj : j ≤ k) :
        MapsTo (g j) (Metric.closedBall 0 r) (sphericalDisk (g j 0) ε) := by
      apply MapsTo.mono_left (hsmall (hgh j) ?_) (Metric.closedBall_subset_closedBall hr₀')
      obtain ⟨a₁, ha₁, b₁, hb₁, c₁, hc₁, hsep⟩ := ho j hj
      have hs : g j '' unitDisk ⊆ ratIterate f j '' W := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨p z, hpmap hz, rfl⟩
      exact ⟨a₁, fun h => ha₁ (hs h), b₁, fun h => hb₁ (hs h), c₁, fun h => hc₁ (hs h), hsep⟩
    have hgTm : MapsTo (g k) unitDisk T := by
      intro z hz
      rw [← himage]
      exact ⟨p z, hpmap hz, rfl⟩
    have hg0 : g k 0 = y := congrArg (ratIterate f k) hp.2.2
    have hgT := terminal_image hTh hyT hOT.nonempty hl hTcmp (hgh k) hgTm hg0 hrhalf hrl
    -- The boundary-distance bound keeps the terminal disk in the target.
    -- The absolute bound gives the complementary diameter needed for filling.
    let t := min (boundaryDistance T y / 2) ε
    let B := sphericalDisk y t
    have ht₀ : 0 < t := lt_min (half_pos (boundary_pos hTo hOT.nonempty hyT)) hε
    have htπ : t < Real.pi / 4 :=
      (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith only [Real.pi_pos]))
    obtain ⟨hBhomeo, hBdiam⟩ := centered_ball ht₀ htπ
    have hBo : IsOpen B := by
      have he : B = Metric.ball y t := by
        ext z
        change sphericalDist y z < t ↔ dist z y < t
        rw [sphericalSpace_dist, sphericalDist_comm y]
      rw [he]
      exact Metric.isOpen_ball
    have hBT : B ⊆ T := by
      intro z hz
      by_contra hn
      have hbd := boundary_le_dist (x := y) hn
      have hz' := (show sphericalDist y z < t from hz).trans_le (min_le_left _ _)
      linarith only [hbd, hz', boundary_pos hTo hOT.nonempty hyT]
    have hlast : ratIterate f k '' (p '' Metric.closedBall 0 r) ⊆ B := by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      have h₁ := hgT hz
      have h₂ := hgsmall k le_rfl hz
      rw [hg0] at h₂
      change sphericalDist y (g k z) < t
      exact lt_min (show sphericalDist y (g k z) < boundaryDistance T y / 2 from h₁)
        (show sphericalDist y (g k z) < ε from h₂)
    have hdiam (j : ℕ) (hj : j ≤ k) :
        sphericalDiam (ratIterate f j '' (p '' Metric.closedBall 0 r)) < ν := by
      rw [← image_comp]
      have him := hgsmall j hj
      apply lt_of_le_of_lt (b := 2 * ε)
      · have hne : (Metric.closedBall (0 : ℂ) r).Nonempty :=
          ⟨0, Metric.mem_closedBall_self hr.le⟩
        apply sphericalDiam_le (hne.image (g j))
        intro b hb c hc
        obtain ⟨z, hz, rfl⟩ := hb
        obtain ⟨w, hw, rfl⟩ := hc
        have hz' : sphericalDist (g j 0) (g j z) < ε := him hz
        have hw' : sphericalDist (g j 0) (g j w) < ε := him hw
        rw [sphericalDist_comm (g j 0) (g j z)] at hz'
        exact (sphericalDist_triangle (g j z) (g j 0) (g j w)).trans
          ((add_lt_add hz' hw').le.trans_eq (by ring))
      · linarith only [hν, min_le_left (ν / 3) (Real.pi / 8)]
    have hinj := (hfill (x := x) (U := B) hV hxV (hWx.symm ▸ hpW) hr.le hr₁
      hdiam hBo hBhomeo (hBT.trans (connectedComponentIn_subset _ _)) hBdiam hlast).2
    apply quarter_cover hp hr hr₁ hOW.nonempty hinj
    have hm := hgsmall 0 (Nat.zero_le k)
    intro z hz
    have hzz : sphericalDist x (p z) < ε := by
      have hh : sphericalDist (g 0 0) (g 0 z) < ε := hm (Metric.ball_subset_closedBall hz)
      simpa [g, RatdefsSpec.ratIterate, hp.2.2] using hh
    exact hzz.trans_le ((min_le_right _ _).trans (by linarith only [Real.pi_pos]))
  · simpa only [one_mul] using boundaryDistance_le_coveringRadius hWh hOW.nonempty x hx

end YeChenII
