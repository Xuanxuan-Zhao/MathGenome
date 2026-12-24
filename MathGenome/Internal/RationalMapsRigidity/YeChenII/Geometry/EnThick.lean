import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
import Mathlib.Analysis.ODE.Gronwall
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function MeasureTheory
open scoped ENNReal Topology

namespace YeChenII

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_eq_infDist boundary_pos hyperbolic_of_triple boundary_le_dist
  physical_center physical_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private exists_rotation_center sphericalDist_le_half_pi
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private cover_mapsTo holContinuous disk_mapsTo_component from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private diskDistance_zero diskDistance_triangle diskDistance_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private lift_distance_witness from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric

theorem enThick_perfect : ThicknessSpec.uniformlyThick_iff_uniformlyPerfect_complements_type :=
  uniformlyThick_iff_uniformlyPerfect_complements

theorem enThick_stable : ThicknessSpec.uniformlyThick_components_intersections_type :=
  uniformlyThick_components_intersections

namespace EnThick

open GermSpec RadiusSpec MetricSpec LiftSpec EnThickSpec
open D12Complex.Chordal (chordal chordal_half_chord Euclidean3)

local notation "δ" => CoverdefsSpec.boundaryDistance
local notation "R" => CoverdefsSpec.coveringRadius
local notation "D" => CoverdefsSpec.hyperbolicDistance
local notation "ρ" => CoverdefsSpec.hyperbolicDensity
local notation "d" => DiskSpec.sphericalDist
local notation "B" => DiskSpec.sphericalDisk
local notation "𝔻" => DiskSpec.unitDisk
local notation "S" => DiskSpec.S

private abbrev sphereMetric : MetricSpace S := sphericalSpace
attribute [local instance] sphereMetric

private theorem thicknessData {𝒰 : Set (Set S)} (h : CoverdefsSpec.IsUniformlyThick 𝒰) :
    ∃ l : ℝ, 0 < l ∧ ∀ U ∈ 𝒰, CoverdefsSpec.IsHyperbolic U ∧ Uᶜ.Nonempty ∧
      ∀ x ∈ U, l * R U x ≤ δ U x := by
  obtain ⟨⟨s, hs, ht⟩, l, b, hl, hb, hcmp⟩ := h
  refine ⟨l, hl, fun U hU => ⟨hyperbolic_of_triple (hcmp U hU).1 hs (ht U hU), ?_, ?_⟩⟩
  · obtain ⟨a, ha, _⟩ := ht U hU
    exact ⟨a, ha⟩
  · exact fun x hx => ((hcmp U hU).2 x hx).1

private theorem dist_sphere (x y : S) : dist x y = d x y := sphericalSpace_dist x y

private theorem d_nonneg (x y : S) : 0 ≤ d x y := dist_sphere x y ▸ dist_nonneg

private theorem d_comm (x y : S) : d x y = d y x := by
  rw [← dist_sphere, ← dist_sphere, dist_comm]

private theorem boundary_lip (U : Set S) (x y : S) :
    δ U y ≤ δ U x + d y x := by
  simp only [boundary_eq_infDist, ← sphericalSpace_dist]
  exact Metric.infDist_le_infDist_add_dist

private theorem d_le_stereographic (x y : S) :
    d x y ≤ ‖D12Complex.Chordal.stereographic x - D12Complex.Chordal.stereographic y‖ := by
  have h := (sphericalChordalBounds x y).2.1
  rw [chordal_half_chord, dist_eq_norm] at h
  have hk : 1 / 2 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_lt_four]
  nlinarith [mul_le_mul_of_nonneg_right hk (d_nonneg x y)]

private theorem tanh_derivative (t : ℝ) :
    HasDerivAt Real.tanh (1 - Real.tanh t ^ 2) t := by
  have he : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (Real.exp (2 * t) * 2) t := by
    simpa only [mul_one, Function.comp_def] using
      (Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)
  have hne : Real.exp (2 * t) + 1 ≠ 0 := by positivity
  have hh := (he.sub_const 1).div (he.add_const 1) hne
  have hform (u : ℝ) : Real.tanh u = (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1) := by
    rw [Real.tanh_eq, Real.exp_neg, two_mul, Real.exp_add]
    field_simp [Real.exp_ne_zero]
  rw [show Real.tanh = _ from funext hform]
  exact (show HasDerivAt (fun u : ℝ => (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1))
        (1 - ((Real.exp (2 * t) - 1) / (Real.exp (2 * t) + 1)) ^ 2) t by
      change HasDerivAt (fun u : ℝ => (Real.exp (2 * u) - 1) / (Real.exp (2 * u) + 1)) _ t at hh
      convert hh using 1
      field_simp
      ring)

/-- Along a lifted radial disk geodesic the stereographic speed is bounded by
a constant times the boundary distance. Integrating the resulting differential
inequality gives exponential displacement control. -/
private theorem sphere_distance_control {U : Set S} {l : ℝ} (hl : 0 < l)
    (hcmp : ∀ x ∈ U, l * R U x ≤ δ U x) {x : S} {p : ℂ → S}
    (hp : PointedDiskCover (M := .sphere) U x p) {b : ℂ} (hb : b ∈ 𝔻) :
    d (p b) x ≤ δ U x * (Real.exp (SchwarzSpec.diskDistance 0 b / l) - 1) := by
  let e : ℂ := if b = 0 then 1 else b / (‖b‖ : ℂ)
  have he : ‖e‖ = 1 := by
    by_cases h : b = 0
    · simp [e, h]
    · simp [e, h, Complex.norm_real, norm_ne_zero_iff.mpr h]
  have heb : ‖b‖ • e = b := by
    by_cases h : b = 0
    · simp [h]
    · simp only [e, ite_eq_right h, Complex.real_smul]
      field_simp [show (‖b‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr h]
  let w : ℝ → ℂ := fun t => Real.tanh t • e
  have hw (t : ℝ) : w t ∈ 𝔻 := by
    change dist (w t) 0 < 1
    simpa only [w, dist_zero_right, norm_smul, he, mul_one, Real.norm_eq_abs] using Real.abs_tanh_lt_one t
  have hw0 : w 0 = 0 := by simp [w]
  have hb' : ‖b‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hb
  let T := Real.artanh ‖b‖
  have hT : 0 ≤ T := Real.artanh_nonneg (norm_nonneg _)
  have hwT : w T = b := by
    change Real.tanh (Real.artanh ‖b‖) • e = b
    rw [Real.tanh_artanh ⟨by linarith [norm_nonneg b], hb'⟩, heb]
  let F : ℝ → Euclidean3 := fun t => D12Complex.Chordal.stereographic (p (w t)) - D12Complex.Chordal.stereographic x
  let v : ℝ → Euclidean3 := fun t =>
    fderiv ℝ (D12Complex.Chordal.stereographic ∘ p) (w t) ((1 - Real.tanh t ^ 2) • e)
  have hd (t : ℝ) : HasDerivAt F (v t) t := by
    have h := D12Complex.Marty.stereographic_differential p (w t) (hp.2.1.1.2 _ (hw t))
    exact (h.1.hasFDerivAt.comp_hasDerivAt t ((tanh_derivative t).smul_const e)).sub_const _
  let K := 2 / l
  have hK : 0 < K := div_pos (by norm_num) hl
  have hbound (t : ℝ) : ‖v t‖ ≤ K * ‖F t‖ + K * δ U x := by
    have hz := hw t
    have h := D12Complex.Marty.stereographic_differential p (w t) (hp.2.1.1.2 _ hz)
    have ht := sub_pos.mpr (Real.tanh_sq_lt_one t)
    have hnorm : ‖w t‖ ^ 2 = Real.tanh t ^ 2 := by simp only [w, norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs]
    have hR := coveringRadius_liftedDensity hp (w t) hz
    change (2 / R U (p (w t))) * D12Complex.SphericalDerivative.sphericalDeriv p (w t) =
      2 / (1 - ‖w t‖ ^ 2) at hR
    have hmem := connectedComponentIn_subset U x (cover_mapsTo hp.2.1 hz)
    have hpos : 0 < R U (p (w t)) := by
      have hne : R U (p (w t)) ≠ 0 := by
        intro hh
        rw [hh, div_zero, zero_mul, hnorm] at hR
        exact (div_pos (by norm_num) ht).ne' hR.symm
      have hnon : 0 ≤ R U (p (w t)) := by
        unfold CoverdefsSpec.coveringRadius
        split
        · exact D12Complex.SphericalDerivative.sphericalDeriv_nonneg _ _
        · exact le_rfl
      exact lt_of_le_of_ne hnon (Ne.symm hne)
    rw [hnorm] at hR
    have hcalc : D12Complex.SphericalDerivative.sphericalDeriv p (w t) *
        (1 - Real.tanh t ^ 2) = R U (p (w t)) := by
      field_simp [hpos.ne', ht.ne'] at hR
      linarith
    have hv : ‖v t‖ = 2 * R U (p (w t)) := by
      change ‖(fderiv ℝ (D12Complex.Chordal.stereographic ∘ p) (w t))
        ((1 - Real.tanh t ^ 2) • e)‖ = _
      rw [h.2, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_pos ht, mul_assoc, hcalc]
    have hdist := (boundary_lip U x (p (w t))).trans
      (add_le_add_right (d_le_stereographic (p (w t)) x) _)
    have hcmp' := (hcmp _ hmem).trans hdist
    rw [hv]
    dsimp [K]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hl]
    nlinarith
  have hzero : F 0 = 0 := by simp [F, hw0, hp.2.2]
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := 0) (b := T) («δ» := 0) (K := K) (ε := K * δ U x)
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) (by simp [hzero])
    (fun t _ => hbound t) T ⟨hT, le_rfl⟩
  simp only [gronwallBound_of_K_ne_0 hK.ne', sub_zero, zero_mul, zero_add] at hg
  have hcancel : K * δ U x / K = δ U x := by field_simp [hK.ne']
  rw [hcancel] at hg
  have heq : K * T = SchwarzSpec.diskDistance 0 b / l := by
    rw [diskDistance_zero]
    dsimp [K, T]
    ring
  rw [heq] at hg
  exact (d_le_stereographic (p b) x).trans (by simpa only [F, hwT] using hg)

private theorem distance_symm {U : Set S} (hU : CoverdefsSpec.IsHyperbolic U)
    {x y : S} (hx : x ∈ U) (hy : y ∈ connectedComponentIn U x) : D U y x = D U x y := by
  obtain ⟨m, hm, _⟩ := distance_complete (M := .sphere) hU x hx
  let a : connectedComponentIn U x := ⟨x, mem_connectedComponentIn hx⟩
  let b : connectedComponentIn U x := ⟨y, hy⟩
  change domainDistance (M := .sphere) U b.val a.val = domainDistance (M := .sphere) U a.val b.val
  rw [← hm b a, ← hm a b]
  exact congrArg ENNReal.ofReal (@dist_comm _ m.toPseudoMetricSpace b a)

private theorem distance_bound_from_center {U : Set S} {l : ℝ} (hl : 0 < l)
    (hU : CoverdefsSpec.IsHyperbolic U) (hc : Uᶜ.Nonempty)
    (hcmp : ∀ x ∈ U, l * R U x ≤ δ U x)
    {x y : S} (hx : x ∈ U) (hy : y ∈ connectedComponentIn U x) :
    ENNReal.ofReal (l * Real.log (1 + d x y / δ U x)) ≤ D U x y := by
  obtain ⟨p, hp⟩ := hU.2 x hx
  have h0 : (0 : ℂ) ∈ 𝔻 := Metric.mem_ball_self one_pos
  obtain ⟨b, hb, hd⟩ := (lift_distance_witness distance_lift
    (M := .sphere) hp ⟨0, h0⟩ hy).1
  change D U (p 0) y = _ at hd
  rw [hp.2.2] at hd
  have hh := sphere_distance_control hl hcmp (p := p) hp b.property
  rw [hb, d_comm y x] at hh
  have hδ := boundary_pos hU.1 hc hx
  have hlog : Real.log (1 + d x y / δ U x) ≤ SchwarzSpec.diskDistance 0 b / l := by
    rw [← Real.log_exp (SchwarzSpec.diskDistance 0 b / l)]
    apply Real.log_le_log
    · have : 0 ≤ d x y := d_nonneg x y
      positivity
    · have h : d x y / δ U x ≤ Real.exp (SchwarzSpec.diskDistance 0 b / l) - 1 :=
        (div_le_iff₀ hδ).mpr (by rwa [mul_comm])
      linarith
  rw [hd]
  exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hl).mp hlog |>.trans_eq' (mul_comm _ _))

private theorem logDistance : thick_logDistance_type := by
  intro 𝒰 ht
  obtain ⟨l, hl, hdata⟩ := thicknessData ht
  refine ⟨l, hl, fun U hU x hx y hy => ?_⟩
  obtain ⟨hu, hc, hm⟩ := hdata U hU
  rw [min_def]
  split
  · exact distance_bound_from_center hl hu hc hm hx hy
  · have hyU := connectedComponentIn_subset U x hy
    have hxy : x ∈ connectedComponentIn U y :=
      (connectedComponentIn_eq hy).symm ▸ mem_connectedComponentIn hx
    rw [← distance_symm hu hx hy, d_comm x y]
    exact distance_bound_from_center hl hu hc hm hyU hxy

private theorem radiusComparable : thick_radiusComparable_type := by
  intro 𝒰 ht L hL
  obtain ⟨c, hc, hlog⟩ := logDistance ht
  obtain ⟨hTData, l, b, hl, hb, hcmp⟩ := ht
  refine ⟨b / l * Real.exp (L / c), by positivity, fun U hU x hx y hy hD => ?_⟩
  have hxy : y ∈ connectedComponentIn U x := by
    by_contra hn
    have hh : D U x y = ⊤ := by simp [CoverdefsSpec.hyperbolicDistance,
      CoverdefsSpec.chartLengthDistance, hn]
    rw [hh] at hD
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hD)
  have hbound := (hlog U hU x hx y hxy).trans hD
  have hbound' := (ENNReal.ofReal_le_ofReal_iff hL).mp hbound
  have hd : 0 ≤ d x y := d_nonneg x y
  have hmul (z : S) (hz : z = x ∨ z = y) :
      d x y ≤ (Real.exp (L / c) - 1) * δ U z := by
    have hδm : 0 < min (δ U x) (δ U y) := by
      obtain ⟨s, hs, hT⟩ := hTData
      obtain ⟨a, ha, _⟩ := hT U hU
      exact lt_min (boundary_pos (hcmp U hU).1 ⟨a, ha⟩ hx)
        (boundary_pos (hcmp U hU).1 ⟨a, ha⟩ hy)
    have hlog' := Real.exp_le_exp.mpr ((le_div_iff₀ hc).mpr
      (by simpa only [mul_comm] using hbound'))
    rw [Real.exp_log (by positivity)] at hlog'
    have hq : d x y / min (δ U x) (δ U y) ≤ Real.exp (L / c) - 1 := by linarith
    have hq' := (div_le_iff₀ hδm).mp hq
    have he : 0 ≤ Real.exp (L / c) - 1 := by
      linarith [Real.one_le_exp (div_nonneg hL hc.le)]
    rcases hz with rfl | rfl
    · exact hq'.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) he)
    · exact hq'.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) he)
  have hcomp (a b' : S) (ha : a ∈ U) (hb' : b' ∈ U)
      (hab : d a b' = d x y) (hB : b' = x ∨ b' = y) :
      R U a ≤ b / l * Real.exp (L / c) * R U b' := by
    have h₁ := ((hcmp U hU).2 a ha).1
    have h₂ := ((hcmp U hU).2 b' hb').2
    have h₃ : δ U a ≤ Real.exp (L / c) * δ U b' := by
      have hh := boundary_lip U b' a
      rw [hab] at hh
      linarith [hmul b' hB]
    have h₄ := h₁.trans (h₃.trans (mul_le_mul_of_nonneg_left h₂ (Real.exp_nonneg _)))
    have h₅ : R U a ≤ Real.exp (L / c) * (b * R U b') / l :=
      (le_div_iff₀ hl).mpr (by rwa [mul_comm])
    convert h₅ using 1
    ring
  exact ⟨hcomp x y hx hy rfl (Or.inr rfl),
    hcomp y x hy hx (d_comm _ _) (Or.inl rfl)⟩

private theorem sphereBall_eq (x : S) (r : ℝ) : B x r = Metric.ball x r := by
  ext y
  change d x y < r ↔ dist y x < r
  rw [dist_comm, dist_sphere]

private theorem dist_bound (U : Set S) (hc : Uᶜ.Nonempty) (x : S) :
    δ U x ≤ Real.pi / 2 := by
  obtain ⟨z, hz⟩ := hc
  exact (boundary_le_dist hz).trans (sphericalDist_le_half_pi x z)

private theorem tan_le_twice {t : ℝ} (ht : 0 ≤ t) (hπ : t ≤ Real.pi / 3) :
    Real.tan t ≤ 2 * t := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi ht
    (by linarith [Real.pi_pos]) hπ
  rw [Real.cos_pi_div_three] at hcos
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ (by linarith : 0 < Real.cos t)]
  nlinarith [Real.sin_le ht, mul_nonneg ht (sub_nonneg.mpr hcos)]

private theorem diskDistance_zero_upper {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    SchwarzSpec.diskDistance 0 z ≤ 4 * ‖z‖ := by
  have hn := norm_nonneg z
  have hpos : 0 < (1 + ‖z‖) / (1 - ‖z‖) := div_pos (by positivity) (by linarith)
  rw [diskDistance_zero, Real.artanh_eq_half_log ⟨by linarith, by linarith⟩]
  have hlog := Real.log_le_sub_one_of_pos hpos
  have hh : (1 + ‖z‖) / (1 - ‖z‖) - 1 ≤ 4 * ‖z‖ := by
    rw [sub_le_iff_le_add, div_le_iff₀ (by linarith : 0 < 1 - ‖z‖)]
    nlinarith [mul_nonneg hn (show 0 ≤ 1 / 2 - ‖z‖ by linarith)]
  linarith

/-- Lift the physical chart of the inscribed disk through the normalized cover.
Schwarz–Pick bounds the distance between the lifts of any two points in the small ball. -/
private theorem smallBall : thick_smallBall_type := by
  intro 𝒰 ht
  obtain ⟨l, hl, hdata⟩ := thicknessData ht
  refine ⟨l / 4, 16 / l, by positivity, by positivity, ?_⟩
  intro U hU x hx κ hκ hκ₀
  obtain ⟨hu, hc, hcmp⟩ := hdata U hU
  let δx := δ U x
  let t := κ * R U x
  have hδ : 0 < δx := boundary_pos hu.1 hc hx
  obtain ⟨p, hp⟩ := hu.2 x hx
  have hR : 0 < R U x := (pointedDiskCover_radius (M := .sphere) hp).2
  have ht₀ : 0 < t := mul_pos hκ hR
  have htl : t ≤ δx / 4 := by
    dsimp [t, δx]
    nlinarith [mul_le_mul_of_nonneg_right hκ₀ hR.le, hcmp x hx]
  have hδπ := dist_bound U hc x
  have htπ : t < Real.pi / 2 := by linarith [Real.pi_pos]
  have htπ' : t ≤ Real.pi / 3 := by linarith [Real.pi_pos]
  obtain ⟨c, u, hcx, _⟩ := exists_rotation_center x
  let f := DiskSpec.A c u x δx
  have hf := physical_holomorphic c u x δx hδ 𝔻 Metric.isOpen_ball
  have hf0 : f 0 = x := physical_center c u x hcx δx
  have hm : MapsTo f 𝔻 U := by
    intro w hw
    have hw' : ‖w‖ < 1 := by simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hw
    have hdist : d x (f w) < δx := by
      rw [physicalChart_dist c u x hcx δx hδ w]
      exact (Real.arctan_le_self (by positivity)).trans_lt
        (by simpa using mul_lt_mul_of_pos_left hw' hδ)
    by_contra hh
    exact (not_le_of_gt hdist) (boundary_le_dist hh)
  have hmC : MapsTo f 𝔻 (connectedComponentIn U x) := by
    have hh : MapsTo f 𝔻 (connectedComponentIn U (f 0)) := disk_mapsTo_component hf hm
    rwa [hf0] at hh
  have h0 : (0 : ℂ) ∈ 𝔻 := Metric.mem_ball_self one_pos
  obtain ⟨g, hg, hgD, hg0, hpg, _⟩ := Lift.pointed_holomorphic_lift
    (A := .plane) (E := .plane) («B» := .sphere) Lift.unitDisk_simplyConnected hp.2.1
    hf hmC h0 h0 (hp.2.2.trans hf0.symm)
  have hgSP := (diskSchwarzPick g hg hgD 0 h0).1
  have hchart : f '' DiskSpec.disk 0 (Real.tan t / δx) = B x t :=
    physicalChart_disk c u x hcx δx hδ t ht₀.le htπ
  have htan := tan_le_twice ht₀.le htπ'
  have hratio : Real.tan t / δx ≤ 2 * κ / l := by
    apply (div_le_iff₀ hδ).mpr
    refine htan.trans ?_
    have hm' := mul_le_mul_of_nonneg_left (hcmp x hx) (show 0 ≤ 2 * κ / l by positivity)
    convert hm' using 1
    dsimp [t]
    field_simp
  have hhalf : 2 * κ / l ≤ 1 / 2 := (div_le_iff₀ hl).mpr (by linarith)
  have hpre {y : S} (hy : y ∈ B x t) :
      ∃ w ∈ 𝔻, f w = y ∧ SchwarzSpec.diskDistance 0 (g w) ≤ 8 * κ / l := by
    rw [← hchart] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have hwn : ‖w‖ < Real.tan t / δx := by simpa [DiskSpec.disk, Metric.mem_ball] using hw
    have hwD : w ∈ 𝔻 := by
      simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using
        hwn.trans_le (hratio.trans (hhalf.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)))
    refine ⟨w, hwD, rfl, ?_⟩
    have hg' := hgSP w hwD
    rw [hg0] at hg'
    have hh := (diskDistance_zero_upper (hwn.le.trans (hratio.trans hhalf))).trans
      (mul_le_mul_of_nonneg_left (hwn.le.trans hratio) (by norm_num : (0 : ℝ) ≤ 4))
    exact hg'.trans (hh.trans_eq (by ring))
  change B x t ⊆ connectedComponentIn U x ∧ _
  refine ⟨fun y hy => ?_, fun y hy z hz => ?_⟩
  · obtain ⟨w, hw, rfl, _⟩ := hpre hy
    exact hmC hw
  · obtain ⟨v, hv, rfl, hgv⟩ := hpre hy
    obtain ⟨w, hw, rfl, hgw⟩ := hpre hz
    have h := (lift_distance_witness distance_lift (M := .sphere) hp ⟨g v, hgD hv⟩ (hmC hw)).2
      ⟨g w, hgD hw⟩ (show p (g w) = f w from hpg hw)
    change D U (p (g v)) (f w) ≤ ENNReal.ofReal (SchwarzSpec.diskDistance (g v) (g w)) at h
    rw [show p (g v) = f v from hpg hv] at h
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have htriangle := diskDistance_triangle (hgD hv) h0 (hgD hw)
    rw [diskDistance_comm (g v) 0] at htriangle
    calc
      _ ≤ _ := htriangle
      _ ≤ 8 * κ / l + 8 * κ / l := add_le_add hgv hgw
      _ = _ := by ring

private theorem coverUnivalent : thick_coverUnivalent_type := by
  intro 𝒰 ht
  obtain ⟨l, hl, hdata⟩ := thicknessData ht
  let r := min (1 / 2) (l * Real.log (3 / 2) / 8)
  have hr : 0 < r := lt_min (by norm_num) (by
    exact div_pos (mul_pos hl (Real.log_pos (by norm_num))) (by norm_num))
  have hr₁ : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  refine ⟨r, hr, hr₁, fun U hU x p hp => ?_⟩
  obtain ⟨hu, hc, hm⟩ := hdata U hU
  have hδ := boundary_pos hu.1 hc hp.1
  let V := B x (δ U x / 2)
  have hVopen : IsOpen V := by
    change IsOpen (B x _)
    rw [sphereBall_eq]
    exact Metric.isOpen_ball
  have hxV : x ∈ V := by
    change x ∈ B x _
    rw [sphereBall_eq]
    exact Metric.mem_ball_self (by positivity)
  have hVs : V ⊆ U := by
    intro y hy
    by_contra hyU
    have hh := boundary_le_dist (x := x) hyU
    change d x y < δ U x / 2 at hy
    linarith
  have hVsc : IsSimplyConnected V := by
    obtain ⟨c, u, hcx, _⟩ := exists_rotation_center x
    have ht : 0 < δ U x / 2 := half_pos hδ
    have htπ : δ U x / 2 < Real.pi / 2 := by linarith [dist_bound U hc x, Real.pi_pos]
    let P := DiskSpec.A c u x 1
    have his : Isometry (DiskSpec.rotationAt c u x) := Isometry.of_dist_eq (fun y z => by
      simp only [dist_sphere]
      exact (rotationAt_isometry c u x).2 y z)
    have hemb : Topology.IsEmbedding P := by
      change Topology.IsEmbedding (fun w : ℂ =>
        DiskSpec.rotationAt c u x (DiskSpec.sphereFinite (((1 : ℝ) : ℂ) * w)))
      rw [show (fun w : ℂ =>
          DiskSpec.rotationAt c u x (DiskSpec.sphereFinite (((1 : ℝ) : ℂ) * w))) =
          DiskSpec.rotationAt c u x ∘ (OnePoint.some : ℂ → S) by
            funext w
            simp only [Complex.ofReal_one, one_mul, Function.comp_apply]
            rfl]
      have hrEmb : @Topology.IsEmbedding S S inferInstance inferInstance
          (DiskSpec.rotationAt c u x) := his.isEmbedding
      exact hrEmb.comp (OnePoint.isOpenEmbedding_coe (X := ℂ)).isEmbedding
    rw [show V = P '' DiskSpec.disk 0 (Real.tan (δ U x / 2) / 1) from
      (physicalChart_disk c u x hcx 1 one_pos _ ht.le htπ).symm,
      hemb.isSimplyConnected_image]
    let t := Real.tan (δ U x / 2) / 1
    have ht' : 0 < t := by
      simpa [t] using Real.tan_pos_of_pos_of_lt_pi_div_two ht htπ
    change SimplyConnectedSpace (Metric.ball (0 : ℂ) t)
    let : ContractibleSpace (Metric.ball (0 : ℂ) t) :=
      (convex_ball 0 t).contractibleSpace ⟨0, Metric.mem_ball_self ht'⟩
    infer_instance
  have hVC := hVsc.isPathConnected.isConnected.isPreconnected.subset_connectedComponentIn hxV hVs
  have h0 : (0 : ℂ) ∈ 𝔻 := Metric.mem_ball_self one_pos
  obtain ⟨W, g, hW, hWD, hg0, hg, hgW, hpV, hleft, hright⟩ :=
    Lift.holomorphic_sheet (E := .plane) («B» := .sphere) hp.2.1 hVopen hVsc hVC hxV h0 hp.2.2
  let E := DiskSpec.disk (0 : ℂ) r
  have hED : E ⊆ 𝔻 := Metric.ball_subset_ball hr₁.le
  have hpE : MapsTo p E V := by
    intro z hz
    have hzn : ‖z‖ < r := by simpa [E, DiskSpec.disk, Metric.mem_ball] using hz
    have hdist := sphere_distance_control hl hm hp (hED hz)
    have hdisk := diskDistance_zero_upper (hzn.le.trans (min_le_left _ _))
    have hle : SchwarzSpec.diskDistance 0 z / l < Real.log (3 / 2) := by
      apply (div_lt_iff₀ hl).mpr
      have := hzn.trans_le (min_le_right (1 / 2) (l * Real.log (3 / 2) / 8))
      nlinarith [Real.log_pos (show (1 : ℝ) < 3 / 2 by norm_num)]
    have hex := Real.exp_lt_exp.mpr hle
    rw [Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hex
    change d x (p z) < δ U x / 2
    rw [d_comm x (p z)]
    exact hdist.trans_lt (by nlinarith)
  -- The identity and the continuation of the sheet through zero are lifts
  -- of the same map on the connected small disk.
  have heq : EqOn (g ∘ p) id E := by
    obtain ⟨hpC, _, hpCover⟩ := hp.2.1.2.2.1
    let q : 𝔻 → connectedComponentIn U x := fun a => ⟨p a, hpC a.property⟩
    let a : E → 𝔻 := fun w => ⟨w, hED w.property⟩
    let b : E → 𝔻 := fun w => ⟨g (p w), hWD (hgW (hpE w.property))⟩
    have ha : Continuous a := continuous_subtype_val.subtype_mk _
    have hb : Continuous b :=
      ((holContinuous hg).comp ((holContinuous (M := .plane) (N := .sphere) hp.2.1.1).mono hED) hpE
        |>.domRestrict).subtype_mk _
    let z : E := ⟨0, Metric.mem_ball_self hr⟩
    have hab : q ∘ b = q ∘ a := funext fun w => Subtype.ext (hright (hpE w.property))
    let : PreconnectedSpace E := isPreconnected_iff_preconnectedSpace.mp
      (convex_ball 0 r).isPreconnected
    have hzEq : b z = a z := by
      apply Subtype.ext
      change g (p 0) = 0
      rw [hp.2.2, hg0]
    have he := hpCover.eq_of_comp_eq hb ha hab z hzEq
    exact fun w hw => congrArg Subtype.val (congrFun he ⟨w, hw⟩)
  refine ⟨holomorphic_restrict (M := .plane) (N := .sphere) hp.2.1.1 Metric.isOpen_ball hED, ?_⟩
  intro v hv w hw he
  exact (heq hv).symm.trans ((congrArg g he).trans (heq hw))

private theorem hyperbolicBallArea : thick_hyperbolicBallArea_type := by
  intro 𝒰 ht
  obtain ⟨l, hl, hdata⟩ := thicknessData ht
  obtain ⟨k, C, hk, hC, hsmall⟩ := smallBall ht
  refine ⟨2 * C * k, by positivity, ?_⟩
  intro r hr
  let κ := r / (2 * C)
  have hκ : 0 < κ := div_pos hr.1 (by positivity)
  have hκk : κ ≤ k := (div_le_iff₀ (by positivity)).mpr (by linarith [hr.2])
  refine ⟨(4 / Real.pi) * κ ^ 2 * (2 * l / (1 + κ)) ^ 2, by positivity, ?_⟩
  intro U hU x hx
  obtain ⟨hu, hc, hcmp⟩ := hdata U hU
  obtain ⟨p, hp⟩ := hu.2 x hx
  have hR := (pointedDiskCover_radius (M := .sphere) hp).2
  let t := κ * R U x
  let V := B x t
  have ht : 0 < t := mul_pos hκ hR
  have hxV : x ∈ V := by
    change x ∈ B x t
    rw [sphereBall_eq]
    exact Metric.mem_ball_self ht
  obtain ⟨hsub, hd⟩ := hsmall U hU x hx κ hκ hκk
  have hball : V ⊆ hyperbolicBall U x r := by
    intro y hy
    refine ⟨hsub hy, (hd x hxV y hy).trans_lt ?_⟩
    apply (ENNReal.ofReal_lt_ofReal_iff hr.1).2
    dsimp [κ]
    rw [show C * (r / (2 * C)) = r / 2 by field_simp]
    linarith [hr.1]
  have hVmeas : MeasurableSet V := by
    change MeasurableSet (B x t)
    rw [sphereBall_eq]
    exact Metric.isOpen_ball.measurableSet
  have hconst : ∀ y ∈ V, ENNReal.ofReal ((2 * l / ((1 + κ) * R U x)) ^ 2) ≤
      ENNReal.ofReal ((ρ U y) ^ 2) := by
    intro y hy
    have hyU := connectedComponentIn_subset U x (hsub hy)
    have hyR : 0 < R U y := by
      obtain ⟨q, hq⟩ := hu.2 y hyU
      exact (pointedDiskCover_radius (M := .sphere) hq).2
    have hyDist : d y x < t := by
      change y ∈ B x t at hy
      rw [sphereBall_eq] at hy
      simpa [Metric.mem_ball, dist_sphere] using hy
    have hδx := boundaryDistance_le_coveringRadius hu hc x hx
    have hh := (hcmp y hyU).trans (boundary_lip U x y)
    have hRy : l * R U y ≤ (1 + κ) * R U x := by
      dsimp [t] at hyDist
      linarith
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (by positivity)
    change 2 * l / ((1 + κ) * R U x) ≤ 2 / R U y
    rw [div_le_div_iff₀ (by positivity) hyR]
    linarith
  have hπ : t ≤ Real.pi / 2 := by
    obtain ⟨a, ha⟩ := hc
    by_contra! hn
    have haV : a ∈ V := (sphericalDist_le_half_pi x a).trans_lt hn
    exact ha (connectedComponentIn_subset U x (hsub haV))
  have harea := (sphericalArea_disk_bounds x t ht.le hπ).1
  refine le_trans ?_ (measure_mono hball)
  change _ ≤ (DiskSpec.sphericalArea.withDensity _) V
  rw [withDensity_apply _ hVmeas]
  have hmass :
      ENNReal.ofReal ((2 * l / ((1 + κ) * R U x)) ^ 2) * DiskSpec.sphericalArea V ≤
        ∫⁻ y in V, ENNReal.ofReal ((ρ U y) ^ 2) ∂DiskSpec.sphericalArea := by
    rw [← Measure.restrict_apply_univ, ← lintegral_const]
    exact setLIntegral_mono' hVmeas hconst
  refine le_trans ?_ hmass
  refine le_trans ?_ (mul_le_mul_of_nonneg_left harea (by positivity))
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [t]
  have hκ' : 0 < 1 + κ := by positivity
  field_simp [hκ'.ne', hR.ne', Real.pi_ne_zero]
  ring_nf
  exact le_rfl

end EnThick

theorem thick_logDistance : EnThickSpec.thick_logDistance_type := EnThick.logDistance

theorem thick_radiusComparable : EnThickSpec.thick_radiusComparable_type := EnThick.radiusComparable

theorem thick_smallBall : EnThickSpec.thick_smallBall_type := EnThick.smallBall

theorem thick_coverUnivalent : EnThickSpec.thick_coverUnivalent_type := EnThick.coverUnivalent

theorem thick_hyperbolicBallArea : EnThickSpec.thick_hyperbolicBallArea_type :=
  EnThick.hyperbolicBallArea

end YeChenII
