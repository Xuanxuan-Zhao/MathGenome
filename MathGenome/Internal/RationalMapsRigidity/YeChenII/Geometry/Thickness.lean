import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Thickness
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Moving
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Uniform
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.RingMetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Normed.Module.Connected
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII

open Set Function
open DiskSpec (S UnitPhase)
open GermSpec RadiusSpec ThicknessSpec
open D12Complex (SphereCoordinate sphereCoordinate)
open D12Complex.Chordal (chordal chordal_finite stereographic)
open D12Complex.Mobius

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private exists_rotation_center physicalChart_holomorphic sphericalDist_le_half_pi
  dist_zero_finite from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private cover_mapsTo from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius

local notation "A" => DiskSpec.A
local notation "sphereFinite" => DiskSpec.sphereFinite
local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "unitDisk" => DiskSpec.unitDisk
local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
local notation "planeCoveringRadius" => CoverdefsSpec.planeCoveringRadius
local notation "planeHyperbolicDensity" => CoverdefsSpec.planeHyperbolicDensity
local notation "IsUniformlyThick" => CoverdefsSpec.IsUniformlyThick
local notation "IsUniformlyPerfect" => CoverdefsSpec.IsUniformlyPerfect
local notation "HasSeparatedComplementTriples" => CoverdefsSpec.HasSeparatedComplementTriples
local notation "IsHyperbolic" => CoverdefsSpec.IsHyperbolic

private abbrev thicknessSphericalMetric : MetricSpace S := sphericalSpace

attribute [local instance] thicknessSphericalMetric

private theorem dist_eq_spherical (x y : S) : dist x y = sphericalDist x y :=
  sphericalSpace_dist x y

private theorem boundary_eq_infDist (U : Set S) (x : S) :
    boundaryDistance U x = Metric.infDist x Uᶜ := by
  unfold CoverdefsSpec.boundaryDistance DiskSpec.sphericalDistToSet
  rw [Metric.infDist_eq_iInf, sInf_image']
  congr 1
  funext y
  exact (dist_eq_spherical x y).symm

private theorem boundary_le_dist {U : Set S} {x a : S} (ha : a ∈ Uᶜ) :
    boundaryDistance U x ≤ sphericalDist x a := by
  rw [boundary_eq_infDist]
  exact (Metric.infDist_le_dist_of_mem ha).trans_eq (sphericalSpace_dist x a)

private theorem le_boundary {U : Set S} {x : S} {r : ℝ} (hU : Uᶜ.Nonempty)
    (h : ∀ a ∈ Uᶜ, r ≤ sphericalDist x a) : r ≤ boundaryDistance U x := by
  rw [boundary_eq_infDist, Metric.le_infDist hU]
  simpa only [sphericalSpace_dist] using h

private theorem boundary_pos {U : Set S} (ho : IsOpen U) (hc : Uᶜ.Nonempty) {x : S}
    (hx : x ∈ U) : 0 < boundaryDistance U x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hx
  refine hr.trans_le (le_boundary hc fun a ha => le_of_not_gt fun h => ha (hball ?_))
  rw [Metric.mem_ball, dist_comm, sphericalSpace_dist]
  exact h

private theorem physical_center (c : SphereCoordinate) (u : UnitPhase) (x : S)
    (hx : x ∈ (sphereCoordinate c).source) (r : ℝ) : A c u x r 0 = x := by
  simpa only [DiskSpec.A, mul_zero] using rotationAt_center c u x hx

private theorem physical_holomorphic (c : SphereCoordinate) (u : UnitPhase) (x : S)
    (r : ℝ) (hr : 0 < r) (V : Set ℂ) (hV : IsOpen V) :
    Holomorphic (M := .plane) (N := .sphere) V (A c u x r) :=
  ⟨hV, fun z _ => physicalChart_holomorphic c u x r hr z⟩

private theorem physical_derivative (c : SphereCoordinate) (u : UnitPhase) (x : S)
    (hx : x ∈ (sphereCoordinate c).source) (r : ℝ) (hr : 0 < r) (z : ℂ) :
    derivativeNorm (M := .plane) (N := .sphere) (A c u x r) z =
      r / (1 + r ^ 2 * ‖z‖ ^ 2) := by
  let P := A c u x r
  have hd := D12Complex.Marty.stereographic_differential P z
    (physicalChart_holomorphic c u x r hr z)
  have hpath : HasDerivAt (fun t : ℝ => z + t • (1 : ℂ)) (1 : ℂ) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const (1 : ℂ)).const_add z using 1 <;> simp
  have hd' : HasFDerivAt (stereographic ∘ P) (fderiv ℝ (stereographic ∘ P) z)
      (z + (0 : ℝ) • (1 : ℂ)) := by simpa only [zero_smul, add_zero] using hd.1.hasFDerivAt
  have hcomp := hd'.comp_hasDerivAt 0 hpath
  obtain ⟨W, hW, hnorm⟩ := physicalChart_lineElement c u x hx r hr z 1
  change HasDerivAt (fun t : ℝ => stereographic (P (z + t • (1 : ℂ)))) _ 0 at hcomp
  have hv := hd.2 (1 : ℂ)
  rw [hcomp.unique hW, norm_one, mul_one] at hv
  rw [norm_one, mul_one] at hnorm
  change D12Complex.SphericalDerivative.sphericalDeriv P z = _
  linarith

theorem boundaryDistance_le_coveringRadius : boundaryDistance_le_coveringRadius_type := by
  intro U hU hc x hx
  let r := boundaryDistance U x
  have hr : 0 < r := boundary_pos hU.1 hc hx
  obtain ⟨c, u, hcx, _⟩ := exists_rotation_center x
  have hmap : MapsTo (A c u x r) unitDisk U := by
    intro z hz
    by_contra hn
    have h := boundary_le_dist (x := x) hn
    rw [physicalChart_dist c u x hcx r hr] at h
    have hz' : ‖z‖ < 1 := by
      simpa [DiskSpec.unitDisk, DiskSpec.disk, Metric.mem_ball] using hz
    have hle := Real.arctan_le_self (mul_nonneg hr.le (norm_nonneg z))
    nlinarith
  have hder := physical_derivative c u x hcx r hr 0
  simp at hder
  apply (coveringRadius_isGreatest (M := .sphere) hU hx).2
  exact ⟨A c u x r, physical_holomorphic c u x r hr unitDisk Metric.isOpen_ball,
    hmap, physical_center c u x hcx r, hder.symm⟩

private theorem chordal_le_norm_sub (z w : ℂ) :
    chordal (sphereFinite z) (sphereFinite w) ≤ ‖z - w‖ := by
  rw [chordal_finite, div_le_iff₀ (by positivity)]
  have hz : 1 ≤ Real.sqrt (1 + ‖z‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hw : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hz hw)

private theorem half_le_arctan {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t / 2 ≤ Real.arctan t := by
  let z : ℂ := t
  have hz : ‖z‖ = t := by simp [z, abs_of_nonneg ht]
  have h := (sphericalChordalBounds (sphereFinite 0) (sphereFinite z)).2.2
  rw [dist_zero_finite, chordal_finite, zero_sub, norm_neg, norm_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, Real.sqrt_one, one_mul, hz] at h
  have hs : Real.sqrt (1 + t ^ 2) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · norm_num
    · nlinarith [mul_nonneg ht (sub_nonneg.mpr ht')]
  refine le_trans ?_ h
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [mul_nonneg ht (sub_nonneg.mpr hs)]

private theorem physical_dist_le (c : SphereCoordinate) (u : UnitPhase) (x : S)
    {r : ℝ} (hr : 0 ≤ r) (z w : ℂ) :
    sphericalDist (A c u x r z) (A c u x r w) ≤ (Real.pi / 2) * r * ‖z - w‖ := by
  simp only [DiskSpec.A, (rotationAt_isometry c u x).2]
  have h := (sphericalChordalBounds (sphereFinite ((r : ℂ) * z))
    (sphereFinite ((r : ℂ) * w))).2.1
  have h' := chordal_le_norm_sub ((r : ℂ) * z) ((r : ℂ) * w)
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr] at h'
  calc
    _ ≤ (Real.pi / 2) * (r * ‖z - w‖) := by
      have hh := (h.trans h')
      have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ Real.pi / 2 by positivity)
      have he : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp
      rw [← mul_assoc, he, one_mul] at hm
      exact hm
    _ = _ := by ring

theorem uniformPerfect_scaledComplementTriples : uniformPerfect_scaledComplementTriples_type := by
  intro 𝒰 ho hp
  obtain ⟨θ, r₀, hθ, hr₀, hP⟩ := hp
  let α := min θ 1
  have hα : 0 < α := lt_min hθ one_pos
  have hα₁ : α ≤ 1 := min_le_right _ _
  have hαθ : α ≤ θ := min_le_left _ _
  let ρ := min r₀ (Real.arctan 1 / 2)
  have hρ : 0 < ρ := lt_min hr₀ (half_pos (Real.arctan_pos.mpr one_pos))
  refine ⟨ρ, (α ^ 2 / 16) / (Real.pi / 2), 4, hρ, by positivity, by norm_num, ?_⟩
  intro U hU x hx r hr hrρ c u hcx
  obtain ⟨hcompact, hperfect⟩ := hP Uᶜ ⟨U, hU, rfl⟩
  by_cases hc : Uᶜ.Nonempty
  swap
  · have he := Set.not_nonempty_iff_eq_empty.mp hc
    have hz : r = 0 := by simp [r, boundary_eq_infDist, he]
    linarith
  obtain ⟨a, ha, har⟩ := hcompact.exists_infDist_eq_dist hc x
  rw [← boundary_eq_infDist, sphericalSpace_dist] at har
  obtain ⟨b, hb, hab₁, hab₂⟩ := hperfect a ha (r / 4) (by positivity)
    (by linarith [hrρ.trans_le (min_le_left r₀ (Real.arctan 1 / 2))])
  obtain ⟨d, hd, had₁, had₂⟩ := hperfect a ha (α * r / 16) (by positivity)
    (by nlinarith [hrρ.trans_le (min_le_left r₀ (Real.arctan 1 / 2))])
  have hsmall : 2 * r < Real.arctan 1 := by
    linarith [hrρ.trans_le (min_le_right r₀ (Real.arctan 1 / 2))]
  have htri (p q s : S) : sphericalDist p s ≤ sphericalDist p q + sphericalDist q s := by
    simpa only [sphericalSpace_dist] using dist_triangle p q s
  have hpre (y : S) (hy : sphericalDist x y < 2 * r) :
      ∃ z : ℂ, A c u x r z = y ∧ ‖z‖ ≤ 4 := by
    have hmem : y ∈ sphericalDisk x (2 * r) := hy
    rw [← physicalChart_disk c u x hcx r hr _ (by positivity)
      (hsmall.trans (Real.arctan_lt_pi_div_two _))] at hmem
    obtain ⟨z, _, rfl⟩ := hmem
    rw [physicalChart_dist c u x hcx r hr] at hy
    have hz : r * ‖z‖ < 1 := Real.arctan_strictMono.lt_iff_lt.mp (hy.trans hsmall)
    refine ⟨z, rfl, ?_⟩
    have hh := half_le_arctan (mul_nonneg hr.le (norm_nonneg z)) hz.le
    by_contra! hbad
    nlinarith [mul_pos hr (sub_pos.mpr hbad)]
  change r = sphericalDist x a at har
  have hαrle : α * r ≤ r := by simpa using mul_le_mul_of_nonneg_right hα₁ hr.le
  have hax : sphericalDist x a < 2 * r := by linarith
  have hbx : sphericalDist x b < 2 * r := by linarith [htri x a b]
  have hdx : sphericalDist x d < 2 * r := by linarith [htri x a d]
  obtain ⟨za, hza, hna⟩ := hpre a hax
  obtain ⟨zb, hzb, hnb⟩ := hpre b hbx
  obtain ⟨zd, hzd, hnd⟩ := hpre d hdx
  have hsep (z w : ℂ) (h : (α ^ 2 / 16) * r ≤ sphericalDist (A c u x r z) (A c u x r w)) :
      (α ^ 2 / 16) / (Real.pi / 2) ≤ ‖z - w‖ := by
    apply (div_le_iff₀ (by positivity : 0 < Real.pi / 2)).mpr
    apply le_of_mul_le_mul_right _ hr
    convert h.trans (physical_dist_le c u x hr.le z w) using 1
    ring
  have hαr : 0 ≤ α * r := by positivity
  have hαsq : α ^ 2 * r ≤ α * r := by
    nlinarith [mul_nonneg hαr (sub_nonneg.mpr hα₁)]
  have hθr : α * r ≤ θ * r := mul_le_mul_of_nonneg_right hαθ hr.le
  refine ⟨za, zb, zd, hza.symm ▸ ha, hzb.symm ▸ hb, hzd.symm ▸ hd, hna, hnb, hnd, ?_, ?_, ?_⟩
  · apply hsep
    rw [hza, hzb]
    linarith
  · apply hsep
    rw [hza, hzd]
    have hh := mul_le_mul_of_nonneg_right hαθ (show 0 ≤ α * r / 16 by positivity)
    nlinarith
  · apply hsep
    rw [hzb, hzd]
    linarith [htri a d b, show sphericalDist d b = sphericalDist b d by
      simpa only [sphericalSpace_dist] using dist_comm d b]

private theorem triple_of_separation {ε : ℝ} (hε : 0 < ε) {a b d : S}
    (hab : ε ≤ sphericalDist a b) (had : ε ≤ sphericalDist a d)
    (hbd : ε ≤ sphericalDist b d) :
    ∃ t : MobiusSpec.MobiusTriple, t.val = (a,b,d) ∧ MobiusSpec.tripleSeparation ε t := by
  have hne {p q : S} (h : ε ≤ sphericalDist p q) : p ≠ q := by
    intro he
    subst q
    have hzero := dist_eq_spherical p p
    rw [dist_self] at hzero
    rw [← hzero] at h
    linarith
  exact ⟨⟨(a,b,d), hne hab, hne had, hne hbd⟩, rfl, hab, had, hbd⟩

private theorem hyperbolic_of_triple {U : Set S} (hU : IsOpen U) {σ : ℝ} (hσ : 0 < σ)
    (h : ∃ a ∈ Uᶜ, ∃ b ∈ Uᶜ, ∃ d ∈ Uᶜ,
      σ ≤ sphericalDist a b ∧ σ ≤ sphericalDist a d ∧ σ ≤ sphericalDist b d) :
    IsHyperbolic U := by
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := h
  obtain ⟨⟨_, hne⟩, ht, _⟩ := triple_of_separation hσ hab had hbd
  cases ht
  exact isHyperbolic_of_omitsThree U hU ⟨a, ha, b, hb, d, hd, hne⟩

private theorem disk_derivative_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ {f : ℂ → S}, Holomorphic (M := .plane) (N := .sphere) unitDisk f →
      ∀ {a b d : S}, ε ≤ sphericalDist a b → ε ≤ sphericalDist a d → ε ≤ sphericalDist b d →
      (∀ z ∈ unitDisk, f z ≠ a ∧ f z ≠ b ∧ f z ≠ d) →
      derivativeNorm (M := .plane) (N := .sphere) f 0 ≤ B := by
  have hzero : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self one_pos
  obtain ⟨B, hB⟩ := (separatedOmissions (M := .plane) (U := unitDisk) ε
    Metric.isOpen_ball hε).2 {0} isCompact_singleton (singleton_subset_iff.mpr hzero)
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  intro f hf a b d hab had hbd ho
  obtain ⟨t, ht, htsep⟩ := triple_of_separation hε hab had hbd
  have hm : MovingSpec.OmitsTriple unitDisk f (fun _ => t) := by
    intro z hz
    simpa only [ht] using ho z hz
  exact (hB f ⟨hf, t, htsep, hm⟩ 0 (mem_singleton _)).trans (le_max_left _ _)

private theorem finite_sep_of_norm {ε B : ℝ} (hB : 0 ≤ B) {z w : ℂ}
    (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) (hsep : ε ≤ ‖z - w‖) :
    ε / (1 + B ^ 2) ≤ sphericalDist (sphereFinite z) (sphereFinite w) := by
  have hz' : Real.sqrt (1 + ‖z‖ ^ 2) ≤ Real.sqrt (1 + B ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hz) (add_nonneg hB (norm_nonneg z))])
  have hw' : Real.sqrt (1 + ‖w‖ ^ 2) ≤ Real.sqrt (1 + B ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hw) (add_nonneg hB (norm_nonneg w))])
  have hden := mul_le_mul hz' hw' (by positivity) (by positivity)
  rw [← pow_two, Real.sq_sqrt (by positivity)] at hden
  apply le_trans _ (sphericalChordalBounds (sphereFinite z) (sphereFinite w)).2.2
  rw [chordal_finite]
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden).trans'
    (div_le_div_of_nonneg_right hsep (by positivity))

private theorem physical_normalizer (c : SphereCoordinate) (u : UnitPhase) (x : S)
    (hx : x ∈ (sphereCoordinate c).source) {r : ℝ} (hr : 0 < r) :
    ∃ g : S → S, Holomorphic (M := .sphere) (N := .sphere) univ g ∧ Injective g ∧
      (∀ z, g (A c u x r z) = sphereFinite z) ∧
      derivativeNorm (M := .sphere) (N := .sphere) g x * r = 1 := by
  obtain ⟨M, hM, hrot⟩ := rotationAt_mobius c u x
  let D : Coefficients := !![(r : ℂ)⁻¹, 0; 0, 1]
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hD : Regular D := by simpa [Regular, D, Matrix.det_fin_two] using inv_ne_zero hr'
  let g := mobiusMap (D * inverseCoefficients M)
  have hg := regular_mul D (inverseCoefficients M) hD (regular_inverseCoefficients M hM)
  have hhol : Holomorphic (M := .sphere) (N := .sphere) univ g := mobiusMap_holomorphic _ hg
  have hcomp (z : ℂ) : g (A c u x r z) = sphereFinite z := by
    rw [show g = _ from mobiusMap_mul _ _ hD (regular_inverseCoefficients M hM),
      Function.comp_apply, DiskSpec.A, show DiskSpec.rotationAt c u x = _ from hrot, (mobiusMap_inverse M hM).1, mobiusMap_finite _ _ (by simp [D])]
    simp [D, ← mul_assoc, hr']
  refine ⟨g, hhol, (mobiusMap_bijective _ hg).1, hcomp, ?_⟩
  have hd := Germs.derivative_norm_comp
    (physical_holomorphic c u x r hr univ isOpen_univ) hhol (mapsTo_univ _ _) (mem_univ (0 : ℂ))
  rw [show g ∘ A c u x r = sphereFinite from funext hcomp, physical_center c u x hx,
    physical_derivative c u x hx r hr] at hd
  have hfinite : derivativeNorm (M := .plane) (N := .sphere) sphereFinite 0 = 1 := by
    change D12Complex.SphericalDerivative.sphericalDeriv sphereFinite 0 = 1
    change D12Complex.SphericalDerivative.sphericalDeriv (sphereFinite ∘ id) 0 = 1
    rw [D12Complex.SphericalDerivative.sphericalDeriv_scalar]
    simp [D12Complex.SphericalDerivative.scalarDensity]
  simpa [hfinite] using hd.symm

private theorem thick_of_perfect {𝒰 : Set (Set S)} (ho : ∀ U ∈ 𝒰, IsOpen U)
    (ht : HasSeparatedComplementTriples 𝒰)
    (hp : IsUniformlyPerfect ((fun U : Set S => Uᶜ) '' 𝒰)) : IsUniformlyThick 𝒰 := by
  obtain ⟨σ, hσ, hT⟩ := ht
  obtain ⟨ρ, ε, B, hρ, hε, hB, hlocal⟩ := uniformPerfect_scaledComplementTriples ho hp
  obtain ⟨K, hK, hlarge⟩ := disk_derivative_bound hσ
  obtain ⟨L, hL, hsmall⟩ := disk_derivative_bound (div_pos hε (show 0 < 1 + B ^ 2 by positivity))
  let C := max (K / ρ) L
  have hC : 0 < C := hL.trans_le (le_max_right _ _)
  refine ⟨⟨σ, hσ, hT⟩, C⁻¹, 1, inv_pos.mpr hC, one_pos, fun U hU => ⟨ho U hU, ?_⟩⟩
  intro x hx
  have hHU := hyperbolic_of_triple (ho U hU) hσ (hT U hU)
  obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := hT U hU
  have hc : Uᶜ.Nonempty := ⟨a, ha⟩
  refine ⟨?_, by simpa using boundaryDistance_le_coveringRadius hHU hc x hx⟩
  have hpos := boundary_pos (ho U hU) hc hx
  obtain ⟨p, hp⟩ := hHU.2 x hx
  have hp' : PointedDiskCover (M := .sphere) U x p := hp
  have hder : coveringRadius U x = _ := (pointedDiskCover_radius hp').1
  have hpm : MapsTo p unitDisk U := (cover_mapsTo hp'.2.1).mono_right (connectedComponentIn_subset _ _)
  rw [inv_mul_eq_div, div_le_iff₀ hC, hder, mul_comm (boundaryDistance U x)]
  -- The local triple gives a Montel bound in coordinates scaled by the boundary distance.
  by_cases hr : boundaryDistance U x < ρ
  · obtain ⟨c, u, hcx, _⟩ := exists_rotation_center x
    obtain ⟨za, zb, zd, ha', hb', hd', hna, hnb, hnd, hab', had', hbd'⟩ :=
      hlocal U hU x hx hpos hr c u hcx
    obtain ⟨g, hg, hgi, hgf, hgd⟩ := physical_normalizer c u x hcx hpos
    have hm (z : ℂ) (hz : z ∈ unitDisk) (w : ℂ) (hw : A c u x (boundaryDistance U x) w ∈ Uᶜ) :
        (g ∘ p) z ≠ sphereFinite w := fun he => hw (hgi (he.trans (hgf w).symm) ▸ hpm hz)
    have hgp := Germs.holomorphic_comp hp'.2.1.1 hg (mapsTo_univ _ _)
    have h0 : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self one_pos
    have hchain := Germs.derivative_norm_comp hp'.2.1.1 hg (mapsTo_univ _ _) h0
    rw [hp'.2.2] at hchain
    have hbound := hsmall hgp (finite_sep_of_norm hB.le hna hnb hab')
      (finite_sep_of_norm hB.le hna hnd had') (finite_sep_of_norm hB.le hnb hnd hbd')
      (fun z hz => ⟨hm z hz za ha', hm z hz zb hb', hm z hz zd hd'⟩)
    calc
      _ = derivativeNorm (M := .plane) (N := .sphere) (g ∘ p) 0 * boundaryDistance U x := by
        rw [hchain, mul_right_comm, hgd, one_mul]
      _ ≤ C * boundaryDistance U x :=
        mul_le_mul_of_nonneg_right (hbound.trans (le_max_right _ _)) hpos.le
  · have hbound := hlarge hp'.2.1.1 hab had hbd (fun z hz =>
      ⟨fun h => ha (h ▸ hpm hz), fun h => hb (h ▸ hpm hz), fun h => hd (h ▸ hpm hz)⟩)
    calc
      _ ≤ K := hbound
      _ = (K / ρ) * ρ := (div_mul_cancel₀ K hρ.ne').symm
      _ ≤ C * boundaryDistance U x :=
        mul_le_mul (le_max_left _ _) (le_of_not_gt hr) hρ.le hC.le

private theorem perfect_of_thick {𝒰 : Set (Set S)} (ht : IsUniformlyThick 𝒰) :
    IsUniformlyPerfect ((fun U : Set S => Uᶜ) '' 𝒰) := by
  obtain ⟨⟨σ, hσ, hT⟩, l, h, hl, _, hcomp⟩ := ht
  let L := Real.pi / l + 1
  let q := Real.exp (-L)
  have hL : 0 < L := by dsimp [L]; positivity
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hL)
  refine ⟨q / 2, Real.arctan 1, by positivity, Real.arctan_pos.mpr one_pos, ?_⟩
  rintro E ⟨U, hU, rfl⟩
  have hO := (hcomp U hU).1
  have hHU := hyperbolic_of_triple hO hσ (hT U hU)
  refine ⟨hO.isClosed_compl.isCompact, ?_⟩
  intro a ha r hr hr₁
  by_contra! hgap
  obtain ⟨c, u, hca, _⟩ := exists_rotation_center a
  let b := Real.tan r
  have hrπ : r < Real.pi / 2 := hr₁.trans (Real.arctan_lt_pi_div_two _)
  have hba : Real.arctan b = r := Real.arctan_tan (by linarith [Real.pi_pos]) hrπ
  have hb : 0 < b := hr.trans_le (Real.le_tan hr.le hrπ)
  have hb₁ : b < 1 := Real.arctan_strictMono.lt_iff_lt.mp (hba ▸ hr₁)
  -- An empty spherical shell would contain this round annulus of log-ratio L.
  let a₀ := q * b
  have ha₀ : 0 < a₀ := mul_pos hq hb
  have ha₀b : a₀ < b := by simpa [a₀] using mul_lt_mul_of_pos_right hq₁ hb
  let V : Set ℂ := {w | a₀ < ‖w‖ ∧ ‖w‖ < b}
  let P := A c u a 1
  have hmap : MapsTo P V U := by
    intro w hw
    have hw' : a₀ < ‖w‖ ∧ ‖w‖ < b := hw
    by_contra hn
    have hd : sphericalDist a (P w) = Real.arctan ‖w‖ := by
      simpa [P] using physicalChart_dist c u a hca 1 one_pos w
    have hout : sphericalDist a (P w) ≤ r := hd.trans_le
      ((Real.arctan_strictMono.monotone hw'.2.le).trans_eq hba)
    have hin : q / 2 * r ≤ sphericalDist a (P w) := by
      rw [hd]
      have ht := half_le_arctan (norm_nonneg w) (hw'.2.trans hb₁).le
      have hrt := Real.le_tan hr.le hrπ
      nlinarith [mul_nonneg hq.le (sub_nonneg.mpr hrt)]
    exact (not_lt_of_ge hout) (hgap (P w) hn hin)
  let m := Real.sqrt (a₀ * b)
  let z : ℂ := m
  have hm : 0 < m := Real.sqrt_pos.2 (mul_pos ha₀ hb)
  have hmsq : m ^ 2 = a₀ * b := Real.sq_sqrt (by positivity)
  have hm₁ : a₀ < m := by nlinarith [mul_pos ha₀ (sub_pos.mpr ha₀b)]
  have hm₂ : m < b := by nlinarith [mul_pos hb (sub_pos.mpr ha₀b)]
  have hz : ‖z‖ = m := by simp [z, abs_of_pos hm]
  have hzV : z ∈ V := by change a₀ < ‖z‖ ∧ ‖z‖ < b; rw [hz]; exact ⟨hm₁, hm₂⟩
  have hV : Hyperbolic (M := .plane) V := annulus_isPlaneHyperbolic ha₀
  have hmono := coveringRadius_comp_le (M := .plane) (N := .sphere) hV hHU
    (physical_holomorphic c u a 1 one_pos V hV.1) hmap z hzV
  have hlog : Real.log (b / a₀) = L := by
    have he : b / a₀ = q⁻¹ := by dsimp [a₀]; field_simp
    rw [he, Real.log_inv]
    simp [q]
  have hdensity := annulusMiddleHyperbolicDensity ha₀ ha₀b (show ‖z‖ = Real.sqrt (a₀ * b) from hz)
  change planeHyperbolicDensity V z = _ at hdensity
  rw [CoverdefsSpec.planeHyperbolicDensity, hz, hlog] at hdensity
  have hrad : planeCoveringRadius V z = 2 * m * L / Real.pi := by
    have hR : 0 < planeCoveringRadius V z := by
      obtain ⟨p, hp⟩ := hV.2 z hzV
      exact (pointedDiskCover_radius (M := .plane) hp).2
    field_simp [hR.ne', hm.ne', hL.ne'] at hdensity
    apply (eq_div_iff Real.pi_ne_zero).2
    linarith
  have hder := physical_derivative c u a hca 1 one_pos z
  change derivativeNorm (M := .plane) (N := .sphere) P z * planeCoveringRadius V z ≤
    coveringRadius U (P z) at hmono
  rw [show derivativeNorm (M := .plane) (N := .sphere) P z = 1 / (1 + m ^ 2) by
    simpa [P, hz] using hder, hrad] at hmono
  have hmle : m ≤ 1 := (hm₂.trans hb₁).le
  have hbnd : m * L / Real.pi ≤ coveringRadius U (P z) := by
    refine le_trans ?_ hmono
    rw [one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).2
    have hh : m ^ 2 ≤ 1 := by nlinarith
    calc
      (m * L / Real.pi) * (1 + m ^ 2) ≤ (m * L / Real.pi) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * m * L / Real.pi := by ring
  have hδ := boundary_le_dist (x := P z) ha
  have hsym : sphericalDist (P z) a = sphericalDist a (P z) := by
    simpa only [sphericalSpace_dist] using dist_comm (P z) a
  rw [hsym, show sphericalDist a (P z) = Real.arctan m by
      simpa [P, hz] using physicalChart_dist c u a hca 1 one_pos z] at hδ
  have hcontr := ((hcomp U hU).2 (P z) (hmap hzV)).1
  have hLl : Real.pi < l * L := by
    have hEq : l * L = Real.pi + l := by
      dsimp [L]
      field_simp
    linarith
  have hstr : m < l * (m * L / Real.pi) := calc
    m = (m / Real.pi) * Real.pi := (div_mul_cancel₀ _ Real.pi_ne_zero).symm
    _ < (m / Real.pi) * (l * L) := mul_lt_mul_of_pos_left hLl (by positivity)
    _ = _ := by ring
  have hle := (mul_le_mul_of_nonneg_left hbnd hl.le).trans
    (hcontr.trans (hδ.trans (Real.arctan_le_self hm.le)))
  exact (not_lt_of_ge hle) hstr

theorem uniformlyThick_iff_uniformlyPerfect_complements :
    uniformlyThick_iff_uniformlyPerfect_complements_type := by
  intro 𝒰 ho ht
  exact ⟨perfect_of_thick, thick_of_perfect ho ht⟩

private theorem boundary_component {U : Set S} {x y : S}
    (hy : y ∈ connectedComponentIn U x) (hc : Uᶜ.Nonempty) :
    boundaryDistance (connectedComponentIn U x) y = boundaryDistance U y := by
  have hsub := connectedComponentIn_subset U x
  have hc' : (connectedComponentIn U x)ᶜ.Nonempty := hc.mono (compl_subset_compl.mpr hsub)
  refine le_antisymm (le_boundary hc fun a ha => boundary_le_dist
    (show a ∈ (connectedComponentIn U x)ᶜ from fun hh => ha (hsub hh))) ?_
  refine le_boundary hc' fun a ha => le_of_not_gt fun hd => ha ?_
  let t := (sphericalDist y a + boundaryDistance U y) / 2
  have hda : sphericalDist y a < t := by dsimp [t]; linarith
  have ht : t ≤ boundaryDistance U y := by dsimp [t]; linarith
  have hnonneg : 0 ≤ sphericalDist y a := by rw [← dist_eq_spherical y a]; exact dist_nonneg
  have ht₀ : 0 < t := hnonneg.trans_lt hda
  have htπ : t < Real.pi / 2 := by
    obtain ⟨b, hb⟩ := hc
    have hh := (boundary_le_dist (x := y) hb).trans (sphericalDist_le_half_pi y b)
    dsimp [t]
    linarith
  have hbsub : sphericalDisk y t ⊆ U := by
    intro b hb
    change sphericalDist y b < t at hb
    by_contra hn
    exact (not_lt_of_ge ((boundary_le_dist (x := y) hn).trans' ht)) hb
  have hpre : IsPreconnected (sphericalDisk y t) := by
    obtain ⟨c, u, hcy, _⟩ := exists_rotation_center y
    rw [← physicalChart_disk c u y hcy 1 one_pos t ht₀.le htπ]
    exact (Metric.isPreconnected_ball (x := (0 : ℂ))).image _ (fun z _ =>
      (physicalChart_holomorphic c u y 1 one_pos z).1.continuousWithinAt)
  have hyball : y ∈ sphericalDisk y t := by
    change sphericalDist y y < t
    rw [← dist_eq_spherical y y, dist_self]
    exact ht₀
  exact (connectedComponentIn_eq hy).symm ▸
    hpre.subset_connectedComponentIn hyball hbsub (show a ∈ sphericalDisk y t from hda)

theorem uniformlyThick_components_intersections : uniformlyThick_components_intersections_type := by
  classical
  let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
  intro 𝒰 h𝒰
  obtain ⟨⟨σ, hσ, ht⟩, l, h, hl, _, hcmp⟩ := h𝒰
  let VFamily : Set (Set S) :=
    {V | ∃ U ∈ 𝒰, ∃ x ∈ U, V = connectedComponentIn U x} ∪
      {V | ∃ F : Finset (Set S), F.Nonempty ∧ (↑F : Set (Set S)) ⊆ 𝒰 ∧
        V = ⋂ U ∈ F, U}
  have hsuper {V : Set S} (hV : V ∈ VFamily) : ∃ U ∈ 𝒰, V ⊆ U := by
    rcases hV with ⟨U, hU, x, _, rfl⟩ | ⟨F, ⟨U, hU⟩, hF, rfl⟩
    · exact ⟨U, hU, connectedComponentIn_subset _ _⟩
    · exact ⟨U, hF hU, biInter_subset_of_mem hU⟩
  have htriple {V : Set S} (hV : V ∈ VFamily) :
      ∃ a ∈ Vᶜ, ∃ b ∈ Vᶜ, ∃ d ∈ Vᶜ,
        σ ≤ sphericalDist a b ∧ σ ≤ sphericalDist a d ∧ σ ≤ sphericalDist b d := by
    obtain ⟨U, hU, hVU⟩ := hsuper hV
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := ht U hU
    exact ⟨a, fun hh => ha (hVU hh), b, fun hh => hb (hVU hh), d, fun hh => hd (hVU hh),
      hab, had, hbd⟩
  change IsUniformlyThick VFamily
  refine ⟨⟨σ, hσ, fun V hV => htriple hV⟩, l, 1, hl, one_pos, fun V hV => ?_⟩
  have hvopen : IsOpen V := by
    rcases hV with ⟨U, hU, x, _, rfl⟩ | ⟨F, _, hF, rfl⟩
    · exact (hcmp U hU).1.connectedComponentIn
    · exact isOpen_biInter_finset fun U hU => (hcmp U (hF hU)).1
  have hvhyper := hyperbolic_of_triple hvopen hσ (htriple hV)
  obtain ⟨a, ha, _⟩ := htriple hV
  have hvcompl : Vᶜ.Nonempty := ⟨a, ha⟩
  refine ⟨hvopen, fun y hy => ⟨?_, by simpa using
    boundaryDistance_le_coveringRadius hvhyper hvcompl y hy⟩⟩
  have hlower {U : Set S} (hU : U ∈ 𝒰) (hVU : V ⊆ U) :
      l * coveringRadius V y ≤ boundaryDistance U y := by
    have hu := hyperbolic_of_triple (hcmp U hU).1 hσ (ht U hU)
    exact (mul_le_mul_of_nonneg_left
      (coveringRadius_mono (M := .sphere) hvhyper hu hVU y) hl.le).trans
      ((hcmp U hU).2 y (hVU hy)).1
  rcases hV with ⟨U, hU, x, _, rfl⟩ | ⟨F, _, hF, rfl⟩
  · obtain ⟨b, hb, _⟩ := ht U hU
    rw [boundary_component hy ⟨b, hb⟩]
    exact hlower hU (connectedComponentIn_subset _ _)
  · refine le_boundary hvcompl fun b hb => ?_
    obtain ⟨U, hU, hbu⟩ : ∃ U ∈ F, b ∉ U := by
      simpa only [mem_compl_iff, mem_iInter, not_forall, exists_prop] using hb
    exact (hlower (hF hU) (biInter_subset_of_mem hU)).trans (boundary_le_dist hbu)

end YeChenII
