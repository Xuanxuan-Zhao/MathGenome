import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.LevelGeometry
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Leveldefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnPullthick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Null
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function MeasureTheory
open scoped ENNReal

namespace YeChenII

open LevelGeometrySpec

local notation "boundaryDistance" => CoverdefsSpec.boundaryDistance
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
local notation "sphericalDist" => DiskSpec.sphericalDist
local notation "sphericalDisk" => DiskSpec.sphericalDisk
local notation "sphericalDiam" => DiskSpec.sphericalDiam
local notation "sphericalArea" => DiskSpec.sphericalArea
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private boundary_eq_infDist boundary_le_dist boundary_pos boundary_component
  hyperbolic_of_triple from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private sphericalDist_le_diam from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Fill
open private iterate_continuous iterate_holomorphic iterate_surjective
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private areaNoAtoms from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change

private abbrev levelSphericalMetric : MetricSpace S := sphericalSpace

attribute [local instance] levelSphericalMetric

private theorem level_dist (x y : S) : dist x y = sphericalDist x y :=
  sphericalSpace_dist x y

private theorem levelDomain_zero {d : ℕ} (f : Rat d) (H : Set S) :
    levelDomain f H 0 = Hᶜ := rfl

private theorem levelDomain_open {d : ℕ} {f : Rat d} {H : Set S}
    (hH : IsLevelComplement f H) (n : ℕ) : IsOpen (levelDomain f H n) := by
  obtain ⟨θ, r, hθ, hr, hperfect⟩ := hH.2.2.2.1
  exact ((hperfect H rfl).1.isClosed.preimage (iterate_continuous f n)).isOpen_compl

private theorem levelDomain_antitone {d : ℕ} {f : Rat d} {H : Set S}
    (hH : IsLevelComplement f H) : Antitone (levelDomain f H) := by
  apply antitone_nat_of_succ_le
  intro n x hx hmem
  have hinv : MapsTo f.val H H := fun y hy =>
    hH.2.2.2.2.1 ▸ mem_image_of_mem (ratIterate f 1) hy
  apply hx
  change (f.val^[n + 1]) x ∈ H
  rw [iterate_succ_apply']
  exact hinv hmem

theorem levelDomain_relations : levelDomain_relations_type := by
  intro d f H hH n
  refine ⟨levelDomain_open hH n, ?_, levelDomain_antitone hH (Nat.le_succ n)⟩
  ext x
  change (f.val^[n + 1]) x ∉ H ↔ (f.val^[n]) ((f.val^[1]) x) ∉ H
  rw [iterate_succ_apply, iterate_one]

private theorem level_omitted_triple {d : ℕ} {f : Rat d} {H : Set S}
    (hH : IsLevelComplement f H) :
    ∃ σ : ℝ, 0 < σ ∧ ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H,
      σ ≤ sphericalDist a b ∧ σ ≤ sphericalDist a c ∧ σ ≤ sphericalDist b c := by
  obtain ⟨a, ha⟩ := hH.2.1
  obtain ⟨θ, r, hθ, hr, hperfect⟩ := hH.2.2.2.1
  have hp := (hperfect H rfl).2 a ha
  obtain ⟨b, hb, hab, _⟩ := hp (r / 2) (half_pos hr) (by linarith)
  have hab₀ : 0 < sphericalDist a b := (mul_pos hθ (half_pos hr)).trans_le hab
  let t := min (r / 2) (sphericalDist a b / 2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos hab₀)
  obtain ⟨c, hc, hac, hca⟩ := hp t ht ((min_le_left _ _).trans_lt (by linarith))
  have hbc : sphericalDist a b / 2 ≤ sphericalDist b c := by
    have htri : sphericalDist a b ≤ sphericalDist a c + sphericalDist b c := by
      simpa only [sphericalSpace_dist] using dist_triangle_right a b c
    have := hca.trans (min_le_right (r / 2) (sphericalDist a b / 2))
    linarith
  exact ⟨min (θ * t) (sphericalDist a b / 2), lt_min (mul_pos hθ ht) (half_pos hab₀),
    a, ha, b, hb, c, hc, (min_le_right _ _).trans (by linarith),
    (min_le_left _ _).trans hac, (min_le_right _ _).trans hbc⟩

private theorem image_levelDomain_subset {d : ℕ} {f : Rat d} {H : Set S}
    {j n : ℕ} (hj : j ≤ n) :
    ratIterate f j '' levelDomain f H n ⊆ levelDomain f H (n - j) := by
  rintro y ⟨x, hx, rfl⟩ hy
  apply hx
  change (f.val^[n - j]) ((f.val^[j]) x) ∈ H at hy
  rwa [← iterate_add_apply, Nat.sub_add_cancel hj] at hy

theorem levelDomain_thick : levelDomain_thick_type := by
  intro d f H hH
  obtain ⟨σ, hσ, a, ha, b, hb, c, hc, hsep⟩ := level_omitted_triple hH
  have homit (n : ℕ) : H ⊆ (levelDomain f H n)ᶜ := by
    have hsub : (levelDomain f H 0)ᶜ ⊆ (levelDomain f H n)ᶜ :=
      compl_subset_compl.mpr (levelDomain_antitone hH (Nat.zero_le n))
    simpa only [levelDomain_zero, compl_compl] using hsub
  have htrip (n : ℕ) :
      ∃ a ∈ (levelDomain f H n)ᶜ, ∃ b ∈ (levelDomain f H n)ᶜ, ∃ c ∈ (levelDomain f H n)ᶜ,
        σ ≤ sphericalDist a b ∧ σ ≤ sphericalDist a c ∧ σ ≤ sphericalDist b c :=
    ⟨a, homit n ha, b, homit n hb, c, homit n hc, hsep⟩
  let 𝒱 : Set (Set S) := {levelDomain f H 0}
  have h𝒱 : IsUniformlyThick 𝒱 := by
    apply (enThick_perfect (𝒰 := 𝒱) (by rintro _ rfl; exact levelDomain_open hH 0)
      ⟨σ, hσ, by rintro _ rfl; exact htrip 0⟩).mpr
    simpa only [𝒱, image_singleton, levelDomain_zero, compl_compl] using hH.2.2.2.1
  obtain ⟨_, l, h, hl, hh, hcmp⟩ := en_pullthick hH.1 f 𝒱 h𝒱 σ hσ
  refine ⟨⟨σ, hσ, by rintro _ ⟨n, rfl⟩; exact htrip n⟩,
    l, h, hl, hh, ?_⟩
  rintro _ ⟨n, rfl⟩
  refine ⟨levelDomain_open hH n, fun x hx => ?_⟩
  let W := connectedComponentIn (levelDomain f H n) x
  have hsub : W ⊆ levelDomain f H n := connectedComponentIn_subset _ _
  have hxW : x ∈ W := mem_connectedComponentIn hx
  have hW : W ∈ EnPullthickSpec.pullbackFamily f 𝒱 σ := by
    refine ⟨levelDomain f H 0, n, x, levelDomain_open hH 0, Or.inl rfl, hx, rfl, ?_⟩
    intro j hj
    have hjsub := (image_mono hsub).trans (image_levelDomain_subset hj)
    exact ⟨a, fun ha' => homit (n - j) ha (hjsub ha'),
      b, fun hb' => homit (n - j) hb (hjsub hb'),
      c, fun hc' => homit (n - j) hc (hjsub hc'), hsep⟩
  have hRW : coveringRadius W x = levelRadius f H n x := by
    have hC : connectedComponentIn W x = W :=
      isPreconnected_connectedComponentIn.connectedComponentIn hxW
    obtain ⟨p, hp⟩ :=
      (hyperbolic_of_triple (levelDomain_open hH n) hσ (htrip n)).2 x hx
    have hpW : RadiusSpec.PointedDiskCover (M := .sphere) W x p := by
      refine ⟨hxW, ?_, hp.2.2⟩
      change CoverdefsSpec.IsPlaneSphereHolomorphicCover DiskSpec.unitDisk
        (connectedComponentIn W x) p
      rw [hC]
      exact hp.2.1
    exact ((pointedDiskCover_radius hpW).1).trans
      ((pointedDiskCover_radius (M := .sphere) hp).1.symm)
  have hcW := (hcmp W hW).2 x hxW
  rw [boundary_component hxW ⟨a, homit n ha⟩, hRW] at hcW
  exact hcW

private theorem levelDomain_hyperbolic {d : ℕ} {f : Rat d} {H : Set S}
    (hH : IsLevelComplement f H) (n : ℕ) : CoverdefsSpec.IsHyperbolic (levelDomain f H n) := by
  obtain ⟨σ, hσ, ht⟩ := (levelDomain_thick f H hH).1
  exact hyperbolic_of_triple (levelDomain_open hH n) hσ (ht _ (mem_range_self n))

private theorem area_le_diameter {U : Set S}
    (h₁ : sphericalDiam U ≤ 1) (h₂ : sphericalDiam U ≤ Real.pi / 4) :
    sphericalArea U ≤ ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (sphericalDiam U) := by
  by_cases hU : U.Nonempty
  · obtain ⟨x, hx⟩ := hU
    have hdiam : 0 ≤ sphericalDiam U := by
      have h := sphericalDist_le_diam hx hx
      rwa [← level_dist, dist_self] at h
    rcases hdiam.eq_or_lt with hz | hp
    · have hsing : U ⊆ {x} := by
        intro y hy
        have h := sphericalDist_le_diam hy hx
        rw [← level_dist, ← hz] at h
        exact mem_singleton_iff.mpr (dist_le_zero.mp h)
      let : NullSingletonClass sphericalArea := areaNoAtoms .sphere
      exact (measure_mono hsing).trans (by rw [measure_singleton]; exact zero_le)
    · have hsub : U ⊆ sphericalDisk x (2 * sphericalDiam U) := by
        intro y hy
        exact (sphericalDist_le_diam hx hy).trans_lt (by linarith)
      refine (measure_mono hsub).trans
        ((sphericalArea_disk_bounds x _ (by positivity) (by linarith)).2.trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi)]
      apply ENNReal.ofReal_le_ofReal
      have hquad := mul_le_mul_of_nonneg_left h₁ hdiam
      calc
        Real.pi * (2 * sphericalDiam U) ^ 2 = (4 * Real.pi) *
            (sphericalDiam U * sphericalDiam U) := by ring
        _ ≤ (4 * Real.pi) * sphericalDiam U :=
          mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hquad) (by positivity)
  · rw [not_nonempty_iff_eq_empty.mp hU, measure_empty]
    exact zero_le

private theorem zeroLength_area_null {H : Set S} (hH : HasZeroSphericalLength H) :
    sphericalArea H = 0 := by
  by_contra hn
  have hfin : sphericalArea H ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [sphericalArea_total]; exact ENNReal.ofReal_ne_top)
      (measure_mono (subset_univ _))
  let C : ℝ := 4 * Real.pi
  have hC : 0 < C := by dsimp [C]; positivity
  let ε : ℝ := min 1 (min (Real.pi / 4) ((sphericalArea H).toReal / (2 * C)))
  have hε : 0 < ε := lt_min one_pos (lt_min (by positivity)
    (div_pos (ENNReal.toReal_pos hn hfin) (by positivity)))
  obtain ⟨U, hcover, hsmall, hsum⟩ := hH (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)
  have hbound (i : ℕ) : sphericalArea (U i) ≤ ENNReal.ofReal C *
      ENNReal.ofReal (sphericalDiam (U i)) := by
    have hi := (ENNReal.ofReal_le_ofReal_iff hε.le).mp (hsmall i)
    exact area_le_diameter (hi.trans (min_le_left _ _))
      (hi.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hle : sphericalArea H ≤ ENNReal.ofReal (C * ε) := calc
    sphericalArea H ≤ ∑' i, sphericalArea (U i) :=
      (measure_mono hcover).trans (measure_iUnion_le U)
    _ ≤ ∑' i, ENNReal.ofReal C * ENNReal.ofReal (sphericalDiam (U i)) :=
      ENNReal.tsum_le_tsum hbound
    _ ≤ ENNReal.ofReal (C * ε) := by
      rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul hC.le]
      exact mul_le_mul_of_nonneg_left hsum.le (by positivity)
  have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (mul_nonneg hC.le hε.le)] at hh
  have he : ε ≤ (sphericalArea H).toReal / (2 * C) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hm := (le_div_iff₀ (by positivity : 0 < 2 * C)).mp he
  linarith [ENNReal.toReal_pos hn hfin]

theorem levelDomain_fullArea : levelDomain_fullArea_type := by
  intro d f H hH n
  have hnull := zeroLength_area_null hH.2.2.2.2.2
  have hnon : GermSpec.ComponentwiseNonconstant univ (ratIterate f n) := by
    obtain ⟨x, hx⟩ := iterate_surjective f n (DiskSpec.sphereFinite 0)
    obtain ⟨y, hy⟩ := iterate_surjective f n DiskSpec.sphereInfty
    apply Proper.sphere_componentwiseNonconstant
    exact ⟨x, y, by rw [hx, hy]; exact OnePoint.coe_ne_infty _⟩
  have hpull := Null.preimage_null (iterate_holomorphic f n) hnon hnull
  have hzero : sphericalArea (levelDomain f H n)ᶜ = 0 := by
    change sphericalArea (univ ∩ ratIterate f n ⁻¹' H) = 0 at hpull
    simpa only [levelDomain, compl_compl, univ_inter] using hpull
  refine ⟨hzero, ?_⟩
  change sphericalArea (levelDomain f H n) = sphericalArea univ
  refine le_antisymm (measure_mono (subset_univ _)) ?_
  simpa only [hzero, add_zero] using
    (measure_univ_le_add_compl (μ := sphericalArea) (levelDomain f H n))

theorem levelRadius_decay : levelRadius_decay_type := by
  classical
  intro d f H hH
  have hV := levelDomain_antitone hH
  refine ⟨fun z i j hij => coveringRadius_mono (M := .sphere)
    (levelDomain_hyperbolic hH j) (levelDomain_hyperbolic hH i) (hV hij) z, ?_⟩
  intro ε hε
  obtain ⟨_, l, h, hl, hh, hcmp⟩ := levelDomain_thick f H hH
  obtain ⟨a, ha⟩ := hH.2.1
  let E (n : ℕ) := (levelDomain f H n)ᶜ
  let U (n : ℕ) : Set S := {z | Metric.infDist z (E n) < l * ε}
  have hE : Monotone E := fun _ _ hij => compl_subset_compl.mpr (hV hij)
  have ha₀ : a ∈ E 0 := by
    change a ∈ (levelDomain f H 0)ᶜ
    simpa only [levelDomain_zero, compl_compl] using ha
  have hEn (n : ℕ) : (E n).Nonempty := ⟨a, hE (Nat.zero_le n) ha₀⟩
  have hcover : juliaSet f ⊆ ⋃ n, U n := by
    intro z hz
    have hcl : z ∈ closure (backwardOrbit f a) :=
      (julia_backwardOrbit_closure f hH.1 (hH.2.2.1.le ha)).symm ▸ hz
    obtain ⟨y, ⟨n, hy⟩, hdist⟩ := Metric.mem_closure_iff.mp hcl (l * ε) (mul_pos hl hε)
    have hyE : y ∈ E n := by
      change y ∈ ((ratIterate f n ⁻¹' H)ᶜ)ᶜ
      rw [compl_compl]
      change ratIterate f n y ∈ H
      rwa [hy]
    exact mem_iUnion.mpr ⟨n, (Metric.infDist_le_dist_of_mem hyE).trans_lt hdist⟩
  obtain ⟨T, hT⟩ := (juliaSet_closed f).isCompact.elim_finite_subcover U
    (fun n => isOpen_lt (Metric.continuous_infDist_pt (E n)) continuous_const) hcover
  refine ⟨T.sup id, fun n hn z hz => ?_⟩
  by_cases hzV : z ∈ levelDomain f H n
  · obtain ⟨m, hm, hzm⟩ := mem_iUnion₂.mp (hT hz)
    have hmn : m ≤ n := (Finset.le_sup (f := id) hm).trans hn
    have hδ : boundaryDistance (levelDomain f H n) z < l * ε := by
      rw [boundary_eq_infDist]
      exact (Metric.infDist_le_infDist_of_subset (hE hmn) (hEn m)).trans_lt hzm
    exact (lt_of_mul_lt_mul_left (((hcmp _ (mem_range_self n)).2 z hzV).1.trans_lt hδ)
      hl.le)
  · change levelRadius f H n z < ε
    rw [levelRadius_eq_zero_of_not_mem f H n z hzV]
    exact hε

theorem levelRadius_controlledDisk : levelRadius_controlledDisk_type := by
  intro d f H hH
  obtain ⟨⟨σ, hσ, ht⟩, l, h, hl, hh, hcmp⟩ := levelDomain_thick f H hH
  refine ⟨l / 8, l / (2 * h), (h + l / 2) / l, by positivity, by positivity,
    by positivity, ?_⟩
  intro n z hz c u hc w hw
  let V := levelDomain f H n
  let R := levelRadius f H n z
  obtain ⟨b, hb, _⟩ := ht V (mem_range_self n)
  have hδ := boundary_pos (levelDomain_open hH n) ⟨b, hb⟩ hz
  have hcz : l * R ≤ boundaryDistance V z ∧ boundaryDistance V z ≤ h * R :=
    (hcmp V (mem_range_self n)).2 z hz
  have hR : 0 < R := by
    exact pos_of_mul_pos_right (hδ.trans_le hcz.2) hh.le
  obtain ⟨Z, hZ, rfl⟩ := hw
  let y := DiskSpec.A c u z R Z
  have hZ' : ‖Z‖ ≤ l / 2 := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hZ
    linarith
  have hdist : dist z y ≤ l / 2 * R := by
    rw [level_dist]
    change sphericalDist z (DiskSpec.A c u z R Z) ≤ _
    rw [physicalChart_dist c u z hc R hR]
    exact (Real.arctan_le_self (by positivity)).trans (by
      rw [mul_comm (l / 2) R]
      exact mul_le_mul_of_nonneg_left hZ' hR.le)
  have hy : y ∈ V := by
    by_contra hy
    have := boundary_le_dist (x := z) hy
    rw [← level_dist] at this
    have hlow : l * R ≤ boundaryDistance V z := hcz.1
    linarith [mul_pos hl hR]
  have hcy : l * levelRadius f H n y ≤ boundaryDistance V y ∧
      boundaryDistance V y ≤ h * levelRadius f H n y :=
    (hcmp V (mem_range_self n)).2 y hy
  have hzdy : boundaryDistance V z ≤ boundaryDistance V y + dist z y := by
    simp only [boundary_eq_infDist]
    exact Metric.infDist_le_infDist_add_dist
  have hydz : boundaryDistance V y ≤ boundaryDistance V z + dist z y := by
    simp only [boundary_eq_infDist, dist_comm z y]
    exact Metric.infDist_le_infDist_add_dist
  refine ⟨hy, ?_, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * h)]
    change l * R ≤ levelRadius f H n y * (2 * h)
    linarith only [hcz.1, hcy.2, hzdy, hdist]
  · rw [div_mul_eq_mul_div, le_div_iff₀ hl]
    change levelRadius f H n y * l ≤ (h + l / 2) * R
    linarith only [hcy.1, hcz.2, hydz, hdist]

end YeChenII
