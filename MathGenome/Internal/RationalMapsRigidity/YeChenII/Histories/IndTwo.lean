import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.IndTwo
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Levels
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Function
open scoped ENNReal
open D12Complex (sphereCoordinate)

namespace YeChenII

open GermSpec RadiusSpec MetricSpec

open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private sphericalDist_le_half_pi from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalDistToSet_eq_infDist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.Levels
open private levelDomain_hyperbolic image_levelDomain_subset from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.LevelGeometry
open private iterate_holomorphic iterate_continuous from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private cover_mapsTo zero_mem_disk disk_open from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private lift_distance_witness distance_off_component from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
open private boundary_le_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private thicknessData sphere_distance_control diskDistance_zero_upper from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick

attribute [local instance] sphericalSpace

private theorem landing_mapsTo {d : ℕ} (f : Rat d) (H : Set S) (j : ℕ) :
    MapsTo (ratIterate f j) (levelDomain f H j) (levelDomain f H 0) := by
  apply mapsTo_iff_image_subset.mpr
  simpa only [Nat.sub_self] using
    (image_levelDomain_subset (f := f) (H := H) (le_refl j))

private theorem landing_contracts {d : ℕ} (f : Rat d) (H : Set S)
    (hH : IsLevelComplement f H) (j : ℕ) {z w : S}
    (hz : z ∈ levelDomain f H j) (hw : w ∈ levelDomain f H j) :
    CoverdefsSpec.hyperbolicDistance (levelDomain f H 0)
        (ratIterate f j z) (ratIterate f j w) ≤
      CoverdefsSpec.hyperbolicDistance (levelDomain f H j) z w := by
  exact distance_contract (M := .sphere) (N := .sphere)
    (levelDomain_hyperbolic hH j) (levelDomain_hyperbolic hH 0)
    (holomorphic_restrict (iterate_holomorphic f j) (levelDomain_relations f H hH j).1
      (subset_univ _)) (landing_mapsTo f H j) z hz w hw

private theorem landing_control {d : ℕ} (f : Rat d) (H : Set S)
    (hH : IsLevelComplement f H) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ j z w, z ∈ levelDomain f H j → w ∈ levelDomain f H j →
      CoverdefsSpec.hyperbolicDistance (levelDomain f H j) z w ≤ ENNReal.ofReal L →
      dist (ratIterate f j w) (ratIterate f j z) < ε := by
  obtain ⟨l, hl, hData⟩ := thicknessData (levelDomain_thick f H hH)
  let V := levelDomain f H 0
  obtain ⟨hV, hne, hcmp⟩ := hData V (mem_range_self 0)
  let B : ℝ := Real.pi / 2
  have hB : 0 < B := half_pos Real.pi_pos
  let L := l * Real.log (1 + ε / (2 * B))
  have hL : 0 < L := mul_pos hl (Real.log_pos (lt_add_of_pos_right 1 (div_pos hε (by positivity))))
  refine ⟨L, hL, fun j z w hz hw hD => ?_⟩
  let x := ratIterate f j z
  let y := ratIterate f j w
  have hx : x ∈ V := landing_mapsTo f H j hz
  have hxy : domainDistance (M := .sphere) V x y ≤ ENNReal.ofReal L :=
    (landing_contracts f H hH j hz hw).trans hD
  have hy : y ∈ connectedComponentIn V x := by
    by_contra h
    rw [distance_off_component (M := .sphere) V x y h] at hxy
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hxy)
  obtain ⟨p, hp⟩ := hV.2 x hx
  obtain ⟨b, hby, hd⟩ :=
    (lift_distance_witness distance_lift (M := .sphere) hp ⟨0, zero_mem_disk⟩ hy).1
  change domainDistance (M := .sphere) V (p 0) y = _ at hd
  rw [hp.2.2] at hd
  rw [hd] at hxy
  have hb := (ENNReal.ofReal_le_ofReal_iff hL.le).mp hxy
  obtain ⟨q, hq⟩ := hne
  have hδ : CoverdefsSpec.boundaryDistance V x ≤ B :=
    (boundary_le_dist (x := x) hq).trans (sphericalDist_le_half_pi x q)
  have he : Real.exp (SchwarzSpec.diskDistance 0 b / l) - 1 ≤ ε / (2 * B) := by
    have hle : SchwarzSpec.diskDistance 0 b / l ≤ Real.log (1 + ε / (2 * B)) :=
      (div_le_iff₀ hl).mpr (by simpa only [L, mul_comm] using hb)
    have hh := Real.exp_le_exp.mpr hle
    rw [Real.exp_log (by positivity : 0 < 1 + ε / (2 * B))] at hh
    linarith
  have hδ₀ : 0 ≤ CoverdefsSpec.boundaryDistance V x := by
    change 0 ≤ sphericalDistToSet x Vᶜ
    rw [sphericalDistToSet_eq_infDist]
    exact Metric.infDist_nonneg
  change dist y x < ε
  rw [sphericalSpace_dist, ← hby]
  calc
    _ ≤ CoverdefsSpec.boundaryDistance V x *
        (Real.exp (SchwarzSpec.diskDistance 0 b / l) - 1) :=
      sphere_distance_control hl hcmp hp b.property
    _ ≤ CoverdefsSpec.boundaryDistance V x * (ε / (2 * B)) :=
      mul_le_mul_of_nonneg_left he hδ₀
    _ ≤ B * (ε / (2 * B)) := mul_le_mul_of_nonneg_right hδ (by positivity)
    _ = ε / 2 := by field_simp [hB.ne']
    _ < ε := half_lt_self hε

private theorem separated_mem {d : ℕ} {f : Rat d} {H : Fin 2 → Set S} {δ : ℝ}
    {i : Fin 2} {j : ℕ} {z : S} (hδ : 0 < δ)
    (h : IsLevelSeparated f H δ i j z) : z ∈ twoLevelDomain f H i j := by
  change δ ≤ sphericalDistToSet (ratIterate f j z) (H i) at h
  rw [sphericalDistToSet_eq_infDist] at h
  intro hz
  change ratIterate f j z ∈ H i at hz
  have hn := Metric.infDist_zero_of_mem hz
  exact hδ.not_ge (h.trans_eq hn)

private theorem separation_move {x y : S} {H : Set S} {δ ε : ℝ}
    (hs : δ + ε ≤ sphericalDistToSet x H)
    (hxy : dist y x < ε) : δ < sphericalDistToSet y H := by
  rw [sphericalDistToSet_eq_infDist] at hs ⊢
  linarith [Metric.infDist_le_infDist_add_dist (s := H) (x := x) (y := y), dist_comm x y]

/-- Shrinking the parameter disk gives an admissible test map for the
derivative supremum of any domain containing its image. -/
private theorem radius_of_shrunk_cover {U V : Set S} {z : S} {p : ℂ → S}
    (hp : PointedDiskCover (M := .sphere) U z p) (hV : IsHyperbolic V)
    {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1)
    (hmap : MapsTo (fun w : ℂ => p ((u : ℂ) * w)) DiskSpec.unitDisk V) :
    u * CoverdefsSpec.coveringRadius U z ≤ CoverdefsSpec.coveringRadius V z := by
  let g : ℂ → ℂ := fun w => (u : ℂ) * w
  have hd (w : ℂ) : HasDerivAt g (u : ℂ) w := by
    simpa only [g, id, mul_one] using (hasDerivAt_id w).const_mul (u : ℂ)
  have hg : Holomorphic (M := .plane) (N := .plane) DiskSpec.unitDisk g :=
    ⟨disk_open, fun w _ => (hd w).differentiableAt⟩
  have hgu : MapsTo g DiskSpec.unitDisk DiskSpec.unitDisk := by
    intro w hw
    change dist w 0 < 1 at hw
    change dist (g w) 0 < 1
    simp only [g, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    rw [dist_zero_right] at hw
    exact (mul_le_mul_of_nonneg_right hu₁ (norm_nonneg w)).trans_lt (by simpa using hw)
  have hg0 : g 0 = 0 := mul_zero _
  have hz : (p ∘ g) 0 = z := by rw [comp_apply, hg0, hp.2.2]
  apply (coveringRadius_isGreatest (M := .sphere) hV (hz ▸ hmap zero_mem_disk)).2
  refine ⟨p ∘ g, Germs.holomorphic_comp hg hp.2.1.1 hgu, hmap, hz, ?_⟩
  rw [Germs.derivative_norm_comp hg hp.2.1.1 hgu zero_mem_disk, hg0]
  have hr := (pointedDiskCover_radius hp).1
  change CoverdefsSpec.coveringRadius U z = _ at hr
  change u * CoverdefsSpec.coveringRadius U z = _ * ‖deriv g 0‖
  rw [hr, (hd 0).deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu, mul_comm]

private theorem cover_distance_le {U : Set S} {z : S} {p : ℂ → S}
    (hp : PointedDiskCover (M := .sphere) U z p) {w : ℂ} (hw : w ∈ DiskSpec.unitDisk) :
    CoverdefsSpec.hyperbolicDistance U z (p w) ≤
      ENNReal.ofReal (SchwarzSpec.diskDistance 0 w) := by
  have h := (lift_distance_witness distance_lift (M := .sphere)
    hp ⟨0, zero_mem_disk⟩ (cover_mapsTo hp.2.1 hw)).2 ⟨w, hw⟩ rfl
  simpa only [hp.2.2] using h

private theorem radius_le_max {d : ℕ} (f : Rat d) (H : Fin 2 → Set S)
    (z : S) (j : ℕ) (i : Fin 2) :
    twoLevelRadius f H i j z ≤ maxLevelRadius f H j z := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem ind_two : IndTwoSpec.ind_two_type := by
  intro d f xStar H σ hH hσ
  change IsTwoLevelSystem f xStar H at hH
  change IsTwoLevelSeparation f H σ at hσ
  obtain ⟨hσ, hsep⟩ := hσ
  have hcomp (i : Fin 2) := (hH.2 i).1
  have hthick (i : Fin 2) := levelDomain_thick f (H i) (hcomp i)
  have hfc : UniformContinuous (ratIterate f 1) :=
    CompactSpace.uniformContinuous_of_continuous (iterate_continuous f 1)
  obtain ⟨η, hη, hηf⟩ := Metric.uniformContinuous_iff.mp hfc σ hσ
  let ε := min σ η
  have hε : 0 < ε := lt_min hσ hη
  obtain ⟨L₀, hL₀, hctl₀⟩ := landing_control f (H 0) (hcomp 0) hε
  obtain ⟨L₁, hL₁, hctl₁⟩ := landing_control f (H 1) (hcomp 1) hε
  let L := min L₀ L₁
  have hL : 0 < L := lt_min hL₀ hL₁
  have ctl (i : Fin 2) (j : ℕ) (z w : S)
      (hz : z ∈ twoLevelDomain f H i j) (hw : w ∈ twoLevelDomain f H i j)
      (hD : CoverdefsSpec.hyperbolicDistance (twoLevelDomain f H i j) z w ≤
        ENNReal.ofReal L) :
      dist (ratIterate f j w) (ratIterate f j z) < ε := by
    fin_cases i
    · exact hctl₀ j z w hz hw (hD.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
    · exact hctl₁ j z w hz hw (hD.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _)))
  let u := min (1 / 2 : ℝ) (L / 4)
  have hu : 0 < u := lt_min (by norm_num) (by positivity)
  have hu₁ : u ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have shrunk (z : S) (j : ℕ) :
      ∃ i : Fin 2, ∃ p : ℂ → S, PointedDiskCover (M := .sphere) (twoLevelDomain f H i j) z p ∧
        twoLevelRadius f H i j z = maxLevelRadius f H j z ∧
        ∀ w ∈ DiskSpec.unitDisk,
          dist (ratIterate f j (p ((u : ℂ) * w))) (ratIterate f j z) < ε := by
    have hmax : ∃ i : Fin 2, twoLevelRadius f H i j z = maxLevelRadius f H j z := by
      rcases le_total (twoLevelRadius f H 0 j z) (twoLevelRadius f H 1 j z) with h | h
      · exact ⟨1, (max_eq_right h).symm⟩
      · exact ⟨0, (max_eq_left h).symm⟩
    obtain ⟨i, hi⟩ := hmax
    have hz : z ∈ twoLevelDomain f H i j := by
      by_contra hz
      have hr := (maxLevelRadius_properties f xStar H hH).1 z j
      change 0 < maxLevelRadius f H j z at hr
      rw [← hi, show twoLevelRadius f H i j z = 0 from
        levelRadius_eq_zero_of_not_mem f (H i) j z hz] at hr
      exact lt_irrefl _ hr
    obtain ⟨p, hp⟩ := (levelDomain_hyperbolic (hcomp i) j).2 z hz
    refine ⟨i, p, hp, hi, fun w hw => ?_⟩
    let b := (u : ℂ) * w
    have hwu : ‖w‖ < 1 := by
      change dist w 0 < 1 at hw
      simpa only [dist_zero_right] using hw
    have hbu : ‖b‖ ≤ u := by
      simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hwu.le hu.le
    have hb : b ∈ DiskSpec.unitDisk := by
      change dist b 0 < 1
      rw [dist_zero_right]
      exact hbu.trans_lt ((min_le_left _ _).trans_lt (by norm_num))
    apply ctl i j z (p b) hz (connectedComponentIn_subset _ _ (cover_mapsTo (M := .plane) (N := .sphere) hp.2.1 hb))
    apply (cover_distance_le hp hb).trans (ENNReal.ofReal_le_ofReal _)
    have hd := diskDistance_zero_upper (hbu.trans (min_le_left _ _))
    have h4 := min_le_right (1 / 2 : ℝ) (L / 4)
    linarith
  have comparable (z : S) (j : ℕ) (i : Fin 2) (hs : IsLevelSeparated f H σ i j z) :
      u * maxLevelRadius f H j z ≤ twoLevelRadius f H i j z := by
    obtain ⟨m, p, hp, hr, hctl⟩ := shrunk z j
    rw [← hr]
    apply radius_of_shrunk_cover hp (levelDomain_hyperbolic (hcomp i) j) hu hu₁
    intro w hw hh
    have hdist := (hctl w hw).trans_le (min_le_left _ _)
    have hs' : 0 + σ ≤ sphericalDistToSet (ratIterate f j z) (H i) := by
      rw [zero_add]
      exact hs
    have hpos := separation_move hs' hdist
    change ratIterate f j (p ((u : ℂ) * w)) ∈ H i at hh
    rw [sphericalDistToSet_eq_infDist, Metric.infDist_zero_of_mem hh] at hpos
    exact lt_irrefl _ hpos
  refine ⟨⟨u, hu, fun z j i hs => ⟨comparable z j i hs, radius_le_max f H z j i⟩⟩,
    ⟨u, hu, fun z j => ?_⟩, ?_⟩
  · change u * maxLevelRadius f H j z ≤ maxLevelRadius f H (j + 1) z
    obtain ⟨i, hi⟩ := hsep z (j + 1)
    obtain ⟨m, p, hp, hr, hctl⟩ := shrunk z j
    rw [← hr]
    apply le_trans _ (radius_le_max f H z (j + 1) i)
    apply radius_of_shrunk_cover hp (levelDomain_hyperbolic (hcomp i) (j + 1)) hu hu₁
    intro w hw hh
    have he := hηf ((hctl w hw).trans_le (min_le_right _ _))
    have succ (x : S) : ratIterate f (j + 1) x = ratIterate f 1 (ratIterate f j x) := by
      change (f.val^[j + 1]) x = (f.val^[1]) ((f.val^[j]) x)
      rw [iterate_succ_apply', iterate_one]
    rw [← succ, ← succ] at he
    have hpos := separation_move (show σ + σ ≤
      sphericalDistToSet (ratIterate f (j + 1) z) (H i) by
        rw [← two_mul]; exact hi) he
    change ratIterate f (j + 1) (p ((u : ℂ) * w)) ∈ H i at hh
    rw [sphericalDistToSet_eq_infDist, Metric.infDist_zero_of_mem hh] at hpos
    exact hσ.not_ge hpos.le
  · have diskData (i : Fin 2) : ∃ κ C : ℝ, 0 < κ ∧ 0 < C ∧
        ∀ j z, z ∈ twoLevelDomain f H i j →
        ∀ t : ℝ, 0 < t → t ≤ κ →
          let B := DiskSpec.sphericalDisk z (t * twoLevelRadius f H i j z)
          B ⊆ connectedComponentIn (twoLevelDomain f H i j) z ∧
          ∀ w ∈ B, ∀ y ∈ B, CoverdefsSpec.hyperbolicDistance
            (twoLevelDomain f H i j) w y ≤ ENNReal.ofReal (C * t) := by
      obtain ⟨κ, C, hκ, hC, hb⟩ := thick_smallBall (hthick i)
      exact ⟨κ, C, hκ, hC, fun j z hz t ht htk => hb _ (mem_range_self j) z hz t ht htk⟩
    obtain ⟨κ₀, C₀, hκ₀, hC₀, hb₀⟩ := diskData 0
    obtain ⟨κ₁, C₁, hκ₁, hC₁, hb₁⟩ := diskData 1
    let C := max C₀ C₁
    have hC : 0 < C := hC₀.trans_le (le_max_left _ _)
    let t := min (min κ₀ κ₁) (L / C)
    have ht : 0 < t := lt_min (lt_min hκ₀ hκ₁) (div_pos hL hC)
    have hCt : C * t ≤ L := by
      have hh := (le_div_iff₀ hC).mp (min_le_right (min κ₀ κ₁) (L / C))
      rwa [mul_comm] at hh
    obtain ⟨K₀, hK₀, hk₀⟩ := thick_radiusComparable (hthick 0) L hL.le
    obtain ⟨K₁, hK₁, hk₁⟩ := thick_radiusComparable (hthick 1) L hL.le
    let K := max K₀ K₁
    have hK : 0 < K := hK₀.trans_le (le_max_left _ _)
    let a := t * u / 8
    have hmax : ∀ z j, 0 < maxLevelRadius f H j z :=
      (maxLevelRadius_properties f xStar H hH).1
    refine ⟨a, u / K, K, by dsimp [a]; positivity, by positivity, hK, ?_⟩
    intro z j i hi k phase hk w hw
    change w ∈ DiskSpec.A k phase z (maxLevelRadius f H j z) '' _ at hw
    obtain ⟨Z, hZ, rfl⟩ := hw
    let r := maxLevelRadius f H j z
    let y := DiskSpec.A k phase z r Z
    let U := twoLevelDomain f H i j
    have hhalf : IsLevelSeparated f H σ i j z :=
      (show σ ≤ 2 * σ by linarith).trans hi
    have hz : z ∈ U := separated_mem hσ hhalf
    have hR := comparable z j i hhalf
    have hr : 0 < r := hmax z j
    have hsmall : y ∈ DiskSpec.sphericalDisk z (t * twoLevelRadius f H i j z) := by
      change DiskSpec.sphericalDist z y < _
      rw [show DiskSpec.sphericalDist z y = Real.arctan (r * ‖Z‖) from
        physicalChart_dist k phase z hk r hr Z]
      have hZn : ‖Z‖ ≤ 4 * a := by simpa only [Metric.mem_closedBall, dist_zero_right] using hZ
      apply (Real.arctan_le_self (by positivity)).trans_lt
      calc
        r * ‖Z‖ ≤ r * (4 * a) := mul_le_mul_of_nonneg_left hZn hr.le
        _ < t * (u * r) := by dsimp [a]; nlinarith [mul_pos (mul_pos ht hu) hr]
        _ ≤ _ := mul_le_mul_of_nonneg_left hR ht.le
    have hball : let B := DiskSpec.sphericalDisk z (t * twoLevelRadius f H i j z)
        B ⊆ connectedComponentIn U z ∧
          ∀ v ∈ B, ∀ w ∈ B,
            CoverdefsSpec.hyperbolicDistance U v w ≤ ENNReal.ofReal L := by
      fin_cases i
      · obtain ⟨hs, hd⟩ := hb₀ j z hz t ht
          ((min_le_left _ _).trans (min_le_left _ _))
        exact ⟨hs, fun v hv w hw => (hd v hv w hw).trans (ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) ht.le).trans hCt))⟩
      · obtain ⟨hs, hd⟩ := hb₁ j z hz t ht
          ((min_le_left _ _).trans (min_le_right _ _))
        exact ⟨hs, fun v hv w hw => (hd v hv w hw).trans (ENNReal.ofReal_le_ofReal
          ((mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) ht.le).trans hCt))⟩
    have hzB : z ∈ DiskSpec.sphericalDisk z (t * twoLevelRadius f H i j z) := by
      change sphericalDist z z < _
      rw [← sphericalSpace_dist, dist_self]
      exact mul_pos ht ((mul_pos hu hr).trans_le hR)
    have hy := connectedComponentIn_subset U z (hball.1 hsmall)
    have hD := hball.2 z hzB y hsmall
    have hctl := (ctl i j z y hz hy hD).trans_le (min_le_left _ _)
    have hys : IsLevelSeparated f H σ i j y :=
      (separation_move (by rw [← two_mul]; exact hi) hctl).le
    have hrad : twoLevelRadius f H i j z ≤ K * twoLevelRadius f H i j y ∧
        twoLevelRadius f H i j y ≤ K * twoLevelRadius f H i j z := by
      have widen (K' : ℝ) (hK' : K' ≤ K)
          (hc : twoLevelRadius f H i j z ≤ K' * twoLevelRadius f H i j y ∧
            twoLevelRadius f H i j y ≤ K' * twoLevelRadius f H i j z) :=
        And.intro (hc.1.trans (mul_le_mul_of_nonneg_right hK'
          ((mul_pos hu (hmax y j)).le.trans (comparable y j i hys))))
          (hc.2.trans (mul_le_mul_of_nonneg_right hK' ((mul_pos hu hr).le.trans hR)))
      fin_cases i
      · exact widen K₀ (le_max_left _ _) (hk₀ _ (mem_range_self j) z hz y hy hD)
      · exact widen K₁ (le_max_right _ _) (hk₁ _ (mem_range_self j) z hz y hy hD)
    change y ∈ U ∧ (u / K) * r ≤ twoLevelRadius f H i j y ∧
      twoLevelRadius f H i j y ≤ K * r ∧ IsLevelSeparated f H σ i j y
    refine ⟨hy, ?_, hrad.2.trans (mul_le_mul_of_nonneg_left (radius_le_max f H z j i) hK.le), hys⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hK, mul_comm _ K]
    exact hR.trans hrad.1

end YeChenII
