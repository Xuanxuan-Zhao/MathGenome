import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiSourceCompact
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiLevelSequence
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
import Mathlib.Analysis.SpecificLimits.Basic

open Filter Set Function
open scoped Topology
open D12Complex (SphereCoordinate sphereCoordinate)

noncomputable section

namespace YeChenII

open HiSourceCompactSpec
open LimitSpec (freeFilter)
open GermSpec (Holomorphic)
local notation "R" => CoverdefsSpec.coveringRadius
local notation "δ" => CoverdefsSpec.boundaryDistance
local notation "D" => CoverdefsSpec.hyperbolicDistance
local notation "distS" => DiskSpec.sphericalDist
local notation "iterateRat" => RatdefsSpec.ratIterate
local notation "J" => DynSpec.juliaSet
set_option linter.style.haveILetI false
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private thicknessData distance_bound_from_center from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
open private boundary_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private distance_off_component lift_distance_witness from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Metric
open private physicalHolomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnKernel
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private holContinuous disk_mapsTo_component from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private physical_near_center finite_openEmbedding
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.KernelDistance
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private physicalChart_injective sphericalDist_triangle from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private localCoverage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private diskDistance_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Schwarz

private theorem level_mem_family {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (n i : ℕ) :
    (data.history n).level i ∈
      range (fun p : ℕ × ℕ => LeveldefsSpec.levelDomain f (data.history p.1).seed p.2) :=
  ⟨(n, (data.history n).base + i), rfl⟩

private theorem julia_mapsTo_iterate {d : ℕ} (f : Rat d) (k : ℕ) :
    MapsTo (iterateRat f k) (J f) (J f) := by
  apply MapsTo.iterate
  intro x hx
  change x ∈ f.val ⁻¹' J f
  rwa [juliaSet_preimage f]

theorem levelHistoryRadiiVanish : levelHistoryRadiiVanish_type := by
  intro d f u data ε hε
  obtain ⟨k, hk⟩ := data.uniform_decay ε hε
  filter_upwards [data.base_tendsto.eventually_ge_atTop k] with n hn i
  exact (le_abs_self _).trans_lt
    (hk n ((data.history n).base + i.val) (by omega) _ <|
      julia_mapsTo_iterate f _ (data.history n).source_mem_julia)

private theorem sourceRadius_pos {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) (n : ℕ) :
    0 < sourceRadius (data.history n) := by
  let h := data.history n
  obtain ⟨_, _, hU⟩ := thicknessData data.uniform_thickness
  have hd := hU _ (level_mem_family data n h.length)
  obtain ⟨_, b, _, hb, hh⟩ := data.uniform_thickness.2
  exact pos_of_mul_pos_right ((boundary_pos hd.1.1 hd.2.1 h.source_mem_level).trans_le
    ((hh _ (level_mem_family data n h.length)).2 _ h.source_mem_level).2) hb.le

private theorem sourceRadius_tendsto {d : ℕ} {f : Rat d} {u : FreeUltrafilter}
    (data : LevelHistorySequence f u) :
    Tendsto (fun n => sourceRadius (data.history n)) (freeFilter u) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [levelHistoryRadiiVanish data ε hε] with n hn
  have he : sourceRadius (data.history n) < ε := by
    simpa [HiLevelSequenceSpec.LevelHistory.radius, HiLevelSequenceSpec.LevelHistory.mark,
      sourceRadius, sourceLevel, RatdefsSpec.ratIterate] using hn (Fin.last (data.history n).length)
  simpa [Real.dist_eq, abs_of_pos (sourceRadius_pos data n)] using he

/-- A single sequence along which to apply the ordinary pointed-limit theorem.
The full-filter compact containment is proved separately. -/
private theorem sourceKernel_geometry
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {data : LevelHistorySequence f u}
    {c : ℕ → SphereCoordinate} {p : ℕ → UnitPhase} {E : Set S}
    (h : SourceKernelData data c p E) :
    sphereFinite 0 ∉ E ∧ IsDomain (pointedKernel E) ∧ IsPlaneHyperbolic (pointedKernel E) := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  let U := fun n => sourceLevel (data.history n)
  let x := fun n => (data.history n).source
  let s := fun n => sourceRadius (data.history n)
  let e := fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)
  have he (k : ℕ) : 0 < e k := by dsimp [e]; positivity
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let G := fun n => scaledComplement (c n) (p n) (x n) (s n) (U n)
  have hn (k : ℕ) : ∃ n, dist (s n) 0 < e k ∧
      (∀ a ∈ G n, ∃ b ∈ E, sphericalDist a b < e k) ∧
      (∀ b ∈ E, ∃ a ∈ G n, sphericalDist b a < e k) := by
    exact ((Metric.tendsto_nhds.mp (sourceRadius_tendsto data) _ (he k)).and
      (h.2.2 _ (he k))).exists
  choose τ hτ using hn
  have hs : Tendsto (s ∘ τ) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [he0.eventually_lt_const hε] with k hk
    exact (hτ k).1.trans hk
  have hG : TendstoSphericalHausdorff atTop (G ∘ τ) E := by
    intro ε hε
    filter_upwards [he0.eventually_lt_const hε] with k hk
    constructor
    · intro a ha
      obtain ⟨b, hb, hab⟩ := (hτ k).2.1 a ha
      exact ⟨b, hb, hab.trans hk⟩
    · intro b hb
      obtain ⟨a, ha, hba⟩ := (hτ k).2.2 b hb
      exact ⟨a, ha, hba.trans hk⟩
  have hfamily : IsUniformlyThick (range (U ∘ τ)) := by
    obtain ⟨⟨σ, hσ, ht⟩, l, b, hl, hb, hbds⟩ := data.uniform_thickness
    have hm : range (U ∘ τ) ⊆
        range (fun z : ℕ × ℕ => LeveldefsSpec.levelDomain f (data.history z.1).seed z.2) := by
      rintro V ⟨k, rfl⟩
      exact level_mem_family data (τ k) (data.history (τ k)).length
    exact ⟨⟨σ, hσ, fun V hv => ht V (hm hv)⟩, l, b, hl, hb, fun V hv => hbds V (hm hv)⟩
  have hsc : KernelDistanceSpec.PointedScales (U ∘ τ) (x ∘ τ) (s ∘ τ) (c ∘ τ) :=
    ⟨hfamily, fun k => ⟨(data.history (τ k)).source_mem_level, h.1 (τ k),
      sourceRadius_pos data (τ k)⟩, hs, 1, 1, one_pos, one_pos,
      Eventually.of_forall fun _ => by simp [U, x, s, sourceRadius]⟩
  have hlimit := pointedLimits (U ∘ τ) (x ∘ τ) (s ∘ τ) (c ∘ τ) (p ∘ τ) E hsc h.2.1 hG
  exact ⟨hlimit.1, hlimit.2.1, hlimit.2.2.1⟩

private theorem compact_lifts {B K : Set ℂ} (hB : IsDomain B) (hH : IsPlaneHyperbolic B)
    (h0 : (0 : ℂ) ∈ B) (hK : IsCompact K) (hKB : K ⊆ B) :
    ∃ (g : ℂ → ℂ) (t : ℝ), IsPlanePointedDiskCover B 0 g ∧ 0 < t ∧ t < 1 ∧
      K ⊆ g '' Metric.closedBall 0 t := by
  have hcomp := hB.2.2.connectedComponentIn h0
  obtain ⟨g, hg⟩ := hH.2 0 h0
  obtain ⟨m, hm, ht, _, _⟩ := distance_complete (M := .plane) hH 0 h0
  let C := connectedComponentIn B (0 : ℂ)
  let x : C := ⟨0, mem_connectedComponentIn h0⟩
  have hsub : K ⊆ C := by simpa only [C, hcomp] using hKB
  have hc : IsCompact (Subtype.val ⁻¹' K : Set C) := by
    rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe,
      inter_eq_left.mpr hsub]
    exact hK
  let d₀ := fun y : C => @dist C m.toDist x y
  have hcont : Continuous d₀ := by
    let T := m.toUniformSpace.toTopologicalSpace
    have hc' : @Continuous C ℝ T inferInstance d₀ :=
      @Continuous.dist C C m.toPseudoMetricSpace T (fun _ => x) id
        (@continuous_const C C T T x) (@continuous_id C T)
    exact (congrArg (fun t => @Continuous C ℝ t inferInstance d₀) ht).mp hc'
  obtain ⟨L, hL⟩ := (hc.image hcont).bddAbove
  let L' := max L 1
  have hL' : 0 < L' := zero_lt_one.trans_le (le_max_right _ _)
  let t := Real.tanh (L' / 2)
  have ht0 : 0 < t := by
    dsimp [t]
    rw [Real.tanh_eq]
    apply div_pos _ (by positivity)
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  refine ⟨g, t, hg, ht0, Real.tanh_lt_one _, ?_⟩
  intro z hz
  let y : C := ⟨z, hsub hz⟩
  have hdy : d₀ y ≤ L' := (hL (mem_image_of_mem d₀ hz)).trans (le_max_left _ _)
  have hDist : (planeHyperbolicDistance B 0 z).toReal ≤ L' := by
    change (MetricSpec.domainDistance (M := .plane) B x.val y.val).toReal ≤ L'
    rw [← hm x y, ENNReal.toReal_ofReal (@dist_nonneg C m.toPseudoMetricSpace x y)]
    exact hdy
  have hz' : z ∈ g '' {w ∈ unitDisk | SchwarzSpec.diskDistance 0 w ≤ L'} := by
    rw [(pointedCover_balls (M := .plane) hg L' hL'.le).2]
    exact ⟨hsub hz, hDist⟩
  obtain ⟨w, hw, rfl⟩ := hz'
  refine ⟨w, ?_, rfl⟩
  have htlt : t < 1 := Real.tanh_lt_one _
  have hwlt : ‖w‖ < 1 := by simpa [unitDisk, DiskSpec.unitDisk, DiskSpec.disk, dist_zero_right] using hw.1
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Real.artanh_le_artanh_iff ⟨by linarith [norm_nonneg w], hwlt⟩ ⟨by linarith, htlt⟩).mp
  rw [show t = Real.tanh (L' / 2) from rfl, Real.artanh_tanh]
  have hh := hw.2
  rw [diskDistance_zero] at hh
  linarith

private theorem source_distance_bound
    {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {data : LevelHistorySequence f u}
    {c : ℕ → SphereCoordinate} {p : ℕ → UnitPhase} {E : Set S}
    (h : SourceKernelData data c p E) {K : Set ℂ} (hK : IsCompact K)
    (hKB : K ⊆ pointedKernel E) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in freeFilter u,
      ∀ z ∈ K, sourceChart data c p n z ∈ sourceLevel (data.history n) ∧
        D (sourceLevel (data.history n)) (data.history n).source
          (sourceChart data c p n z) ≤ ENNReal.ofReal L := by
  obtain ⟨hzero, hB, hH⟩ := sourceKernel_geometry h
  have h0 : (0 : ℂ) ∈ pointedKernel E := mem_connectedComponentIn hzero
  obtain ⟨g, t, hg, ht, ht1, hKt⟩ := compact_lifts hB hH h0 hK hKB
  obtain ⟨v, htv, hv1⟩ := exists_between ht1
  have hv : 0 < v := ht.trans htv
  have hV : Metric.closedBall (0 : ℂ) v ⊆ unitDisk :=
    Metric.closedBall_subset_ball hv1
  have hmaps : MapsTo g unitDisk (pointedKernel E) :=
    hg.2.1.2.2.1.choose.mono_right (connectedComponentIn_subset _ _)
  have hcompact : IsCompact (g '' Metric.closedBall (0 : ℂ) v) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((holContinuous (M := .plane) (N := .plane) hg.2.1.1).mono hV)
  have hsub := image_subset_iff.mpr (hmaps.mono_left hV)
  have hcontain := eventuallyContainsCompacts_pointedKernel h.2.1 hzero h.2.2 _ hcompact hsub
  let a := t / v
  have ha : 0 < a := div_pos ht hv
  have ha1 : a < 1 := (div_lt_one hv).mpr htv
  let L := max 1 (2 * Real.artanh a)
  refine ⟨L, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hcontain] with n hn
  let U := sourceLevel (data.history n)
  let P := sourceChart data c p n
  let x := (data.history n).source
  have hx : x ∈ U := (data.history n).source_mem_level
  have hmap : MapsTo P (g '' Metric.closedBall (0 : ℂ) v) U := by
    intro z hz
    have hz' := hn hz
    rwa [← scaledDomain_eq_planeComplement] at hz'
  have hscale : MapsTo (fun w : ℂ => (v : ℂ) * w) unitDisk
      (Metric.closedBall (0 : ℂ) v) := by
    intro w hw
    change dist w 0 < 1 at hw
    rw [dist_zero_right] at hw
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hv]
    exact mul_le_of_le_one_right hv.le hw.le
  let G := fun w : ℂ => P (g ((v : ℂ) * w))
  have hmapG : MapsTo G unitDisk U := hmap.comp ((mapsTo_image _ _).comp hscale)
  have hG : Holomorphic (M := .plane) (N := .sphere) unitDisk G := by
    have hmul : Holomorphic (M := .plane) (N := .plane) unitDisk
        (fun w : ℂ => (v : ℂ) * w) :=
      ⟨Metric.isOpen_ball, fun _ _ => (analyticAt_const.mul analyticAt_id).differentiableAt⟩
    exact Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
      (Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .plane)
        hmul hg.2.1.1 (hscale.mono_right hV))
      (physicalHolomorphic (c n) (p n) x (sourceRadius_pos data n))
      (mapsTo_univ _ _)
  have hG0 : G 0 = x := by
    dsimp [G, P]
    rw [mul_zero, hg.2.2]
    change DiskSpec.rotationAt (c n) (p n) x
      (DiskSpec.sphereFinite ((sourceRadius (data.history n) : ℂ) * 0)) = x
    rw [mul_zero, rotationAt_center _ _ _ (h.1 n)]
  obtain ⟨_, _, hlevels⟩ := thicknessData data.uniform_thickness
  have hU := (hlevels U (level_mem_family data n (data.history n).length)).1
  intro z hz
  obtain ⟨w, hw, rfl⟩ := hKt hz
  have hwn : ‖w‖ ≤ t := by simpa [dist_zero_right] using hw
  let b := w / (v : ℂ)
  have hb : ‖b‖ ≤ a := by
    simp only [b, a, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv]
    exact div_le_div_of_nonneg_right hwn hv.le
  have hbD : b ∈ unitDisk := by simpa [unitDisk, DiskSpec.unitDisk, DiskSpec.disk, dist_zero_right] using hb.trans_lt ha1
  have hGb : G b = P (g w) := by
    dsimp only [G, b]
    rw [mul_div_cancel₀ _ (by exact_mod_cast hv.ne')]
  change P (g w) ∈ U ∧ D U x (P (g w)) ≤ ENNReal.ofReal L
  rw [← hGb]
  refine ⟨hmapG hbD, ?_⟩
  obtain ⟨q, hq⟩ := hU.2 x hx
  have h0D : (0 : ℂ) ∈ unitDisk := Metric.mem_ball_self one_pos
  have hGC : MapsTo G unitDisk (connectedComponentIn U x) := by
    rw [← hG0]
    exact disk_mapsTo_component hG hmapG
  obtain ⟨j, hj, hjD, hj0, hje, _⟩ :=
    Lift.pointed_holomorphic_lift (A := .plane) (E := .plane) (B := .sphere)
      Lift.unitDisk_simplyConnected hq.2.1 hG hGC h0D h0D (by rw [hq.2.2, hG0])
  have hqjb : q (j b) = G b := hje hbD
  have hdist := (lift_distance_witness distance_lift (M := .sphere) hq ⟨0, h0D⟩
    (hGC hbD)).2 ⟨j b, hjD hbD⟩ hqjb
  have hSP := (diskSchwarzPick j hj hjD 0 h0D).1 b hbD
  rw [hj0, diskDistance_zero, diskDistance_zero] at hSP
  have ha' := (Real.artanh_le_artanh_iff ⟨by linarith [norm_nonneg b], hb.trans_lt ha1⟩
    ⟨by linarith, ha1⟩).mpr hb
  change D U (q 0) (G b) ≤ ENNReal.ofReal (SchwarzSpec.diskDistance 0 (j b)) at hdist
  rw [hq.2.2, diskDistance_zero] at hdist
  exact hdist.trans (ENNReal.ofReal_le_ofReal (hSP.trans
    ((mul_le_mul_of_nonneg_left ha' (by norm_num)).trans (le_max_right _ _))))

private theorem iterate_maps_level {d : ℕ} {f : Rat d} (h : LevelHistory f)
    {i : ℕ} (hi : i ≤ h.length) :
    MapsTo (iterateRat f (h.length - i)) (sourceLevel h) (h.level i) := by
  intro z hz
  change (f.val^[h.base + i]) ((f.val^[h.length - i]) z) ∉ h.seed
  rw [← Function.iterate_add_apply, Nat.add_assoc, Nat.add_sub_of_le hi]
  exact hz

theorem levelHistorySourceCompact : levelHistorySourceCompact_type := by
  intro d f u data c p E h
  refine ⟨(sourceKernel_geometry h).1, ?_⟩
  intro K hK hKB
  obtain ⟨L, hL, he⟩ := source_distance_bound h hK hKB
  obtain ⟨l, hl, hlevels⟩ := thicknessData data.uniform_thickness
  obtain ⟨_, b, _, hb, hbounds⟩ := data.uniform_thickness.2
  let A := Real.exp (L / l) - 1
  have hA : 0 < A := sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos hL hl))
  refine ⟨L, b * A + 1, hL, by positivity, ?_⟩
  filter_upwards [he] with n hn
  let hₙ := data.history n
  have hx := hₙ.source_mem_level
  have hU := (hlevels _ (level_mem_family data n hₙ.length)).1
  refine ⟨hn, ?_⟩
  intro i
  rintro _ ⟨z, hz, rfl⟩
  let y := iterateRat f (hₙ.length - i.val) (sourceChart data c p n z)
  let x := hₙ.mark i
  let V := hₙ.level i.val
  have hxV : x ∈ V := LevelHistory.mark_mem_level hₙ i
  obtain ⟨hh, hne, hlow⟩ := hlevels V (level_mem_family data n i.val)
  have hhol := holomorphic_restrict (iterate_holomorphic f (hₙ.length - i.val))
    hU.1 (subset_univ _)
  have hd : D V x y ≤ ENNReal.ofReal L :=
    (distance_contract (M := .sphere) (N := .sphere) hU hh hhol
      (iterate_maps_level hₙ (Nat.le_of_lt_succ i.isLt)) _ hx _ (hn z hz).1).trans (hn z hz).2
  have hy : y ∈ connectedComponentIn V x := by
    by_contra hy
    rw [show D V x y = ⊤ from distance_off_component (M := .sphere) V x y hy] at hd
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hd)
  have hδ := boundary_pos hh.1 hne hxV
  have hd0 : 0 ≤ distS x y := by
    letI := sphericalSpace
    change 0 ≤ sphericalDist x y
    rw [← sphericalSpace_dist]
    exact dist_nonneg
  have hj : 0 < 1 + distS x y / δ V x := by
    linarith [div_nonneg hd0 hδ.le]
  have hlog := (distance_bound_from_center hl hh hne hlow hxV hy).trans hd
  have hle := (ENNReal.ofReal_le_ofReal_iff hL.le).mp hlog
  have hle' := (Real.log_le_iff_le_exp hj).mp ((le_div_iff₀ hl).mpr (by simpa [mul_comm] using hle))
  have hdy : distS x y ≤ δ V x * A := by
    rw [mul_comm, ← div_le_iff₀ hδ]
    dsimp [A]
    linarith
  have hupper := ((hbounds V (level_mem_family data n i.val)).2 x hxV).2
  have hr : 0 < hₙ.radius i :=
    pos_of_mul_pos_right (hδ.trans_le hupper) hb.le
  change distS x y < (b * A + 1) * hₙ.radius i
  calc
    _ ≤ (b * hₙ.radius i) * A := hdy.trans (mul_le_mul_of_nonneg_right hupper hA.le)
    _ < _ := by nlinarith

private theorem final_chart_right_inv {d : ℕ} {f : Rat d} (h : LevelHistory f)
    {P Q : ℂ → S} {z : ℂ} (hz : z ∈ finalCoordinateDomain h P Q) :
    Q (finalCoordinateMap h P Q z) = iterateRat f h.length (P z) := by
  obtain ⟨w, hw⟩ := hz.2
  change Q (Function.invFunOn Q univ (iterateRat f h.length (P z))) = _
  change Q w = iterateRat f h.length (P z) at hw
  rw [← hw]
  exact invFunOn_apply_eq (mem_univ w)

theorem levelHistoryFinalBounded : levelHistoryFinalBounded_type := by
  intro d f u data c p E q cq pq r α h htarget
  obtain ⟨hq, _, hcq, hα, hscale, M, hM, hmargin⟩ := htarget
  let Rq := fun n => R ((data.history n).level 0) q
  obtain ⟨b, hb⟩ := Asymptotics.isBigO_iff.mp hscale.1.2
  have hR (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in freeFilter u, |Rq n| < ε := by
    obtain ⟨k, hk⟩ := data.uniform_decay ε hε
    filter_upwards [data.base_tendsto.eventually_ge_atTop k] with n hn
    simpa [Rq, LevelHistory.level, HiLevelSequenceSpec.LevelHistory.level,
      HistorySpec.historyLevel, LeveldefsSpec.levelRadius] using
      hk n (data.history n).base hn q hq
  have hr0 : Tendsto r (freeFilter u) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have hd : 0 < max b 1 := zero_lt_one.trans_le (le_max_right _ _)
    filter_upwards [hb, hR (ε / max b 1) (div_pos hε hd)] with n hn hRn
    rw [Real.dist_eq, sub_zero, ← Real.norm_eq_abs]
    exact hn.trans_lt ((mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans_lt
      (by rw [Real.norm_eq_abs, mul_comm]; exact (lt_div_iff₀ hd).mp hRn))
  refine ⟨hr0, ?_⟩
  intro K hK hKB
  obtain ⟨_, C, _, hC, he⟩ := (levelHistorySourceCompact data c p E h).2 K hK hKB
  let H := 2 * (α + C * M + 1)
  have hH : 0 < H := by dsimp [H]; positivity
  have hsmall : ∀ᶠ n in freeFilter u, r n * H ≤ 1 := by
    have hh := hr0.mul_const H
    rw [zero_mul] at hh
    exact (hh.eventually_lt_const zero_lt_one).mono fun _ hn => hn.le
  refine ⟨H, hH, ?_⟩
  filter_upwards [he, hscale.2.1, hmargin, hsmall] with n hn hr hm hsm
  let hₙ := data.history n
  let P := sourceChart data c p n
  let Q := A cq pq q (r n)
  obtain ⟨a, ha, haq⟩ := hm.2
  have ha' : ‖a‖ < α := by simpa [disk, DiskSpec.disk, dist_zero_right] using ha
  have hR0 : hₙ.radius 0 ≤ M * r n := by
    have haa : a ∈ Metric.closedBall (0 : ℂ) (4 * α) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      linarith
    change R (hₙ.level 0) (hₙ.mark 0) ≤ M * r n
    rw [← haq]
    exact (hm.1 a haa).2
  have hqda : distS q (hₙ.mark 0) ≤ r n * α := by
    rw [← haq, physicalChart_dist cq pq q hcq _ hr]
    exact (Real.arctan_le_self (mul_nonneg hr.le (norm_nonneg a))).trans
      (mul_le_mul_of_nonneg_left ha'.le hr.le)
  have hpoint (z : ℂ) (hz : z ∈ K) :
      ∃ w ∈ disk 0 H, Q w = iterateRat f hₙ.length (P z) := by
    have hsh : distS (hₙ.mark 0) (iterateRat f hₙ.length (P z)) <
        C * hₙ.radius 0 := by
      have hh := hn.2 0 (mem_image_of_mem _ hz)
      simpa [Function.comp_apply, DiskSpec.sphericalDisk] using hh
    have hd := sphericalDist_triangle q (hₙ.mark 0) (iterateRat f hₙ.length (P z))
    have hh := mul_le_mul_of_nonneg_left hR0 hC.le
    have hh' : distS q (iterateRat f hₙ.length (P z)) < r n * H / 2 := by
      calc
        _ ≤ _ := hd
        _ < r n * α + C * (M * r n) := add_lt_add_of_le_of_lt hqda (hsh.trans_le hh)
        _ < _ := by dsimp [H]; nlinarith
    obtain ⟨w, hw, hnorm⟩ := physical_near_center hcq hr hH hsm hh'
    exact ⟨w, by simpa [disk, DiskSpec.disk, dist_zero_right] using hnorm, hw⟩
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, hw⟩ := hpoint z hz
    exact ⟨(hn.1 z hz).1, ⟨w, hw⟩⟩
  · intro z hz
    obtain ⟨w, hw, heq⟩ := hpoint z hz
    change Function.invFunOn Q univ (iterateRat f hₙ.length (P z)) ∈ _
    rw [← heq, (physicalChart_injective cq pq q _ hr).injOn.leftInvOn_invFunOn (mem_univ w)]
    exact hw

private theorem excludes_hausdorff_limit {u : FreeUltrafilter} {G : ℕ → Set S}
    {T : Set S} {z : ℂ} {V : Set ℂ} (hV : V ∈ 𝓝 z)
    (hG : TendstoSphericalHausdorff (freeFilter u) G T)
    (he : ∀ᶠ n in freeFilter u, V ⊆ planeComplement (G n)) :
    z ∈ planeComplement T := by
  haveI : (freeFilter u).NeBot := u.val.neBot
  letI := sphericalSpace
  have hv := finite_openEmbedding.isOpenMap.image_mem_nhds hV
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hv
  intro hz
  obtain ⟨n, hn, hnear⟩ := (he.and (hG ε hε)).exists
  obtain ⟨a, ha, hza⟩ := hnear.2 _ hz
  have ham : a ∈ Metric.ball (sphereFinite z) ε := by
    rw [Metric.mem_ball, dist_comm, sphericalSpace_dist]
    exact hza
  obtain ⟨w, hw, rfl⟩ := hsub ham
  exact (hn hw) ha

theorem levelHistoryFinalLands : levelHistoryFinalLands_type := by
  intro d f u data c p E q cq pq r α T F h htarget hT hlim hconv hnon hlanding
  haveI : (freeFilter u).NeBot := u.val.neBot
  have hz := (sourceKernel_geometry h).1
  have hB := (sourceKernel_geometry h).2.1
  have h0 : (0 : ℂ) ∈ pointedKernel E := mem_connectedComponentIn hz
  let G := fun n => scaledComplement cq pq q (r n) ((data.history n).level 0)
  have hcoord (n : ℕ) :
      MapsTo (finalCoordinateMap (data.history n) (sourceChart data c p n) (A cq pq q (r n)))
        (finalCoordinateDomain (data.history n) (sourceChart data c p n) (A cq pq q (r n)))
        (planeComplement (G n)) := by
    intro z hz
    rw [← scaledDomain_eq_planeComplement]
    change A cq pq q (r n)
      (finalCoordinateMap (data.history n) (sourceChart data c p n) (A cq pq q (r n)) z) ∈
        (data.history n).level 0
    rw [final_chart_right_inv _ hz]
    simpa using iterate_maps_level (data.history n) (i := 0) (Nat.zero_le _) hz.1
  have hF : MapsTo F (pointedKernel E) (planeComplement T) := by
    intro z hz
    obtain ⟨V, hV, he⟩ := localCoverage hconv hnon hz (univ_mem : (univ : Set ℂ) ∈ 𝓝 z)
    apply excludes_hausdorff_limit hV hlim
    filter_upwards [he] with n hn w hw
    obtain ⟨a, ha, rfl⟩ := hn hw
    exact hcoord n ha.1
  obtain ⟨_, _, _, hα, _, M, hM, hm⟩ := htarget
  have hdisc : ∀ᶠ n in freeFilter u, disk 0 α ⊆ planeComplement (G n) := by
    filter_upwards [hm] with n hn z hz
    rw [← scaledDomain_eq_planeComplement]
    have hz' : ‖z‖ < α := by simpa [disk, DiskSpec.disk, dist_zero_right] using hz
    exact (hn.1 z (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)).1
  have hD : disk 0 α ⊆ planeComplement T := by
    intro z hz
    exact excludes_hausdorff_limit (Metric.isOpen_ball.mem_nhds hz) hlim hdisc
  have hFC : ContinuousOn F (pointedKernel E) :=
    holContinuous (M := .plane) (N := .plane) (holomorphicLimit hconv)
  have hP : IsPreconnected (F '' pointedKernel E ∪ disk 0 α) :=
    IsPreconnected.union' ⟨F 0, mem_image_of_mem _ h0, hlanding⟩
      (hB.2.2.image F hFC) (convex_ball (0 : ℂ) α).isPreconnected
  have hh := hP.subset_connectedComponentIn
    (mem_union_right _ (Metric.mem_ball_self (x := (0 : ℂ)) hα))
    (union_subset (mapsTo_iff_image_subset.mp hF) hD)
  exact fun z hz => hh (mem_union_left _ (mem_image_of_mem _ hz))

end YeChenII
