import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Branching.Obstacles
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.IsolationDefs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseRepelling
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.GeomDistortion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Limits
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.Cardinality
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch11.Montel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Set Filter Function
open scoped Topology

set_option linter.style.haveILetI false

namespace YeChenII

noncomputable section

open ObstaclesSpec (AnalyticDisk PeriodicOmission SegmentObstacles criticalValues nearbyPrefixes)
open D12Complex (SphereCoordinate sphereCoordinate)
open private cycle_eq_forwardOrbit from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseRepelling
open private cycle_is_finite orbit_step from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.LocalAttract
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private physicalChart_injective physicalChart_holomorphic sphericalDist_triangle
  sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric

theorem periodicOmission : ObstaclesSpec.periodicOmission_type := by
  classical
  intro d f hd x
  have hj : (univ ∩ DynSpec.juliaSet f).Nonempty := by
    simpa only [univ_inter] using juliaSet_nonempty f hd
  obtain ⟨C, hC, hcard⟩ :=
    (repellingCycles_infinite f hd isOpen_univ hj {x}).exists_subset_card_eq 3
  let E : Set S := ⋃ c ∈ C, c.val
  have hEf : E.Finite := C.finite_toSet.biUnion fun c _ => cycle_is_finite c
  have hcycle (c : Cycle f) : c.property.choose ∈ c.val := by
    have aux (a : S) (e : c.val = DynSpec.forwardOrbit f a) : a ∈ c.val :=
      e.symm ▸ (show a ∈ DynSpec.forwardOrbit f a from ⟨0, rfl⟩)
    exact aux _ c.property.choose_spec.choose_spec.2
  have hinj : InjOn (fun c : CyclesSpec.Cycle f => c.property.choose) (↑C : Set (CyclesSpec.Cycle f)) := by
    intro b _ c _ hbc
    apply Subtype.ext
    change b.property.choose = c.property.choose at hbc
    exact (cycle_eq_forwardOrbit (hcycle b)).trans
      ((congrArg (forwardOrbit f) hbc).trans (cycle_eq_forwardOrbit (hcycle c)).symm)
  have hsub : (fun c : CyclesSpec.Cycle f => c.property.choose) '' (↑C : Set (CyclesSpec.Cycle f)) ⊆ E := by
    rintro _ ⟨c, hc, rfl⟩
    exact mem_iUnion₂.mpr ⟨c, hc, hcycle c⟩
  have hthree : 3 ≤ E.ncard := by
    calc
      3 = (↑C : Set (CyclesSpec.Cycle f)).ncard := by simpa using hcard.symm
      _ = ((fun c : CyclesSpec.Cycle f => c.property.choose) '' (↑C : Set (CyclesSpec.Cycle f))).ncard :=
        hinj.ncard_image.symm
      _ ≤ E.ncard := ncard_le_ncard hsub hEf
  refine ⟨E, ⟨C, rfl, hthree⟩, hEf, ?_, ?_⟩
  · intro hxE
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hxE
    exact Set.disjoint_left.mp ((hC hc).2.2 x (Finset.mem_singleton_self x))
      hxc ⟨0, rfl⟩
  · intro z hz
    obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨c, hc, orbit_step c.property.choose_spec.choose_spec.2 hzc 1⟩

/-- Shrinking charts over a bounded planar disk eventually miss a fixed finite
set that avoids the limiting center. -/
private theorem chart_avoids_finite {ι : Type} {l : Filter ι}
    {c : ι → SphereCoordinate} {phase : ι → UnitPhase} {y : ι → S}
    {s : ι → ℝ} {x : S} {D : Set ℂ} {E : Set S} {L : ℝ}
    (hcharts : ∀ᶠ a in l, y a ∈ (sphereCoordinate (c a)).source ∧ 0 < s a)
    (hy : Tendsto y l (𝓝 x)) (hs : Tendsto s l (𝓝 0))
    (hD : ∀ z ∈ D, ‖z‖ ≤ L) (hL : 0 < L) (hf : E.Finite) (hx : x ∉ E) :
    ∀ᶠ a in l, Disjoint (A (c a) (phase a) (y a) (s a) '' D) E := by
  letI := sphericalSpace
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hf.isClosed.isOpen_compl x hx
  have hnear := hy.eventually (Metric.ball_mem_nhds x (half_pos hε))
  have hsmall := hs.eventually_lt_const (show (0 : ℝ) < ε / (2 * L) by positivity)
  filter_upwards [hcharts, hnear, hsmall] with a ha hya hsa
  apply Set.disjoint_left.mpr
  rintro p ⟨z, hz, rfl⟩
  apply hball
  rw [sphericalSpace_dist] at hya
  rw [Metric.mem_ball, sphericalSpace_dist]
  change DiskSpec.sphericalDist (A (c a) (phase a) (y a) (s a) z) x < ε
  change DiskSpec.sphericalDist (y a) x < ε / 2 at hya
  rw [sphericalDist_comm (A (c a) (phase a) (y a) (s a) z) x]
  have hrad := physicalChart_dist (c a) (phase a) (y a) ha.1 (s a) ha.2 z
  have hsL : s a * L < ε / 2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 2 * L)).mp hsa
    linarith
  have hzL := mul_le_mul_of_nonneg_left (hD z hz) ha.2.le
  have hatan := Real.arctan_le_self (mul_nonneg ha.2.le (norm_nonneg z))
  linarith [sphericalDist_triangle x (y a) (A (c a) (phase a) (y a) (s a) z),
    sphericalDist_comm x (y a)]

/-- All times at most one period are covered by the two families of
physical images, using the return equation on the obstacle disk. -/
private theorem disjoint_iterates_of_return {f : S → S} {P : ℂ → S}
    {M : ℂ → ℂ} {B D : Set ℂ} {i j h : ℕ}
    (_hh : 0 < h) (hi : i ≤ h) (hj : j < h)
    (hreturn : EqOn (physicalPrefix f P h) (P ∘ M) B)
    (hfirst : ∀ k < h, Disjoint (physicalPrefix f P k '' B) (P '' D))
    (hsecond : ∀ k < h, Disjoint (physicalPrefix f P k '' (M '' B)) (P '' D)) :
    Disjoint ((f^[i]) '' (physicalPrefix f P j '' B)) (P '' D) := by
  apply Set.disjoint_left.mpr
  rintro p ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hp
  change (f^[i]) ((f^[j]) (P z)) ∈ P '' D at hp
  rw [← iterate_add_apply] at hp
  by_cases hij : i + j < h
  · exact Set.disjoint_left.mp (hfirst (i+j) hij) ⟨z, hz, rfl⟩ hp
  · let k := i + j - h
    have hk : k < h := by dsimp [k]; omega
    have heq : k + h = i + j := by dsimp [k]; omega
    rw [← heq, iterate_add_apply] at hp
    have hreturn_hz : (f^[h]) (P z) = P (M z) := hreturn hz
    rw [hreturn_hz] at hp
    exact Set.disjoint_left.mp (hsecond k hk) ⟨M z, ⟨z, hz, rfl⟩, rfl⟩ hp

open private componentwiseNonconstant_of_injOn inverse_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private iterate_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private iterate_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseRepelling

private theorem iterate_criticalValues_countable {d : ℕ} (f : Rat d) (i : ℕ) :
    (criticalValues (f.val^[i])).Countable :=
  (Germs.discrete_critical (M := .sphere) (N := .sphere)
    (iterate_holomorphic f i) (iterate_componentwiseNonconstant f i)).2.image _

private theorem holomorphic_continuousOn {U : Set ℂ} {g : ℂ → ℂ}
    (h : HolomorphicOn U g) : ContinuousOn g U :=
  fun z hz => (h.2 z hz).continuousAt.continuousWithinAt

private theorem univalent_open_image {U V : Set ℂ} {g : ℂ → ℂ}
    (hg : UnivalentOn U g) (hV : IsOpen V) (hsub : V ⊆ U) :
    IsOpen (g '' V) :=
  Germs.open_image (M := .plane) (N := .plane) hg.1
    (componentwiseNonconstant_of_injOn (M := .plane) (N := .plane) hg.1.1 hg.2)
    hV hsub

private theorem frontier_image_of_compact_closure {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space Y] {V : Set X} {g : X → Y}
    (hV : IsOpen V) (himage : IsOpen (g '' V)) (hcompact : IsCompact (closure V))
    (hcont : ContinuousOn g (closure V)) (hinj : InjOn g (closure V)) :
    frontier (g '' V) = g '' frontier V := by
  have hc : closure (g '' V) = g '' closure V := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono subset_closure) (hcompact.image_of_continuousOn hcont).isClosed
    · exact hcont.image_closure
  rw [frontier, frontier, himage.interior_eq, hV.interior_eq, hc]
  exact (hinj.image_sdiff_subset subset_closure).symm

set_option maxHeartbeats 800000 in
/-- A compact segment can be surrounded by an analytic disk in any open
neighborhood, with the boundary avoiding a prescribed countable set. -/
private theorem analytic_disk_avoids_countable (w : ℂ) {U Q : Set ℂ}
    (hU : IsOpen U) (hw : segment ℝ (0 : ℂ) w ⊆ U) (hQ : Q.Countable) :
    ∃ D : Set ℂ, segment ℝ (0 : ℂ) w ⊆ D ∧ D ⊆ U ∧
      AnalyticDisk D ∧ Bornology.IsBounded D ∧ Disjoint (frontier D) Q := by
  let K := segment ℝ (0 : ℂ) w
  have hK : IsCompact K := by
    rw [show K = segment ℝ (0 : ℂ) w from rfl, segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hzK : (0 : ℂ) ∈ K := left_mem_segment ℝ _ _
  obtain ⟨t, ht, htU⟩ := hK.exists_thickening_subset_open hU hw
  let Ω := Metric.thickening t K
  have hKΩ : K ⊆ Ω := Metric.self_subset_thickening ht _
  have hΩ : IsOpen Ω := Metric.isOpen_thickening
  have hconv : Convex ℝ Ω := (convex_segment (0 : ℂ) w).thickening t
  have hbΩ : Bornology.IsBounded Ω := hK.isBounded.thickening
  have hΩne : Ω ≠ univ := fun h => NormedSpace.unbounded_univ ℝ ℂ (h ▸ hbΩ)
  letI : ContractibleSpace Ω := hconv.contractibleSpace ⟨0, hKΩ hzK⟩
  obtain ⟨F, G, hpair, _, _, _, _⟩ :=
    normalized_riemann_pair Ω ⟨⟨0, hKΩ hzK⟩, hΩ, hconv.isPreconnected⟩
      (show SimplyConnectedSpace Ω from inferInstance) hΩne 0 (hKΩ hzK)
  have hGinj : InjOn G unitDisk := hpair.2.2.2.2.2.injOn
  have hGu : UnivalentOn unitDisk G := ⟨hpair.2.1, hGinj⟩
  have hFK : IsCompact (F '' K) :=
    hK.image_of_continuousOn ((holomorphic_continuousOn hpair.1).mono hKΩ)
  obtain ⟨q, hq, hqmax⟩ := hFK.exists_isMaxOn ⟨F 0, mem_image_of_mem F hzK⟩
    continuous_norm.continuousOn
  have hq1 : ‖q‖ < 1 := by
    obtain ⟨z, hz, rfl⟩ := hq
    have hv := hpair.2.2.1 (hKΩ hz)
    change dist (F z) 0 < 1 at hv
    simpa only [dist_zero_right] using hv
  have hbad : ((fun z : ℂ => ‖z‖) '' (unitDisk ∩ G ⁻¹' Q)).Countable :=
    ((show MapsTo G (unitDisk ∩ G ⁻¹' Q) Q from fun _ hz => hz.2).countable_of_injOn
      (hGinj.mono inter_subset_left) hQ).image _
  obtain ⟨r, hr, hrQ⟩ :=
    (hbad.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hq1)
  have hr0 : 0 < r := (norm_nonneg q).trans_lt hr.1
  have hball : Metric.ball (0 : ℂ) r ⊆ unitDisk := Metric.ball_subset_ball hr.2.le
  have hcl : closure (Metric.ball (0 : ℂ) r) ⊆ unitDisk := by
    rw [closure_ball _ hr0.ne']
    exact Metric.closedBall_subset_ball hr.2
  let D := G '' Metric.ball 0 r
  have hd : IsOpen D := univalent_open_image hGu Metric.isOpen_ball hball
  have hcompact : IsCompact (closure (Metric.ball (0 : ℂ) r)) :=
    (isCompact_closedBall 0 r).of_isClosed_subset isClosed_closure
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall)
  have hDfront : frontier D = G '' Metric.sphere 0 r := by
    rw [← frontier_ball _ hr0.ne']
    exact frontier_image_of_compact_closure Metric.isOpen_ball hd hcompact
      ((holomorphic_continuousOn hpair.2.1).mono hcl) (hGinj.mono hcl)
  have hDΩ : D ⊆ Ω := by
    rintro _ ⟨z, hz, rfl⟩
    exact hpair.2.2.2.1 (hball hz)
  refine ⟨D, ?_, hDΩ.trans htU, ?_, hbΩ.subset hDΩ, ?_⟩
  · intro z hz
    refine ⟨F z, ?_, hpair.2.2.2.2.1 (hKΩ hz)⟩
    rw [Metric.mem_ball, dist_zero_right]
    exact (hqmax (mem_image_of_mem F hz)).trans_lt hr.1
  · let g := fun z : ℂ => G ((r : ℂ) * z)
    have hn (z : ℂ) : ‖(r : ℂ) * z‖ = r * ‖z‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    have hrescale : (fun z : ℂ => (r : ℂ) * z) '' unitDisk = Metric.ball 0 r := by
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [Metric.mem_ball, dist_zero_right, hn]
        have hv' : ‖v‖ < 1 := by
          change dist v 0 < 1 at hv
          simpa only [dist_zero_right] using hv
        nlinarith only [hr0, hv']
      · intro hz
        let v := z / (r : ℂ)
        have he : (r : ℂ) * v = z := by dsimp [v]; exact mul_div_cancel₀ z (by exact_mod_cast hr0.ne')
        refine ⟨v, ?_, he⟩
        rw [← he, Metric.mem_ball, dist_zero_right, hn] at hz
        change dist v 0 < 1
        simpa only [dist_zero_right] using
          (lt_of_mul_lt_mul_left (by simpa only [mul_one] using hz : r * ‖v‖ < r * 1) hr0.le)
    have hsphere : (fun z : ℂ => (r : ℂ) * z) '' unitCircle = Metric.sphere 0 r := by
      change _ '' frontier (Metric.ball (0 : ℂ) 1) = _
      rw [frontier_ball _ one_ne_zero]
      ext z
      constructor
      · rintro ⟨v, hv, rfl⟩
        simp only [Metric.mem_sphere, dist_zero_right] at hv ⊢
        rw [hn, hv, mul_one]
      · intro hz
        let v := z / (r : ℂ)
        have he : (r : ℂ) * v = z := by dsimp [v]; exact mul_div_cancel₀ z (by exact_mod_cast hr0.ne')
        refine ⟨v, ?_, he⟩
        rw [← he, Metric.mem_sphere, dist_zero_right, hn] at hz
        rw [Metric.mem_sphere, dist_zero_right]
        exact mul_left_cancel₀ hr0.ne' (hz.trans (mul_one r).symm)
    refine ⟨g, 1 / r, (lt_div_iff₀ hr0).mpr (by simpa using hr.2), ?_, ?_, ?_⟩
    · have hmap : MapsTo (fun z : ℂ => (r : ℂ) * z) (disk 0 (1/r)) unitDisk := by
        intro z hz
        change dist z 0 < 1/r at hz
        change dist ((r : ℂ) * z) 0 < 1
        rw [dist_zero_right, hn]
        rw [dist_zero_right, lt_div_iff₀ hr0, mul_comm] at hz
        exact hz
      refine ⟨⟨Metric.isOpen_ball, fun z hz => ?_⟩, fun x hx y hy he => ?_⟩
      · exact (hpair.2.1.2 _ (hmap hz)).comp z (differentiableAt_id.const_mul (r : ℂ))
      · exact mul_left_cancel₀ (by exact_mod_cast hr0.ne')
          (hGinj (hmap hx) (hmap hy) he)
    · exact (congrArg (fun T : Set ℂ => G '' T) hrescale.symm).trans
        (image_image G (fun z : ℂ => (r : ℂ) * z) _)
    · exact hDfront.trans ((congrArg (fun T : Set ℂ => G '' T) hsphere.symm).trans
        (image_image G (fun z : ℂ => (r : ℂ) * z) _))
  · rw [hDfront]
    apply Set.disjoint_left.mpr
    rintro z ⟨v, hv, rfl⟩ hvQ
    apply hrQ
    refine ⟨v, ⟨?_, hvQ⟩, ?_⟩
    · have hv' : ‖v‖ = r := by simpa only [Metric.mem_sphere, dist_zero_right] using hv
      change dist v 0 < 1
      simpa only [dist_zero_right, hv'] using hr.2
    · simpa only [Metric.mem_sphere, dist_zero_right] using hv

/-- On the scale of the chart, disjoint spherical disks of comparable size
give a finite bound independent of that scale. -/
private theorem scaled_packing {J : Finset ℕ} {U : ℕ → Set S}
    {p : ℕ → S} {y : S} {s L b : ℝ}
    (hs : 0 < s) (hL : 0 ≤ L) (hb : 0 < b)
    (hsmall : (L + b / 2) * s ≤ Real.pi / 2)
    (hcenters : ∀ j ∈ J, sphericalDist y (p j) < L * s)
    (hballs : ∀ j ∈ J, sphericalDisk (p j) (b * s) ⊆ U j)
    (hdisj : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (U j) (U k)) :
    (J.card : ℝ) ≤ Real.pi ^ 2 / 4 * ((L + b / 2) / (b / 2)) ^ 2 := by
  classical
  letI := sphericalSpace
  have hsep (j : ℕ) (hj : j ∈ J) (k : ℕ) (hk : k ∈ J) (hne : j ≠ k) :
      b * s ≤ sphericalDist (p j) (p k) := by
    by_contra! hd
    have hjk := hballs j hj hd
    have hkk : p k ∈ sphericalDisk (p k) (b * s) := by
      change sphericalDist (p k) (p k) < _
      rw [← sphericalSpace_dist, dist_self]
      positivity
    exact Set.disjoint_left.mp (hdisj j hj k hk hne) hjk (hballs k hk hkk)
  have hinj : InjOn p (J : Set ℕ) := by
    intro j hj k hk h
    by_contra hne
    have hs' := hsep j hj k hk hne
    rw [h, ← sphericalSpace_dist, dist_self] at hs'
    exact (not_le_of_gt (mul_pos hb hs)) hs'
  have hcard : (J.image p).card = J.card := Finset.card_image_of_injOn hinj
  have hp := sphericalPacking y (L * s) ((b / 2) * s) (J.image p)
    (mul_pos (by positivity) hs) (mul_nonneg hL hs.le)
    (by linarith only [hsmall, show (L+b/2)*s = L*s + (b/2)*s by ring])
    (by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hq
      exact hcenters j hj) ?_
  · rw [hcard] at hp
    convert hp using 3
    field_simp
  · intro v hv w hw hne
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hw
    have hjk : j ≠ k := fun h => hne (congrArg p h)
    calc
      2 * (b / 2 * s) = b * s := by ring
      _ ≤ sphericalDist (p j) (p k) := hsep j hj k hk hjk

/-- Select the boundary after the prefix limits and the larger obstacle disk
are known. The exceptional values from every index form a single countable
set in plane coordinates. -/
private theorem disk_from_prefix_limits {ι : Type} [Countable ι]
    {l : Filter ι} {d : ι → ℕ} (f : ∀ a, Rat (d a)) (h : ι → ℕ) (P : ι → ℂ → S)
    (w : ℂ) {ρ R : ℝ} (hρR : ρ < R)
    {N : ℕ} (idx : ι → Fin N → ℕ) (G : Fin N → ℂ → ℂ)
    (b : ℂ) {r r' : ℝ} (_hr : 0 < r) (hrr : r < r')
    (hB' : Metric.closedBall b r' ⊆ disk 0 ρ)
    (hG : ∀ j, UnivalentOn (disk 0 ρ) (G j) ∧
      Disjoint (G j '' Metric.closedBall b r') (segment ℝ (0 : ℂ) w))
    (hP : ∀ᶠ a in l, Continuous (P a) ∧ Injective (P a) ∧ IsOpenMap (P a))
    (hh : ∀ᶠ a in l, 0 < h a)
    (hreturn : ∀ᶠ a in l, ChartReturnOn (f a).val (h a) (P a)
      (chartPrefix (f a).val (P a) univ (h a)) univ (disk 0 R))
    (hid : ChartIdentityLimit l (fun a => (f a).val) h P (fun _ => univ) (disk 0 R))
    (hidx : ∀ᶠ a in l, range (idx a) = nearbyPrefixes (f a).val (h a) (P a) ρ w)
    (hlim : ∀ j, LimitSpec.TendstoLocallyUniformlyOn l dist
      (fun a => chartPrefixDomain (f a).val (P a) univ (idx a j))
      (fun a => chartPrefix (f a).val (P a) univ (idx a j)) (disk 0 ρ) (G j)) :
    ∃ D : Set ℂ, segment ℝ (0 : ℂ) w ⊆ D ∧ AnalyticDisk D ∧ Bornology.IsBounded D ∧
      ∀ᶠ a in l,
        (∀ i, 1 ≤ i → i ≤ h a →
          Disjoint (frontier (P a '' D)) (criticalValues ((f a).val^[i]))) ∧
        ∀ j < h a,
          Disjoint (physicalPrefix (f a).val (P a) j '' Metric.closedBall b r) (P a '' D) ∧
          Disjoint (physicalPrefix (f a).val (P a) j ''
            (chartPrefix (f a).val (P a) univ (h a) '' Metric.closedBall b r)) (P a '' D) ∧
          ∀ i ≤ h a,
            Disjoint ((f a).val^[i] '' (physicalPrefix (f a).val (P a) j ''
              Metric.closedBall b r)) (P a '' D) := by
  let K := segment ℝ (0 : ℂ) w
  let B := Metric.closedBall b r
  let B' := Metric.closedBall b r'
  let E := ⋃ j, G j '' B'
  let M := fun a => chartPrefix (f a).val (P a) univ (h a)
  have hK : IsCompact K := by
    rw [show K = segment ℝ (0 : ℂ) w from rfl, segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hE : IsClosed E := (isCompact_iUnion fun j =>
    (isCompact_closedBall b r').image_of_continuousOn
      ((holomorphic_continuousOn (hG j).1.1).mono hB')).isClosed
  have hKE : Disjoint K E := by
    apply Set.disjoint_left.mpr
    intro z hz he
    obtain ⟨j, hj⟩ := mem_iUnion.mp he
    exact Set.disjoint_left.mp (hG j).2 hj hz
  obtain ⟨ε, hε, hsep⟩ := hKE.exists_thickenings hK hE
  let η := min ε 1
  have hη : 0 < η := lt_min hε zero_lt_one
  let U := Metric.thickening η K
  classical
  let Q := ⋃ (a : ι), ⋃ i : ℕ, if Injective (P a) then
    P a ⁻¹' criticalValues ((f a).val^[i]) else ∅
  have hQ : Q.Countable := by
    apply countable_iUnion
    intro a
    apply countable_iUnion
    intro i
    split
    next hp => exact (iterate_criticalValues_countable (f a) i).preimage hp
    next => exact countable_empty
  obtain ⟨D, hKD, hDU, hD, hDb, hDQ⟩ := analytic_disk_avoids_countable w
    Metric.isOpen_thickening (Metric.self_subset_thickening hη K) hQ
  have hDopen : IsOpen D := by
    obtain ⟨g, v, hv, hg, rfl, _⟩ := hD
    exact univalent_open_image hg Metric.isOpen_ball (Metric.ball_subset_ball hv.le)
  have hDR : D ⊆ {z | Metric.infDist z K ≤ 1} := by
    intro z hz
    obtain ⟨x, hx, hdist⟩ := Metric.mem_thickening_iff.mp (hDU hz)
    exact ((Metric.infDist_le_dist_of_mem hx).trans hdist.le).trans (min_le_right _ _)
  have hsub : B ⊆ disk 0 R :=
    ((Metric.closedBall_subset_closedBall hrr.le).trans hB').trans
      (Metric.ball_subset_ball hρR.le)
  have hM : ∀ᶠ a in l, MapsTo (M a) B B' := by
    filter_upwards [hid.2 B (isCompact_closedBall b r) hsub (r' - r) (sub_pos.mpr hrr)]
      with a ha z hz
    change dist (M a z) b ≤ r'
    have hclose : dist (M a z) z < r' - r := ha z hz
    have hz' : dist z b ≤ r := hz
    linarith [dist_triangle (M a z) z b]
  have hnear : ∀ᶠ a in l, ∀ j, ∀ z ∈ B',
      chartPrefix (f a).val (P a) univ (idx a j) z ∈ Metric.thickening ε E :=
    eventually_all.mpr fun j =>
      ((hlim j).2 B' (isCompact_closedBall b r') hB' ε hε).mono fun a ha z hz =>
        Metric.mem_thickening_iff.mpr ⟨G j z, mem_iUnion.mpr
          ⟨j, mem_image_of_mem _ hz⟩, ha z hz⟩
  refine ⟨D, hKD, hD, hDb, ?_⟩
  filter_upwards [hP, hh, hreturn, hidx, hM, hnear] with a ha hah har haidx ham has
  have hfront : frontier (P a '' D) = P a '' frontier D :=
    frontier_image_of_compact_closure hDopen (ha.2.2 D hDopen)
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hDb.closure)
      ha.1.continuousOn ha.2.1.injOn
  have hno (j : ℕ) (hj : j < h a) :
      Disjoint (physicalPrefix (f a).val (P a) j '' B') (P a '' D) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ ⟨v, hv, heq⟩
    have hgood : j ∈ nearbyPrefixes (f a).val (h a) (P a) ρ w := by
      refine ⟨hj, Set.not_disjoint_iff.mpr ⟨_, ⟨z, ?_, rfl⟩, v, hDR hv, heq⟩⟩
      exact Metric.ball_subset_closedBall (hB' hz)
    obtain ⟨k, hk⟩ := (show j ∈ range (idx a) by rwa [haidx])
    have hcoord := has k z hz
    rw [hk] at hcoord
    have hvcoord : chartPrefix (f a).val (P a) univ j z = v := by
      change Function.invFunOn (P a) univ (physicalPrefix (f a).val (P a) j z) = v
      rw [← heq]
      exact ha.2.1.injOn.leftInvOn_invFunOn (mem_univ v)
    exact Set.disjoint_left.mp hsep
      (Metric.thickening_mono (min_le_left _ _) _ (hDU hv)) (hvcoord ▸ hcoord)
  have hbsub : B ⊆ B' := Metric.closedBall_subset_closedBall hrr.le
  have hf : ∀ j < h a, Disjoint (physicalPrefix (f a).val (P a) j '' B) (P a '' D) :=
    fun j hj => (hno j hj).mono_left (image_mono hbsub)
  have hg : ∀ j < h a,
      Disjoint (physicalPrefix (f a).val (P a) j '' (M a '' B)) (P a '' D) :=
    fun j hj => (hno j hj).mono_left (image_mono (show M a '' B ⊆ B' from image_subset_iff.mpr ham))
  refine ⟨?_, fun j hj => ⟨hf j hj, hg j hj, ?_⟩⟩
  · intro i _ _
    rw [hfront]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩ hzcrit
    apply Set.disjoint_left.mp hDQ hz
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨i, by simpa [ha.2.1] using hzcrit⟩⟩
  · intro i hi
    exact disjoint_iterates_of_return hah hi hj (har.2.2.mono hsub) hf hg

private theorem segment_interior_empty (w : ℂ) :
    interior (segment ℝ (0 : ℂ) w) = ∅ := by
  let L := Submodule.span ℝ ({w} : Set ℂ)
  have hsub : segment ℝ (0 : ℂ) w ⊆ L :=
    L.convex.segment_subset (Submodule.zero_mem L) (Submodule.subset_span (by simp))
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro z hz
  have ht : L = ⊤ := L.eq_top_of_nonempty_interior' ⟨z, interior_mono hsub hz⟩
  by_cases hw : w = 0
  · rw [show L = ⊥ by simp [L, hw]] at ht
    exact bot_ne_top ht
  · have hdim : Module.finrank ℝ L = 1 := finrank_span_singleton hw
    rw [ht, finrank_top, Complex.finrank_real_complex] at hdim
    omega

private theorem obstacle_disk_of_limits {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ)
    {N : ℕ} (G : Fin N → ℂ → ℂ) (hG : ∀ j, UnivalentOn (disk 0 ρ) (G j)) :
    ∃ (b : ℂ) (r r' : ℝ), 0 < r ∧ r < r' ∧ (0 : ℂ) ∉ Metric.closedBall b r' ∧
      Metric.closedBall b r' ⊆ disk 0 ρ ∧
      ∀ j, Disjoint (G j '' Metric.closedBall b r') (segment ℝ (0 : ℂ) w) := by
  classical
  let K := segment ℝ (0 : ℂ) w
  have hK : IsClosed K := by
    have hc : IsCompact K := by
      rw [show K = segment ℝ (0 : ℂ) w from rfl, segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    exact hc.isClosed
  let V := disk (0 : ℂ) ρ \ {0}
  have hV : IsOpen V := Metric.isOpen_ball.sdiff isClosed_singleton
  have hVne : V.Nonempty := by
    refine ⟨(↑(ρ / 2) : ℂ), ?_, ?_⟩
    · change dist (↑(ρ / 2) : ℂ) 0 < ρ
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hρ)]
      exact half_lt_self hρ
    · simpa only [mem_singleton_iff, Complex.ofReal_eq_zero] using (half_pos hρ).ne'
  have hsel (I : Finset (Fin N)) : ∃ O : Set ℂ, IsOpen O ∧ O.Nonempty ∧ O ⊆ V ∧
      ∀ j ∈ I, MapsTo (G j) O Kᶜ := by
    induction I using Finset.induction_on with
    | empty => exact ⟨V, hV, hVne, Subset.rfl, by simp⟩
    | insert j I _ ih =>
      obtain ⟨O, ho, hone, hOV, hOI⟩ := ih
      have hs : O ⊆ disk 0 ρ := hOV.trans sdiff_subset
      have hGo : IsOpen (G j '' O) := univalent_open_image (hG j) ho hs
      have hGn := hone.image (G j)
      have hnot : ¬ G j '' O ⊆ K := by
        intro hh
        have sub := interior_maximal hh hGo
        rw [show interior K = ∅ from segment_interior_empty w] at sub
        exact hGn.ne_empty (subset_empty_iff.mp sub)
      obtain ⟨v, ⟨z, hz, rfl⟩, hv⟩ := not_subset.mp hnot
      let O' := O ∩ G j ⁻¹' Kᶜ
      have ho' : IsOpen O' :=
        ((holomorphic_continuousOn (hG j).1).mono hs).isOpen_inter_preimage ho hK.isOpen_compl
      refine ⟨O', ho', ⟨z, hz, hv⟩, inter_subset_left.trans hOV, ?_⟩
      intro k hk x hx
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hx.2
      · exact hOI k hk hx.1
  obtain ⟨O, ho, ⟨b, hb⟩, hOV, hOI⟩ := hsel Finset.univ
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho b hb
  have hB : Metric.closedBall b (ε / 2) ⊆ O :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  refine ⟨b, ε / 4, ε / 2, by positivity, by linarith, ?_, hB.trans (hOV.trans sdiff_subset), ?_⟩
  · intro h
    exact (hOV (hB h)).2 (mem_singleton 0)
  · intro j
    apply Set.disjoint_left.mpr
    rintro _ ⟨z, hz, rfl⟩
    exact hOI j (Finset.mem_univ j) (hB hz)

private theorem nearby_prefixes_finite (f : S → S) (h : ℕ) (P : ℂ → S)
    (ρ : ℝ) (w : ℂ) : (nearbyPrefixes f h P ρ w).Finite :=
  (finite_Iio h).subset fun _ hj => hj.1

private theorem enumerate_eventually_finite {ι : Type} (u : Ultrafilter ι)
    (J : ι → Set ℕ) (hf : ∀ a, (J a).Finite) {C : ℕ}
    (hC : ∀ᶠ a in u.toFilter, (J a).ncard ≤ C) :
    ∃ (k : ℕ) (idx : ι → Fin k → ℕ), ∀ᶠ a in u.toFilter,
      Injective (idx a) ∧ range (idx a) = J a := by
  classical
  obtain ⟨k, hk⟩ := finiteLabelSelection u
    (fun a (k : Fin (C+1)) => (J a).ncard = k.val)
    (hC.mono fun a ha => ⟨⟨(J a).ncard, by omega⟩, rfl⟩)
  have hex (a : ι) (ha : (J a).ncard = k.val) : ∃ g : Fin k.val → ℕ,
      Injective g ∧ range g = J a := by
    letI : Fintype (J a) := (hf a).fintype
    let e : J a ≃ Fin k.val := Fintype.equivFinOfCardEq (by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ha])
    refine ⟨Subtype.val ∘ e.symm, Subtype.val_injective.comp e.symm.injective, ?_⟩
    rw [range_comp, e.symm.range_eq_univ, image_univ, Subtype.range_coe]
  let idx := fun a => if ha : (J a).ncard = k.val then (hex a ha).choose else fun _ => 0
  refine ⟨k.val, idx, hk.mono fun a ha => ?_⟩
  rw [show idx a = (hex a ha).choose by simp [idx, ha]]
  exact (hex a ha).choose_spec

private def curryUltrafilter (u v : Ultrafilter ℕ) : Ultrafilter (ℕ × ℕ) :=
  Ultrafilter.ofComplNotMemIff (u.toFilter.curry v.toFilter) fun E => by
    change (¬ ∀ᶠ p in u.toFilter.curry v.toFilter, p ∈ Eᶜ) ↔
      ∀ᶠ p in u.toFilter.curry v.toFilter, p ∈ E
    simp only [eventually_curry_iff, mem_compl_iff,
      Ultrafilter.eventually_not, not_not]

private theorem dist_chart_le {c : SphereCoordinate} {phase : UnitPhase}
    {y : S} {s : ℝ} (hs : 0 < s) (z w : ℂ) :
    DiskSpec.sphericalDist (A c phase y s z) (A c phase y s w) ≤
      (Real.pi / 2) * s * dist z w := by
  change DiskSpec.sphericalDist (DiskSpec.rotationAt c phase y (DiskSpec.sphereFinite ((s : ℂ) * z)))
    (DiskSpec.rotationAt c phase y (DiskSpec.sphereFinite ((s : ℂ) * w))) ≤ _
  rw [(rotationAt_isometry c phase y).2]
  have hb := (sphericalChordalBounds (DiskSpec.sphereFinite ((s : ℂ) * z))
    (DiskSpec.sphereFinite ((s : ℂ) * w))).2.1
  rw [D12Complex.Chordal.chordal_finite] at hb
  have hden : 1 ≤ Real.sqrt (1 + ‖(s : ℂ) * z‖ ^ 2) *
      Real.sqrt (1 + ‖(s : ℂ) * w‖ ^ 2) := by
    have h1 (v : ℂ) : 1 ≤ Real.sqrt (1 + ‖(s : ℂ) * v‖ ^ 2) := by
      simpa only [Real.sqrt_one] using
        (Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖(s : ℂ) * v‖ ^ 2 by linarith [sq_nonneg ‖(s : ℂ) * v‖]))
    exact one_le_mul_of_one_le_of_one_le (h1 z) (h1 w)
  have hnum : ‖(s : ℂ) * z - (s : ℂ) * w‖ = s * dist z w := by
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, dist_eq_norm]
  have hle := div_le_self (norm_nonneg ((s : ℂ) * z - (s : ℂ) * w)) hden
  rw [hnum] at hb hle
  have hscaled := mul_le_mul_of_nonneg_left (hb.trans hle) (by positivity : 0 ≤ Real.pi / 2)
  convert hscaled using 1
  · field_simp
  · ring

private theorem physical_chart_analytic {c : SphereCoordinate} {phase : UnitPhase}
    {y : S} {s : ℝ} (hs : 0 < s) :
    GermSpec.Holomorphic (M := .plane) (N := .sphere) univ (A c phase y s) :=
  ⟨isOpen_univ, fun z _ => physicalChart_holomorphic c phase y s hs z⟩

private theorem physical_chart_structure {c : SphereCoordinate} {phase : UnitPhase}
    {y : S} {s : ℝ} (hs : 0 < s) :
    Continuous (A c phase y s) ∧ Injective (A c phase y s) ∧ IsOpenMap (A c phase y s) := by
  have hA := physical_chart_analytic (c := c) (phase := phase) (y := y) hs
  have hi := physicalChart_injective c phase y s hs
  exact ⟨continuous_iff_continuousAt.mpr (fun z => (physicalChart_holomorphic c phase y s hs z).1),
    hi, fun U hU => Germs.open_image hA
      (componentwiseNonconstant_of_injOn (M := .plane) (N := .sphere)
        isOpen_univ hi.injOn) hU (subset_univ U)⟩

private theorem prefix_holomorphic {d : ℕ} (f : Rat d) (j : ℕ) {P : ℂ → S}
    (hP : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ P) :
    GermSpec.Holomorphic (M := .plane) (N := .sphere) univ (physicalPrefix f.val P j) :=
  Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
    (f := P) (g := f.val^[j]) hP (iterate_holomorphic f j) (mapsTo_univ _ _)

private theorem chartPrefix_holomorphic {d : ℕ} (f : Rat d) (j : ℕ)
    {P : ℂ → S} (hP : GermSpec.Holomorphic (M := .plane) (N := .sphere) univ P)
    (hi : Injective P) {U : Set ℂ} (hU : IsOpen U)
    (hdom : U ⊆ chartPrefixDomain f.val P univ j) :
    HolomorphicOn U (chartPrefix f.val P univ j) := by
  have hH := prefix_holomorphic f j hP
  have hH' : GermSpec.Holomorphic (M := .plane) (N := .sphere) U (physicalPrefix f.val P j) :=
    ⟨hU, fun z _ => hH.2 z (mem_univ z)⟩
  exact Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
    (f := physicalPrefix f.val P j) (g := LimitSpec.chartInverse univ P) hH'
    (inverse_holomorphic hP hi.injOn) (fun _ hz => (hdom hz).2)

open private coordinate_degree_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem prefixes_univalent {ι : Type} {l : Filter ι} [l.NeBot] {d : ι → ℕ}
    (f : ∀ a, Rat (d a)) (h : ι → ℕ) {P : ι → ℂ → S} {δ R : ℝ}
    (hδ : 0 < δ) (hδR : δ < R)
    (hP : ∀ᶠ a in l, GermSpec.Holomorphic (M := .plane) (N := .sphere) univ (P a) ∧
      Injective (P a))
    (hr : ∀ᶠ a in l, ChartReturnOn (f a).val (h a) (P a)
      (chartPrefix (f a).val (P a) univ (h a)) univ (disk 0 R))
    (hlim : ChartIdentityLimit l (fun a => (f a).val) h P (fun _ => univ) (disk 0 R)) :
    ∃ τ : ℝ, 0 < τ ∧ τ < δ ∧ ∀ᶠ a in l, ∀ j ≤ h a,
      PlaneSphereUnivalentOn (disk 0 τ) (physicalPrefix (f a).val (P a) j) := by
  let M := fun a => chartPrefix (f a).val (P a) univ (h a)
  have hconv : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane)
      l (fun _ => disk 0 R) M (disk 0 R) id := by
    refine ⟨Metric.isOpen_ball, ?_, fun K _ hK => Eventually.of_forall fun _ => hK, hlim.2⟩
    filter_upwards [hP, hr] with a ha hret
    apply chartPrefix_holomorphic (f a) (h a) ha.1 ha.2 Metric.isOpen_ball
    intro z hz
    refine ⟨mem_univ z, M a z, mem_univ _, ?_⟩
    exact (hret.2.2 hz).symm
  have hdeg : GermSpec.degree (M := .plane) (N := .plane) id (0 : ℂ) = 1 :=
    coordinate_degree_id (Germs.chart_valid .plane (0 : ℂ)) (Germs.chart_valid .plane (0 : ℂ))
  have hzr : (0 : ℂ) ∈ disk 0 R := Metric.mem_ball_self (hδ.trans hδR)
  obtain ⟨t, _, ht, _, _, _, _, hlocal, _⟩ :=
    regularInverseGermConvergence (M := .plane) (N := .plane) (x := (0 : ℂ)) () ()
      hconv hzr (mem_univ _) (mem_univ _) hdeg
  let τ := min t δ / 2
  have htδ : 0 < min t δ := lt_min ht hδ
  have hτδ : τ < δ := (half_lt_self htδ).trans_le (min_le_right _ _)
  have hτt : τ < t := (half_lt_self htδ).trans_le (min_le_left _ _)
  refine ⟨τ, half_pos htδ, hτδ, ?_⟩
  filter_upwards [hP, hr, hlocal] with a ha hret hinv j hj
  have hH := prefix_holomorphic (f a) j ha.1
  refine ⟨⟨Metric.isOpen_ball, fun z _ => hH.2 z (mem_univ z)⟩, ?_⟩
  intro x hx y hy he
  have hretEq (z : ℂ) (hz : z ∈ disk 0 τ) :
      (f a).val^[h a] (P a z) = P a (M a z) :=
    hret.2.2 (Metric.ball_subset_ball (hτδ.trans hδR).le hz)
  have heq : (f a).val^[h a] (P a x) = (f a).val^[h a] (P a y) := by
    rw [← Nat.sub_add_cancel hj, iterate_add_apply, iterate_add_apply]
    exact congrArg ((f a).val^[h a - j]) he
  rw [hretEq x hx, hretEq y hy] at heq
  exact hinv.2.1 (Metric.ball_subset_ball hτt.le hx)
    (Metric.ball_subset_ball hτt.le hy) (ha.2 heq)

/-- On a small common disk every strict prefix omits two of three fixed,
distinct sphere points, by the established shrinkage of the images. -/
private theorem small_prefix_distortion_family {ι : Type} {l : Filter ι}
    {f : ι → S → S} {h : ι → ℕ} {P : ι → ℂ → S} {τ δ : ℝ}
    (hτδ : τ ≤ δ)
    (huni : ∀ᶠ a in l, ∀ j < h a, PlaneSphereUnivalentOn (disk 0 τ)
      (physicalPrefix (f a) (P a) j))
    (hshrink : PrefixDiametersShrink l f h P (disk 0 δ)) :
    ∃ σ > (0 : ℝ), ∀ᶠ a in l, ∀ j < h a, physicalPrefix (f a) (P a) j ∈
      GeomDistortionSpec.family (disk 0 τ) σ := by
  letI := sphericalSpace
  let p : S := sphereFinite 0
  let q : S := sphereFinite 1
  let r : S := sphereInfty
  have hpq : p ≠ q := by
    change (OnePoint.some (0 : ℂ)) ≠ OnePoint.some 1
    simp
  have hpr : p ≠ r := OnePoint.coe_ne_infty _
  have hqr : q ≠ r := OnePoint.coe_ne_infty _
  let σ := min (dist p q) (min (dist p r) (dist q r))
  have hσ : 0 < σ := lt_min (dist_pos.mpr hpq) (lt_min (dist_pos.mpr hpr) (dist_pos.mpr hqr))
  have hpqσ : σ ≤ DiskSpec.sphericalDist p q := by
    rw [← show dist p q = DiskSpec.sphericalDist p q from sphericalSpace_dist _ _]
    exact min_le_left _ _
  have hprσ : σ ≤ DiskSpec.sphericalDist p r := by
    rw [← show dist p r = DiskSpec.sphericalDist p r from sphericalSpace_dist _ _]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hqrσ : σ ≤ DiskSpec.sphericalDist q r := by
    rw [← show dist q r = DiskSpec.sphericalDist q r from sphericalSpace_dist _ _]
    exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨σ, hσ, ?_⟩
  filter_upwards [huni, hshrink σ hσ] with a ha hsmall j hj
  let H := physicalPrefix (f a) (P a) j
  let U := H '' disk 0 τ
  let V := H '' disk 0 δ
  have hUV : U ⊆ V := image_mono (Metric.ball_subset_ball hτδ)
  have pair {x y : S} (hxy : σ ≤ DiskSpec.sphericalDist x y) (hx : x ∈ U) (hy : y ∈ U) :
      False := by
    have hsmall' : DiskSpec.sphericalDiam V < σ := hsmall j hj
    have hbounded : BddAbove {t : ℝ | ∃ x ∈ V, ∃ y ∈ V, t = DiskSpec.sphericalDist x y} := by
      refine ⟨Real.pi / 2, ?_⟩
      rintro _ ⟨x, _, y, _, rfl⟩
      exact Real.arcsin_le_pi_div_two _
    have hle : DiskSpec.sphericalDist x y ≤ DiskSpec.sphericalDiam V :=
      le_csSup hbounded ⟨x, hUV hx, y, hUV hy, rfl⟩
    exact (not_lt_of_ge (hxy.trans hle)) hsmall'
  refine ⟨ha j hj, ?_⟩
  by_cases hp : p ∈ U
  · exact ⟨q, r, pair hpqσ hp, pair hprσ hp, hqrσ⟩
  · by_cases hq : q ∈ U
    · exact ⟨p, r, hp, pair hqrσ hq, hprσ⟩
    · exact ⟨p, q, hp, hq, hpqσ⟩

private theorem is_disjoint_prefix_images {f : S → S} {h : ℕ} {P : ℂ → S} {D U : Set ℂ}
    (hiso : IsolatedUpTo f h (P '' D)) (hUD : U ⊆ D) {i j : ℕ}
    (hi : i < h) (hj : j < h) (hne : i ≠ j) :
    Disjoint (physicalPrefix f P i '' U) (physicalPrefix f P j '' U) := by
  have hordered {i j : ℕ} (hij : i < j) (hj : j < h) :
      Disjoint (physicalPrefix f P i '' U) (physicalPrefix f P j '' U) := by
    have hd := hiso.2 i j hij hj
    rw [image_image, image_image] at hd
    exact hd.mono (image_mono hUD) (image_mono hUD)
  rcases lt_or_gt_of_ne hne with h | h
  · exact hordered h hj
  · exact (hordered h hi).symm

set_option maxHeartbeats 800000 in
private theorem nearby_prefix_geometry {ι : Type} {l : Filter ι}
    {f : ι → S → S} {h : ι → ℕ} {c : ι → SphereCoordinate} {phase : ι → UnitPhase}
    {y : ι → S} {s : ι → ℝ} {τ δ σ : ℝ} (w : ℂ) (hτ : 0 < τ) (hτδ : τ ≤ δ)
    (hσ : 0 < σ)
    (hcharts : ∀ᶠ a in l, y a ∈ (sphereCoordinate (c a)).source ∧ 0 < s a)
    (hs : Tendsto s l (𝓝 0))
    (hfam : ∀ᶠ a in l, ∀ j < h a,
      physicalPrefix (f a) (A (c a) (phase a) (y a) (s a)) j ∈
        GeomDistortionSpec.family (disk 0 τ) σ)
    (hiso : ∀ᶠ a in l, IsolatedUpTo (f a) (h a) (A (c a) (phase a) (y a) (s a) '' disk 0 δ))
    (hmin : PrefixDerivativeLowerBound l f h (fun a => A (c a) (phase a) (y a) (s a)) s) :
    ∃ (ρ L u : ℝ) (Q : ℕ), 0 < ρ ∧ ρ < τ ∧ 0 < L ∧ 0 < u ∧
      let P := fun a => A (c a) (phase a) (y a) (s a)
      ∀ᶠ a in l,
        (nearbyPrefixes (f a) (h a) (P a) ρ w).ncard ≤ Q ∧
        (∀ j ∈ nearbyPrefixes (f a) (h a) (P a) ρ w, ∀ z ∈ Metric.closedBall 0 ρ,
          DiskSpec.sphericalDist (y a) (physicalPrefix (f a) (P a) j z) < L * s a) ∧
        ∀ j < h a, ∀ z ∈ Metric.closedBall 0 ρ, ∀ v ∈ Metric.closedBall 0 ρ,
          u * min ρ (dist z v / 2) * s a ≤
            DiskSpec.sphericalDist (physicalPrefix (f a) (P a) j z)
              (physicalPrefix (f a) (P a) j v) := by
  classical
  let K := segment ℝ (0 : ℂ) w
  let W := {z | Metric.infDist z K ≤ 1}
  have hK : IsCompact K := by
    rw [show K = segment ℝ (0 : ℂ) w from rfl, segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hW : IsCompact W := by
    have he : W = Metric.cthickening 1 K := by
      ext z
      change Metric.infDist z K ≤ 1 ↔ z ∈ Metric.cthickening 1 K
      rw [Metric.mem_cthickening_iff]
      have he : ENNReal.ofReal (Metric.infDist z K) = Metric.infEDist z K :=
        ENNReal.ofReal_toReal (Metric.infEDist_ne_top ⟨0, left_mem_segment ℝ _ _⟩)
      rw [← he]
      exact (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1)).symm
    rw [he]
    exact hK.cthickening
  obtain ⟨L₀, hL₀⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hW.isBounded
  let L₁ := max 1 L₀
  have hL₁ : 0 < L₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hWnorm (z : ℂ) (hz : z ∈ W) : ‖z‖ < L₁ := by
    have hh := hL₀ hz
    rw [Metric.mem_ball, dist_zero_right] at hh
    exact hh.trans_le (le_max_right _ _)
  have hKτ : Metric.closedBall (0 : ℂ) (τ/2) ⊆ disk 0 τ :=
    Metric.closedBall_subset_ball (half_lt_self hτ)
  obtain ⟨c₀, C₀, r₀, hc₀, hC₀, hr₀, hdisks⟩ :=
    sphericalDistortionDisks 0 0 τ (τ/2) σ hτ (half_pos hτ).le hσ hKτ
  obtain ⟨⟨_, M, _, hM, hder⟩, _⟩ :=
    sphericalDistortionDerivatives 0 0 τ (τ/2) σ hτ (half_pos hτ).le hσ hKτ
  let ρ := min τ r₀ / 8
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρτ : 8*ρ ≤ τ := by dsimp [ρ]; linarith [min_le_left τ r₀]
  have hρr : 8*ρ ≤ r₀ := by dsimp [ρ]; linarith [min_le_right τ r₀]
  have hρτ' : ρ < τ := by linarith
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ Metric.closedBall 0 (τ/2) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hball (z : ℂ) (hz : z ∈ Metric.closedBall 0 ρ) :
      disk z (3*ρ) ⊆ disk 0 τ := by
    intro v hv
    change dist v z < 3 * ρ at hv
    change dist z 0 ≤ ρ at hz
    change dist v 0 < τ
    linarith [dist_triangle v z 0]
  let u := c₀ / (2*M)
  have hupos : 0 < u := by dsimp [u]; positivity
  let L := L₁ + C₀ * (3*ρ) * (L₁ / (c₀*ρ)) + ρ
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨Q, hQ⟩ := exists_nat_ge (Real.pi ^ 2 / 4 * ((L₁ + (u*ρ)/2) / ((u*ρ)/2)) ^ 2)
  have hsmall := (hs.const_mul (L₁+(u*ρ)/2)).eventually_lt_const
    (show (L₁ + u * ρ / 2) * 0 < Real.pi / 2 by simp [Real.pi_pos])
  refine ⟨ρ, L, u, Q, hρ, hρτ', hL, hupos, ?_⟩
  dsimp only
  filter_upwards [hcharts, hfam, hiso, hmin, hsmall] with a ha haf hai ham hass
  let P := A (c a) (phase a) (y a) (s a)
  let H := fun j => physicalPrefix (f a) P j
  let J := nearbyPrefixes (f a) (h a) P ρ w
  let F := (nearby_prefixes_finite (f a) (h a) P ρ w).toFinset
  have hβ (j : ℕ) (hj : j < h a) (z : ℂ) (hz : z ∈ Metric.closedBall 0 ρ) :
      s a / (2*M) ≤ planeSphericalDeriv (H j) z := by
    have hz' := (hder (H j) (haf j hj) z (hsub hz)).1
    have h0 : (0 : ℂ) ∈ Metric.closedBall 0 (τ/2) := Metric.mem_closedBall_self (by positivity)
    have hh := (hder (H j) (haf j hj) 0 h0).2.2 z (hsub hz)
    have hm0 : 0 < 2*M := by linarith
    apply (div_le_iff₀ hm0).mpr
    have hlower : s a / 2 ≤ DiskSpec.planeSphericalDeriv (H j) 0 := ham j hj
    change s a ≤ DiskSpec.planeSphericalDeriv (H j) z * (2*M)
    linarith only [hlower, (div_le_iff₀ hz').mp hh,
      show M * planeSphericalDeriv (H j) z * 2 =
        planeSphericalDeriv (H j) z * (2*M) by ring]
  have hcP : P 0 = y a := by
    change DiskSpec.A (c a) (phase a) (y a) (s a) 0 = y a
    rw [DiskSpec.A, mul_zero]
    exact rotationAt_center (c a) (phase a) (y a) ha.1
  have hsel (j : ℕ) (hj : j ∈ J) :
      ∃ z ∈ Metric.closedBall (0 : ℂ) ρ,
        DiskSpec.sphericalDist (y a) (H j z) < L₁ * s a := by
    obtain ⟨_, ⟨z, hz, rfl⟩, v, hv, heq⟩ := Set.not_disjoint_iff.mp hj.2
    refine ⟨z, hz, ?_⟩
    change P v = H j z at heq
    rw [← heq, physicalChart_dist (c a) (phase a) (y a) ha.1 (s a) ha.2]
    exact (Real.arctan_le_self (mul_nonneg ha.2.le (norm_nonneg v))).trans_lt
      (by simpa only [mul_comm] using mul_lt_mul_of_pos_left (hWnorm _ hv) ha.2)
  have hins (j : ℕ) (hj : j < h a) (z : ℂ) (hz : z ∈ Metric.closedBall 0 ρ)
      (t : ℝ) (ht : 0 < t) (htρ : t ≤ 3*ρ) :
      sphericalDisk (H j z) (u*t*s a) ⊆ H j '' disk z t := by
    have hd := (hdisks (H j) (haf j hj) z (hsub hz) t ht (by linarith)).1
    apply Subset.trans _ hd
    intro p hp
    have hb := mul_le_mul_of_nonneg_left (hβ j hj z hz) (by positivity : 0 ≤ c₀*t)
    have heq : c₀ * t * (s a / (2 * M)) = u * t * s a := by dsimp [u]; ring
    rw [heq] at hb
    exact (show DiskSpec.sphericalDist (H j z) p < u*t*s a from hp).trans_le hb
  have hpair (j k : ℕ) (hj : j < h a) (hk : k < h a) (hne : j ≠ k) :
      Disjoint (H j '' disk 0 τ) (H k '' disk 0 τ) :=
    is_disjoint_prefix_images hai (Metric.ball_subset_ball hτδ) hj hk hne
  have hpacking : J.ncard ≤ Q := by
    choose z hz hd using fun j : J => hsel j j.property
    let pt (j : ℕ) := if hj : j ∈ J then H j (z ⟨j, hj⟩) else y a
    have hp (j : ℕ) (hj : j ∈ F) : j ∈ J := (Finite.mem_toFinset _).mp hj
    have he (j : ℕ) (hj : j ∈ J) : pt j = H j (z ⟨j, hj⟩) := by simp [pt, hj]
    have hcount := scaled_packing (J := F) (U := fun j => H j '' disk 0 τ) (p := pt)
      ha.2 hL₁.le (mul_pos hupos hρ) (le_of_lt hass)
      (fun j hj => by rw [he _ (hp j hj)]; exact hd ⟨j, hp j hj⟩) (fun j hj => by
        rw [he _ (hp j hj)]
        exact (hins j (hp j hj).1 _ (hz ⟨j, hp j hj⟩) ρ hρ (by linarith)).trans
          (image_mono ((Metric.ball_subset_ball (show ρ ≤ 3*ρ by linarith)).trans
            (hball _ (hz ⟨j, hp j hj⟩)))))
      (fun j hj k hk hne => hpair j k (hp j hj).1 (hp k hk).1 hne)
    rw [← ncard_eq_toFinset_card J (nearby_prefixes_finite (f a) (h a) P ρ w)] at hcount
    exact_mod_cast hcount.trans hQ
  refine ⟨hpacking, ?_, ?_⟩
  · intro j hj v hv
    by_cases hj0 : j = 0
    · subst j
      change DiskSpec.sphericalDist (y a) (P v) < L * s a
      rw [physicalChart_dist (c a) (phase a) (y a) ha.1 (s a) ha.2]
      change dist v 0 ≤ ρ at hv
      rw [dist_zero_right] at hv
      have hh := Real.arctan_le_self (mul_nonneg ha.2.le (norm_nonneg v))
      have hLρ : ρ < L := by
        dsimp [L]
        linarith [show 0 ≤ C₀ * (3*ρ) * (L₁ / (c₀*ρ)) by positivity]
      exact hh.trans_lt (by
        simpa only [mul_comm] using mul_lt_mul_of_pos_left (hv.trans_lt hLρ) ha.2)
    · obtain ⟨z, hz, hzdist⟩ := hsel j hj
      have y0 : y a ∈ H 0 '' disk 0 τ := ⟨0, Metric.mem_ball_self hτ, hcP⟩
      have ynot := Set.disjoint_left.mp (hpair 0 j hai.1 hj.1 (Ne.symm hj0)) y0
      have hβhi : planeSphericalDeriv (H j) z ≤ (L₁ / (c₀ * ρ)) * s a := by
        have hd := (hdisks (H j) (haf j hj.1) z (hsub hz) ρ hρ (by linarith)).1
        have hn : ¬ y a ∈ sphericalDisk (H j z) (c₀*ρ*planeSphericalDeriv (H j) z) :=
          fun hy => ynot (image_mono (Metric.ball_subset_ball (show ρ ≤ 3*ρ by linarith)
            |>.trans (hball z hz)) (hd hy))
        have hn' : c₀*ρ*planeSphericalDeriv (H j) z ≤ DiskSpec.sphericalDist (H j z) (y a) :=
          le_of_not_gt hn
        rw [sphericalDist_comm] at hn'
        have := ((le_div_iff₀ (mul_pos hc₀ hρ)).mpr
          (by linarith only [hn', hzdist, show planeSphericalDeriv (H j) z * (c₀*ρ) =
            c₀*ρ*planeSphericalDeriv (H j) z by ring]) :
            planeSphericalDeriv (H j) z ≤ L₁ * s a / (c₀*ρ))
        convert this using 1
        ring
      have hvz : v ∈ disk z (3*ρ) := by
        change dist v z < _
        change dist v 0 ≤ ρ at hv
        change dist z 0 ≤ ρ at hz
        linarith [dist_triangle_right v z 0]
      have hin := (hdisks (H j) (haf j hj.1) z (hsub hz) (3*ρ) (by positivity) (by linarith)).2
        (mem_image_of_mem (H j) hvz)
      have huv : DiskSpec.sphericalDist (H j z) (H j v) <
          C₀ * (3*ρ) * planeSphericalDeriv (H j) z := hin
      have hh := mul_le_mul_of_nonneg_left hβhi (by positivity : 0 ≤ C₀*(3*ρ))
      dsimp [L]
      linarith only [sphericalDist_triangle (y a) (H j z) (H j v), hzdist, huv, hh,
        mul_nonneg hρ.le ha.2.le,
        show (L₁+C₀*(3*ρ)*(L₁/(c₀*ρ))+ρ)*s a =
          L₁*s a + C₀*(3*ρ)*((L₁/(c₀*ρ))*s a) + ρ*s a by ring]
  · intro j hj z hz v hv
    by_cases he : z = v
    · subst v
      have hzero : DiskSpec.sphericalDist (H j z) (H j z) = 0 := by
        letI := sphericalSpace
        exact (sphericalSpace_dist (H j z) (H j z)).symm.trans (dist_self _)
      change u * min ρ (dist z z / 2) * s a ≤ DiskSpec.sphericalDist (H j z) (H j z)
      simp [hzero, hρ.le]
    · let t := min ρ (dist z v / 2)
      have ht : 0 < t := lt_min hρ (half_pos (dist_pos.mpr he))
      have htρ : t ≤ ρ := min_le_left _ _
      apply le_of_not_gt
      intro he'
      obtain ⟨v', hv', hh⟩ := hins j hj z hz t ht (by linarith) he'
      have hv'τ := hball z hz (Metric.ball_subset_ball (show t ≤ 3*ρ by linarith) hv')
      have hvτ := hKτ (hsub hv)
      have hvv' := (haf j hj).1.2 hv'τ hvτ hh
      subst v'
      change dist v z < t at hv'
      rw [dist_comm] at hv'
      have ht' : t ≤ dist z v / 2 := min_le_right _ _
      linarith [dist_nonneg (x := z) (y := v)]

private theorem chart_contains_small_ball {ι : Type} {l : Filter ι}
    {c : ι → SphereCoordinate} {phase : ι → UnitPhase} {y : ι → S} {s : ι → ℝ}
    (hcharts : ∀ᶠ a in l, y a ∈ (sphereCoordinate (c a)).source ∧ 0 < s a)
    (hs : Tendsto s l (𝓝 0)) {L : ℝ} (hL : 0 < L) :
    ∀ᶠ a in l, sphericalDisk (y a) (L * s a) ⊆
      A (c a) (phase a) (y a) (s a) '' Metric.ball 0 (2*L) := by
  have ht : Tendsto (fun a => L * s a) l (𝓝 0) := by simpa using hs.const_mul L
  have ht' : Tendsto (fun a => L * s a) l (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, hcharts.mono fun a ha => (mul_pos hL ha.2).ne'⟩
  have htan := (Real.tendsto_tan_div_nhdsNE_zero.comp ht').eventually_lt_const
    (show (1 : ℝ) < 2 by norm_num)
  have hsmall := ht.eventually_lt_const (show 0 < Real.pi/2 by positivity)
  filter_upwards [hcharts, htan, hsmall] with a ha hb hc
  have hrad := mul_pos hL ha.2
  have hb' : Real.tan (L * s a) / (L * s a) < 2 := hb
  have hineq : Real.tan (L*s a) / s a ≤ 2*L := by
    apply (div_le_iff₀ ha.2).mpr
    linarith only [(div_lt_iff₀ hrad).mp hb',
      show 2 * (L*s a) = 2*L*s a by ring]
  change DiskSpec.sphericalDisk (y a) (L * s a) ⊆
    DiskSpec.A (c a) (phase a) (y a) (s a) '' Metric.ball 0 (2 * L)
  rw [← physicalChart_disk (c a) (phase a) (y a) ha.1 (s a) ha.2 _ hrad.le hc]
  exact image_mono (Metric.ball_subset_ball hineq)

private theorem bounded_holomorphic_ultralimit {ι : Type} (u : Ultrafilter ι)
    {U : Set ℂ} (hU : IsOpen U) (F : ι → ℂ → ℂ) {M : ℝ} (hM : 0 < M)
    (hF : ∀ᶠ a in u.toFilter, HolomorphicOn U (F a) ∧ ∀ z ∈ U, ‖F a z‖ ≤ M) :
    ∃ g : ℂ → ℂ, HolomorphicOn U g ∧
      LimitSpec.TendstoLocallyUniformlyOn u.toFilter dist (fun _ => U) F U g := by
  classical
  haveI : u.toFilter.NeBot := u.neBot
  let fam := {f : ℂ → ℂ | HolomorphicOn U f ∧ ∀ z ∈ U, ‖f z‖ ≤ M}
  have hbounded : Specs.D12Complex.Ch11.HolomorphicCompactness.LocallyBounded_value U fam :=
    fun _ _ hKU => ⟨M, hM.le, fun _ hf z hz => hf.2 z (hKU hz)⟩
  obtain ⟨m, hm, hc⟩ :=
    (D12Complex.Ch11.Montel.locallyBounded_iff_compactClosure U fam hU
      (fun _ hf => hf.1)).mp hbounded
  letI := m
  obtain ⟨a₀, ha₀⟩ := hF.exists
  let F' := fun a => if ha : F a ∈ fam then
      (D12Complex.Ch11.HolomorphicComplete.restriction U (F a) ha.1).choose
    else (D12Complex.Ch11.HolomorphicComplete.restriction U (F a₀) ha₀.1).choose
  have hEq : ∀ᶠ a in u.toFilter, ∀ z : U, (F' a).val z = F a z := by
    filter_upwards [hF] with a ha
    have ha' : F a ∈ fam := ha
    simpa only [F', dite_eq_left ha'] using
      (D12Complex.Ch11.HolomorphicComplete.restriction U (F a) ha.1).choose_spec
  have hmem : ∀ᶠ a in u.toFilter, F' a ∈ closure (D12Complex.Ch11.Montel.restrictedFamily U fam) :=
    (hF.and hEq).mono fun a ha => subset_closure ⟨F a, ha.1, ha.2⟩
  obtain ⟨g, _, hg⟩ := compactUltralimit u _ F' hc hmem
  letI : LocallyCompactSpace U := hU.locallyCompactSpace
  have hlocal : _root_.TendstoLocallyUniformlyOn
      (fun a => D12Complex.Ch11.extendFromOpen U (F' a).val)
      (D12Complex.Ch11.extendFromOpen U g.val) u.toFilter U := by
    rw [tendsto_iff_dist_tendsto_zero] at hg
    simp_rw [hm] at hg
    rw [← D12Complex.Ch11.CompactOpenMetric.topology U hU ι u.toFilter
      (fun a => (F' a).val) g.val, ContinuousMap.tendsto_iff_tendstoLocallyUniformly] at hg
    apply tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr
    simpa only [Function.comp_def, D12Complex.Ch11.HolomorphicComplete.extendFromOpen_apply] using hg
  refine ⟨_, g.property, fun K _ hKU => Eventually.of_forall fun _ => hKU, ?_⟩
  intro K hK hKU ε hε
  have hnear := (Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlocal K hKU hK)) ε hε
  filter_upwards [hnear, hEq] with a ha he z hz
  have hzU := hKU hz
  have hb := ha z hz
  simp only [show D12Complex.Ch11.extendFromOpen U (F' a).val z = F a z from
    (D12Complex.Ch11.HolomorphicComplete.extendFromOpen_apply U _ ⟨z,hzU⟩).trans (he ⟨z,hzU⟩)] at hb
  simpa only [dist_comm] using hb

set_option maxHeartbeats 1000000 in
private theorem segment_obstacles {ι : Type} [Countable ι] (u : Ultrafilter ι)
    {d : ι → ℕ} (f : ∀ a, Rat (d a)) (h : ι → ℕ) (c : ι → SphereCoordinate)
    (phase : ι → UnitPhase) (y : ι → S) (s : ι → ℝ) (R δ : ℝ)
    (hn : NormalizedReturnOn u.toFilter (fun a => (f a).val) h c phase y s R δ)
    (hs : Tendsto s u.toFilter (𝓝 0))
    (hshrink : PrefixDiametersShrink u.toFilter (fun a => (f a).val) h
      (fun a => A (c a) (phase a) (y a) (s a)) (disk 0 δ))
    (hm : PrefixDerivativeLowerBound u.toFilter (fun a => (f a).val) h
      (fun a => A (c a) (phase a) (y a) (s a)) s) (w : ℂ) :
    ∃ B D : Set ℂ, SegmentObstacles u.toFilter (fun a => (f a).val) h
      (fun a => A (c a) (phase a) (y a) (s a)) δ w B D ∧ Bornology.IsBounded D := by
  letI : u.toFilter.NeBot := u.neBot
  let P := fun a => A (c a) (phase a) (y a) (s a)
  obtain ⟨hδ, hδR, hevent, hconv⟩ := hn
  have hcharts := hevent.mono fun a ha => And.intro ha.1 ha.2.1
  have hr := hevent.mono fun a ha => ha.2.2.1
  have hiso := hevent.mono fun a ha => ha.2.2.2
  have hP : ∀ᶠ a in u.toFilter,
      GermSpec.Holomorphic (M := .plane) (N := .sphere) univ (P a) ∧
      Continuous (P a) ∧ Injective (P a) ∧ IsOpenMap (P a) :=
    hcharts.mono fun a ha => ⟨physical_chart_analytic ha.2, physical_chart_structure ha.2⟩
  obtain ⟨τ, hτ, hτδ, hfamily⟩ := prefixes_univalent f h hδ hδR
    (hP.mono fun a ha => ⟨ha.1, ha.2.2.1⟩) hr hconv
  obtain ⟨σ, hσ, hfam⟩ := small_prefix_distortion_family hτδ.le
    (hfamily.mono fun _ ha j hj => ha j hj.le) hshrink
  obtain ⟨ρ, L, b₀, Q, hρ, hρτ, hL, hb₀, hgeom⟩ :=
    nearby_prefix_geometry w hτ hτδ.le hσ hcharts hs hfam hiso hm
  obtain ⟨N, idx, hidx⟩ := enumerate_eventually_finite u
    (fun a => nearbyPrefixes (f a).val (h a) (P a) ρ w)
    (fun a => nearby_prefixes_finite (f a).val (h a) (P a) ρ w)
    (hgeom.mono fun a ha => ha.1)
  let U := disk (0 : ℂ) ρ
  have hchart := chart_contains_small_ball (phase := phase) hcharts hs hL
  have hprefix (j : Fin N) :
      ∀ᶠ a in u.toFilter,
        U ⊆ chartPrefixDomain (f a).val (P a) univ (idx a j) ∧
        ∀ z ∈ U, ‖chartPrefix (f a).val (P a) univ (idx a j) z‖ ≤ 2*L := by
    filter_upwards [hP, hgeom, hidx, hchart] with a ha hg hia hca
    have hj : idx a j ∈ nearbyPrefixes (f a).val (h a) (P a) ρ w := by
      rw [← hia.2]
      exact mem_range_self j
    have hex (z : ℂ) (hz : z ∈ U) :
        ∃ v ∈ Metric.ball (0 : ℂ) (2*L), P a v = physicalPrefix (f a).val (P a) (idx a j) z :=
      hca (hg.2.1 _ hj z (Metric.ball_subset_closedBall hz))
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · obtain ⟨v, _, he⟩ := hex z hz
      exact ⟨mem_univ z, v, mem_univ v, he⟩
    · obtain ⟨v, hv, he⟩ := hex z hz
      change ‖Function.invFunOn (P a) univ (physicalPrefix (f a).val (P a) (idx a j) z)‖ ≤ _
      rw [← he, ha.2.2.1.injOn.leftInvOn_invFunOn (mem_univ v)]
      rw [Metric.mem_ball, dist_zero_right] at hv
      exact hv.le
  have hlimits (j : Fin N) : ∃ G : ℂ → ℂ, UnivalentOn U G ∧
      LimitSpec.TendstoLocallyUniformlyOn u.toFilter dist
        (fun a => chartPrefixDomain (f a).val (P a) univ (idx a j))
        (fun a => chartPrefix (f a).val (P a) univ (idx a j)) U G := by
    let F := fun a => chartPrefix (f a).val (P a) univ (idx a j)
    have hF : ∀ᶠ a in u.toFilter, HolomorphicOn U (F a) ∧ ∀ z ∈ U, ‖F a z‖ ≤ 2*L := by
      filter_upwards [hP, hprefix j] with a ha hp
      exact ⟨chartPrefix_holomorphic (f a) (idx a j) ha.1 ha.2.2.1
        Metric.isOpen_ball hp.1, hp.2⟩
    obtain ⟨G, hG, hGlim⟩ := bounded_holomorphic_ultralimit u Metric.isOpen_ball F
      (show 0 < 2*L by positivity) hF
    refine ⟨G, ⟨hG, ?_⟩, ⟨fun _ _ hKU => (hprefix j).mono
      (fun _ ha => hKU.trans ha.1), hGlim.2⟩⟩
    intro z hz v hv he
    by_contra hne
    let k := b₀ * min ρ (dist z v / 2)
    have hk : 0 < k := mul_pos hb₀ (lt_min hρ (half_pos (dist_pos.mpr hne)))
    have epspos : 0 < k / (2*Real.pi) := by positivity
    have hzlim := hGlim.2 {z} isCompact_singleton (singleton_subset_iff.mpr hz) _ epspos
    have hvlim := hGlim.2 {v} isCompact_singleton (singleton_subset_iff.mpr hv) _ epspos
    have hfalse : ∀ᶠ a in u.toFilter, False := by
      filter_upwards [hgeom, hidx, hcharts, hprefix j, hzlim, hvlim] with a hga hia hca hpa hza hva
      have hj : idx a j < h a :=
        (show idx a j ∈ nearbyPrefixes (f a).val (h a) (P a) ρ w by
          rw [← hia.2]; exact mem_range_self j).1
      have hsep := hga.2.2 (idx a j) hj z (Metric.ball_subset_closedBall hz)
        v (Metric.ball_subset_closedBall hv)
      have hcoord (z : ℂ) (hz : z ∈ U) :
          P a (F a z) = physicalPrefix (f a).val (P a) (idx a j) z :=
        Function.invFunOn_eq ((hpa.1 hz).2)
      rw [← hcoord z hz, ← hcoord v hv] at hsep
      have htake := hsep.trans (dist_chart_le hca.2 (F a z) (F a v))
      have hb : k ≤ (Real.pi / 2) * dist (F a z) (F a v) := by
        apply le_of_mul_le_mul_right _ hca.2
        convert htake using 1
        ring
      have hzz := hza z (mem_singleton z)
      have hvv := hva v (mem_singleton v)
      change dist (F a z) (G z) < k / (2*Real.pi) at hzz
      change dist (F a v) (G v) < k / (2*Real.pi) at hvv
      rw [← he] at hvv
      have hd : dist (F a z) (F a v) < k / Real.pi := by
        linarith [dist_triangle_right (F a z) (F a v) (G z),
          show k / (2*Real.pi) + k / (2*Real.pi) = k / Real.pi by ring]
      have hmul := mul_lt_mul_of_pos_left hd (show 0 < Real.pi/2 by positivity)
      have hh : Real.pi / 2 * (k / Real.pi) = k / 2 := by field_simp
      rw [hh] at hmul
      linarith
    exact hfalse.exists.choose_spec
  choose G hGu hGl using hlimits
  obtain ⟨b, r, r', hbr, hbrr, hbzero, hbsub, hbdisj⟩ :=
    obstacle_disk_of_limits hρ w G hGu
  obtain ⟨D, hKD, hD, hDb, hfinish⟩ :=
    disk_from_prefix_limits f h P w (hρτ.trans (hτδ.trans hδR)) idx G b hbr hbrr hbsub
      (fun j => ⟨hGu j, hbdisj j⟩) (hP.mono fun _ ha => ha.2) (hiso.mono fun _ ha => ha.1)
      hr hconv (hidx.mono fun _ ha => ha.2) hGl
  exact ⟨Metric.closedBall b r, D,
    ⟨ρ, N, idx, G, b, r, r', hρ, hρτ.trans hτδ, hbr, hbrr, rfl, hbzero, hbsub,
      fun j => ⟨hGu j, hbdisj j⟩, hidx, hGl, hKD, hD, hfinish⟩, hDb⟩

private theorem periodic_omission_for_charts {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (u : Ultrafilter ℕ) {c : ℕ → SphereCoordinate} {phase : ℕ → UnitPhase} {y : ℕ → S}
    {s : ℕ → ℝ} {D : Set ℂ}
    (hcharts : ∀ᶠ a in u.toFilter, y a ∈ (sphereCoordinate (c a)).source ∧ 0 < s a)
    (hs : Tendsto s u.toFilter (𝓝 0)) (hD : Bornology.IsBounded D) :
    ∃ x E, Tendsto y u.toFilter (𝓝 x) ∧ PeriodicOmission f E ∧ x ∉ E ∧
      ∀ᶠ a in u.toFilter, Disjoint (A (c a) (phase a) (y a) (s a) '' D) E := by
  obtain ⟨x, _, hx⟩ := compactUltralimit u univ y isCompact_univ
    (Eventually.of_forall fun _ => mem_univ _)
  obtain ⟨E, hE, hf, hno, _⟩ := periodicOmission f hd x
  obtain ⟨L, hL⟩ := (Metric.isBounded_iff_subset_ball (0 : ℂ)).mp hD
  refine ⟨x, E, hx, hE, hno, chart_avoids_finite hcharts hx hs ?_
    (show 0 < max 1 L from zero_lt_one.trans_le (le_max_left _ _)) hf hno⟩
  intro z hz
  have hz' := hL hz
  rw [Metric.mem_ball, dist_zero_right] at hz'
  exact hz'.le.trans (le_max_right _ _)

theorem fixedSegmentObstacles : ObstaclesSpec.fixedSegmentObstacles_type := by
  intro d f h c phase y s R δ hmin u w
  let v := u.val
  have huv := u.property
  obtain ⟨⟨hd, hs, ⟨hδ, hδR, he, hlim⟩, hshrink⟩, hm⟩ := hmin
  have hN : NormalizedReturnOn v.toFilter (fun _ => f.val) h c phase y s R δ :=
    ⟨hδ, hδR, he.filter_mono huv,
      fun K hK hKU => (hlim.1 K hK hKU).filter_mono huv,
      fun K hK hKU ε hε => (hlim.2 K hK hKU ε hε).filter_mono huv⟩
  obtain ⟨B, D, hD, hb⟩ := segment_obstacles v (fun _ => f) h c phase y s R δ hN
    (hs.mono_left huv) (fun ε hε => (hshrink ε hε).filter_mono huv)
    (hm.filter_mono huv) w
  exact ⟨B, D, hD, periodic_omission_for_charts f hd v
    ((he.filter_mono huv).mono fun _ ha => ⟨ha.1, ha.2.1⟩) (hs.mono_left huv) hb⟩

theorem jointSegmentObstacles : ObstaclesSpec.jointSegmentObstacles_type := by
  intro d f outer inner h c phase y s R δ hmin w
  let u := curryUltrafilter outer.val inner.val
  obtain ⟨⟨hsep, _, hN, hscale, hshrink⟩, hm⟩ := hmin
  have hs : Tendsto s u.toFilter (𝓝 0) :=
    innerTendstoJoint (LimitSpec.freeFilter outer) (LimitSpec.freeFilter inner)
      (fun a n => s (a,n)) 0 hscale
  have hsh : PrefixDiametersShrink u.toFilter (fun a => (f a.1).val) h
      (fun a => A (c a) (phase a) (y a) (s a)) (disk 0 δ) := by
    intro ε hε
    apply eventually_curry_iff.mpr
    exact hshrink.mono fun a ha => ha ε hε
  obtain ⟨B, D, hD, hb⟩ := segment_obstacles u (fun a => f a.1) h c phase y s R δ hN hs hsh hm w
  refine ⟨B, D, hD, ?_⟩
  have hchart : ∀ᶠ a in outer.val.toFilter, ∀ᶠ n in inner.val.toFilter,
      y (a,n) ∈ (sphereCoordinate (c (a,n))).source ∧ 0 < s (a,n) :=
    eventually_curry_iff.mp
      (show ∀ᶠ p in u.toFilter, y p ∈ (sphereCoordinate (c p)).source ∧ 0 < s p from
        hN.2.2.1.mono fun _ ha => ⟨ha.1, ha.2.1⟩)
  filter_upwards [hchart, hscale] with a ha hs
  exact periodic_omission_for_charts (f a) (hsep.1.choose_spec a).1 inner.val ha hs hb

end
end YeChenII
