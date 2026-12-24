import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiPullLoss
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.LossOne
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnPullthick
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Batteries.Tactic.OpenPrivate

open Set Function Filter Topology
open scoped ENNReal Topology BigOperators
noncomputable section

namespace YeChenII

open HiPullLossSpec
open DiskSpec (S sphericalDisk sphericalDist sphereFinite rotationAt A)
local notation "sphereSphericalDeriv" => DiskSpec.sphereSphericalDeriv
open CoverdefsSpec (IsUniformlyThick)
local notation "coveringRadius" => CoverdefsSpec.coveringRadius
open RatdefsSpec (Rat)
local notation "ratIterate" => RatdefsSpec.ratIterate
open BranchdefsSpec (IsProperAnalyticBoundaryMap IsAnalyticJordanCurve
  hyperbolicDerivativeLoss ramificationOrder totalRamification)
local notation "criticalSet" => DegreeDefsSpec.criticalSet
local notation "localDegree" => DegreeDefsSpec.localDegree
local notation "sphereGreen" => GreenSpec.sphereGreen
local notation "sphereGreenExtended" => GreenSpec.sphereGreenExtended
open GermSpec
open D12Complex (SphereCoordinate sphereCoordinate)
open private rat_data regular_preimage_degree analytic_chart_curve deriv_chart_curve
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.AnalyticBoundary
open private continuousOn_holomorphic model_locallyPathConnected degree_positive
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Proper
open private exists_rotation_center sphericalDisk_open
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private sphericalSpace sphericalSpace_dist from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Normal
open private mobiusHomeomorph from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Planar
open private derivativeNorm_nonneg from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
open private radius_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.LossCurvature
open private finite_sum_subtype from MathGenome.Internal.RationalMapsRigidity.YeChenII.Branching.Branch
open private green_nonnegative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Potential
open private sphereSphericalDeriv_id from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.History

local instance : LocallyPathConnectedSpace S := model_locallyPathConnected .sphere

abbrev historyBallPullback : HiPullLossSpec.historyBallPullback_type :=
  @HiPullLossSpec.historyBallPullback

private theorem sphere_chart (x : S) : ∃ c : SphereCoordinate,
    x ∈ (sphereCoordinate c).source := by
  by_cases hx : x = DiskSpec.sphereInfty
  · exact ⟨.reciprocal, hx ▸ OnePoint.infty_ne_coe 0⟩
  · exact ⟨.finite, hx⟩

private theorem ball_frontier_distance {p z : S} {r : ℝ}
    (hz : z ∈ frontier (sphericalDisk p r)) : sphericalDist p z = r := by
  let : MetricSpace S := sphericalSpace
  have hb : sphericalDisk p r = Metric.ball p r := by
    ext w
    rw [Metric.mem_ball, dist_comm w p, sphericalSpace_dist]
    rfl
  rw [hb] at hz
  have h := Metric.mem_sphere.mp (Metric.frontier_ball_subset_sphere hz)
  rw [dist_comm, sphericalSpace_dist] at h
  exact h

private theorem iterate_critical_finite {d : ℕ} (f : Rat d) (hd : 2 ≤ d) (i : ℕ) :
    (criticalSet univ (ratIterate f i)).Finite := by
  cases i with
  | zero =>
    have he : criticalSet univ (ratIterate f 0) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have h := rat_iterate_localDegree f 0 x
      simp at h
      exact (Nat.lt_irrefl 1) (h ▸ hx.2)
    rw [he]
    exact Set.finite_empty
  | succ i =>
    obtain ⟨g, hg⟩ := rat_iterate f (i + 1)
    have hdeg : 2 ≤ d ^ (i + 1) := hd.trans (Nat.le_self_pow (by omega) d)
    obtain ⟨C, hC, _⟩ := rat_total_ramification hdeg g
    rw [← hg]
    exact C.finite_toSet.subset (fun x hx => (hC x).mpr hx)

theorem historyBallRegularRadius : historyBallRegularRadius_type := by
  classical
  intro d N f U p x a b hab hadm
  let bad := ⋃ i ∈ (Finset.range (N + 1) : Finset ℕ),
    (sphericalDist p ∘ ratIterate f i) '' criticalSet univ (ratIterate f i)
  -- Positive iterates of a degree-one map have no critical points either.
  have hfin (i : ℕ) : (criticalSet univ (ratIterate f i)).Finite := by
    by_cases hd : 2 ≤ d
    · exact iterate_critical_finite f hd i
    · obtain ⟨g, hg⟩ := rat_iterate f i
      have hdeg : d ^ i ≤ 1 := by
        exact (Nat.pow_le_pow_left (by omega : d ≤ 1) i).trans_eq (one_pow i)
      have hempty : criticalSet univ g.val = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun z hz => (not_lt_of_ge ((rat_localDegree_le g z).trans hdeg)) hz.2
      rw [← hg, hempty]
      exact Set.finite_empty
  have hb : bad.Finite := Finset.finite_toSet (Finset.range (N + 1)) |>.biUnion
    (fun i _ => (hfin i).image _)
  obtain ⟨r, hr, hnot⟩ := (Set.Ioo_infinite hab).exists_notMem_finite hb
  obtain ⟨hr₀, hrπ, hrU, hrx⟩ := hadm r hr
  refine ⟨r, hr, hr₀, hrπ, hrU, hrx, fun i hi => Set.disjoint_left.mpr ?_⟩
  rintro z hz ⟨c, hc, rfl⟩
  apply hnot
  exact mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), c, hc,
    ball_frontier_distance hz⟩

private theorem ball_chart (p : S) {r : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2) :
    ∃ e : S ≃ₜ S, (∃ g : Rat 1, g.val = (e : S → S)) ∧
      (e ∘ sphereFinite) '' Metric.ball (0 : ℂ) (Real.tan r) = sphericalDisk p r := by
  obtain ⟨c, u, hp, _⟩ := exists_rotation_center p
  obtain ⟨M, hM, hm⟩ := rotationAt_mobius c u p
  let e := mobiusHomeomorph M hM
  have he : (e : S → S) = rotationAt c u p := hm.symm
  refine ⟨e, (degree_one_iff_mobius _).mpr ⟨M, hM, rfl⟩, ?_⟩
  have hA : e ∘ sphereFinite = A c u p 1 := by
    ext z
    simp [Function.comp_apply, he, DiskSpec.A]
  rw [hA]
  have hdisk := physicalChart_disk c u p hp 1 one_pos r hr.le hrπ
  rw [div_one] at hdisk
  exact hdisk

private theorem ball_simplyConnected (p : S) {r : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / 2) :
    IsSimplyConnected (sphericalDisk p r) := by
  obtain ⟨e, _, he⟩ := ball_chart p hr hrπ
  have hem : IsOpenEmbedding sphereFinite := OnePoint.isOpenEmbedding_coe
  rw [← he, (e.isEmbedding.comp hem.isEmbedding).isSimplyConnected_image]
  have h := (convex_ball (0 : ℂ) (Real.tan r)).contractibleSpace
    ⟨0, Metric.mem_ball_self (Real.tan_pos_of_pos_of_lt_pi_div_two hr hrπ)⟩
  exact inferInstanceAs (SimplyConnectedSpace _)

private theorem ball_analytic_boundary (p : S) {r : ℝ} (hr : 0 < r)
    (hrπ : r < Real.pi / 2) : IsAnalyticJordanCurve (frontier (sphericalDisk p r)) := by
  let R := Real.tan r
  have hR : 0 < R := Real.tan_pos_of_pos_of_lt_pi_div_two hr hrπ
  obtain ⟨e, ⟨g, hg⟩, he⟩ := ball_chart p hr hrπ
  let H := e ∘ sphereFinite
  have hH : IsOpenEmbedding H := e.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe
  have hfront : frontier (sphericalDisk p r) = H '' Metric.sphere 0 R := by
    rw [← he, frontier, (hH.isOpenMap _ Metric.isOpen_ball).interior_eq]
    change closure (H '' Metric.ball 0 R) \ H '' Metric.ball 0 R = H '' Metric.sphere 0 R
    have hclosed : IsClosed (H '' closure (Metric.ball 0 R)) := by
      rw [closure_ball _ hR.ne']
      exact ((isCompact_closedBall (0 : ℂ) R).image hH.continuous).isClosed
    have hc : closure (H '' Metric.ball 0 R) = H '' closure (Metric.ball 0 R) :=
      (closure_minimal (image_mono subset_closure) hclosed).antisymm
        (image_closure_subset_closure_image hH.continuous)
    have hplane := frontier_ball (0 : ℂ) hR.ne'
    rw [frontier, Metric.isOpen_ball.interior_eq] at hplane
    rw [hc, ← image_sdiff hH.injective, hplane]
  let β : AddCircle (1 : ℝ) → ℂ := fun t => (R : ℂ) * (AddCircle.toCircle t : ℂ)
  have hβ : Continuous β := continuous_const.mul
    (continuous_subtype_val.comp AddCircle.continuous_toCircle)
  have hβi : Injective β := by
    intro s t h
    apply AddCircle.injective_toCircle one_ne_zero
    apply Subtype.ext
    exact mul_left_cancel₀ (by exact_mod_cast hR.ne') h
  refine ⟨H ∘ β, hH.continuous.comp hβ, hH.injective.comp hβi, ?_, ?_⟩
  · rw [hfront, range_comp]
    congr 1
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      simp [β, abs_of_pos hR]
    · intro hz
      have hz' : ‖z‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      let w : Circle := ⟨z / (R : ℂ), by
        change z / (R : ℂ) ∈ Metric.sphere 0 1
        simp [hz', abs_of_pos hR, hR.ne']⟩
      obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective w
      rw [AddCircle.homeomorphCircle_apply] at ht
      refine ⟨t, ?_⟩
      simp [β, ht, w, div_eq_mul_inv, mul_left_comm, hR.ne']
  · intro t
    let α : ℝ → S := fun s => sphereFinite (β (s : AddCircle (1 : ℝ)))
    have hα : Continuous α := D12Complex.continuous_sphereFinite.comp
      (hβ.comp (AddCircle.continuous_mk' 1))
    have ha (s : ℝ) : chart (M := .sphere) .finite (α s) =
        (R : ℂ) * Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := by
      change D12Complex.finiteCoordinate (D12Complex.sphereFinite (β (s : AddCircle (1 : ℝ)))) = _
      rw [D12Complex.finiteCoordinate_sphereFinite]
      simp [β, AddCircle.toCircle_apply_mk, Circle.coe_exp]
    have han : AnalyticAt ℝ (fun s => chart (M := .sphere) .finite (α s)) t := by
      simp_rw [ha]
      have hlinear : AnalyticAt ℝ (fun s : ℝ => (2 * Real.pi : ℝ) * s) t :=
        analyticAt_const.mul analyticAt_id
      have harg : AnalyticAt ℝ (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I) t :=
        ((Complex.ofRealCLM.analyticAt _).comp hlinear).mul analyticAt_const
      exact analyticAt_const.mul (analyticAt_cexp.restrictScalars.comp harg)
    have hd : deriv (fun s => chart (M := .sphere) .finite (α s)) t ≠ 0 := by
      simp_rw [ha]
      have hf : HasDerivAt (fun s : ℝ => ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I)
          (((2 * Real.pi : ℝ) : ℂ) * Complex.I) t :=
        ((hasDerivAt_const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I
      rw [(hf.cexp.const_mul (R : ℂ)).deriv]
      exact mul_ne_zero (by exact_mod_cast hR.ne') (mul_ne_zero
        (Complex.exp_ne_zero _) (mul_ne_zero (by exact_mod_cast (by positivity : 0 < 2 * Real.pi).ne')
          Complex.I_ne_zero))
    obtain ⟨c, hc⟩ := sphere_chart (e (α t))
    have hs : α t ∈ (chart (M := .sphere) .finite).source := OnePoint.coe_ne_infty _
    have hh : SphereHolomorphicOn univ e := hg ▸ rat_holomorphic g
    refine ⟨c, hc, analytic_chart_curve hh hα.continuousAt (mem_univ _) hs hc han, ?_⟩
    change deriv (fun s => chart (M := .sphere) c (e (α s))) t ≠ 0
    rw [deriv_chart_curve hh hα.continuousAt (mem_univ _) hs hc han.differentiableAt]
    apply mul_ne_zero _ hd
    intro hzero
    have hnon := Proper.sphere_componentwiseNonconstant (hg ▸ (rat_data g).2.2)
    have hcrit := (Germs.derivative_order (M := .sphere) (N := .sphere) .finite c hh hnon (mem_univ _) hs hc).2.mpr hzero
    exact (not_lt_of_ge (hg ▸ rat_localDegree_le g (α t))) hcrit.2


private theorem iterate_add_eq {d : ℕ} (f : Rat d) (i j : ℕ) :
    ratIterate f (i + j) = ratIterate f i ∘ ratIterate f j :=
  Function.iterate_add _ _ _

private theorem iterate_mark {d N : ℕ} (f : Rat d) (y : Fin (N + 1) → S)
    (hstep : ∀ j : Fin N, f.val (y j.succ) = y j.castSucc) (j : Fin (N + 1)) :
    ratIterate f j.val (y j) = y 0 := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih =>
    change ratIterate f (j.val + 1) (y j.succ) = y 0
    rw [iterate_add_eq, comp_apply]
    change ratIterate f j.val (f.val (y j.succ)) = y 0
    rw [hstep j]
    exact ih

theorem historyBallAnalyticArrows : historyBallAnalyticArrows_type := by
  intro d N f p r y hr hrπ hy hstep hav
  let B := sphericalDisk p r
  let D := fun i : Fin (N + 1) => historyBallPullback f p r i.val (y i)
  change D 0 = B ∧ (∀ i, y i ∈ D i ∧ BranchdefsSpec.IsAnalyticBorderedDomain (D i)) ∧ _
  have hB := (ball_simplyConnected p hr hrπ).isPathConnected.isConnected
  have hBo := sphericalDisk_open p r
  have hBa := ball_analytic_boundary p hr hrπ
  have hymem (i : Fin (N + 1)) : ratIterate f i.val (y i) ∈ B :=
    iterate_mark f y hstep i ▸ hy
  have hwhole (i : Fin (N + 1)) :
      IsProperAnalyticBoundaryMap (D i) B (ratIterate f i.val) := by
    obtain ⟨g, hg⟩ := rat_iterate f i.val
    have ha := hav i.val (Nat.le_of_lt_succ i.isLt)
    rw [← hg] at ha
    have hi := hymem i
    rw [← hg] at hi
    simpa only [D, HiPullLossSpec.historyBallPullback, hg] using
      AnalyticBoundary.pullback g hBo hB hBa ha hi
  refine ⟨hB.2.connectedComponentIn hy, fun i => ⟨mem_connectedComponentIn (hymem i),
    (hwhole i).1⟩, ?_⟩
  intro i
  have hi : i.val + 1 ≤ N := i.isLt
  have harr := AnalyticBoundary.iterate_arrow f hBo hB hBa
    (j := 1) (k := i.val + 1) (x := y i.succ) (by omega) (hymem i.succ)
    (hav _ hi) (hav _ (by omega))
  have harr' : IsProperAnalyticBoundaryMap (D i.succ) (D i.castSucc) f.val := by
    simpa only [Nat.add_sub_cancel, hstep i, D, HiPullLossSpec.historyBallPullback, Fin.val_succ,
      Fin.val_castSucc, show ratIterate f 1 = f.val from Function.iterate_one _] using harr
  refine ⟨harr', Set.disjoint_left.mpr ?_⟩
  intro z hz hcrit
  obtain ⟨g, hg⟩ := rat_iterate f (i.val + 1)
  obtain ⟨k, hk⟩ := rat_iterate f i.val
  have hgH : Holomorphic (M := .sphere) (N := .sphere) univ
      (ratIterate f (i.val + 1)) := hg ▸ rat_holomorphic g
  have hgb := AnalyticBoundary.boundary_maps_to (hwhole i.succ) (subset_univ _) hgH
    (fun _ _ => rfl) hz
  have hgdeg := regular_preimage_degree hgH
    (Proper.sphere_componentwiseNonconstant (hg ▸ (rat_data g).2.2)) (hav _ hi) hgb
  have hkn := Proper.sphere_componentwiseNonconstant (hk ▸ (rat_data k).2.2)
  have hkH : Holomorphic (M := .sphere) (N := .sphere) univ
      (ratIterate f i.val) := hk ▸ rat_holomorphic k
  have hcomp := Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere) (rat_holomorphic f) hkH (mapsTo_univ _ _)
    (Proper.sphere_componentwiseNonconstant (rat_data f).2.2) hkn (mem_univ z)
  have he : ratIterate f i.val ∘ f.val = ratIterate f (i.val + 1) := by
    rw [iterate_add_eq, show ratIterate f 1 = f.val from Function.iterate_one _]
  rw [he] at hcomp
  have hdvd : localDegree f.val z ∣ 1 := ⟨_, hgdeg.symm.trans hcomp⟩
  exact (not_lt_of_ge (Nat.eq_one_of_dvd_one hdvd).le) hcrit.2

private theorem thick_subfamily {𝒜 ℬ : Set (Set S)} (h : IsUniformlyThick ℬ)
    (hs : 𝒜 ⊆ ℬ) : IsUniformlyThick 𝒜 := by
  obtain ⟨⟨σ, hσ, ho⟩, l, u, hl, hu, hc⟩ := h
  exact ⟨⟨σ, hσ, fun V hV => ho V (hs hV)⟩, l, u, hl, hu, fun V hV => hc V (hs hV)⟩

private theorem thick_union {𝒜 ℬ : Set (Set S)} (ha : IsUniformlyThick 𝒜)
    (hb : IsUniformlyThick ℬ) : IsUniformlyThick (𝒜 ∪ ℬ) := by
  obtain ⟨⟨σ, hσ, ho⟩, l, u, hl, hu, hc⟩ := ha
  obtain ⟨⟨τ, hτ, hp⟩, m, v, hm, hv, hd⟩ := hb
  refine ⟨⟨min σ τ, lt_min hσ hτ, ?_⟩, min l m, max u v, lt_min hl hm,
    hu.trans_le (le_max_left _ _), ?_⟩
  · rintro V (hV | hV)
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := ho V hV
      exact ⟨a, ha, b, hb, c, hc, (min_le_left _ _).trans hab,
        (min_le_left _ _).trans hac, (min_le_left _ _).trans hbc⟩
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := hp V hV
      exact ⟨a, ha, b, hb, c, hc, (min_le_right _ _).trans hab,
        (min_le_right _ _).trans hac, (min_le_right _ _).trans hbc⟩
  · have bound {V : Set S} {a b : ℝ} (hl' : min l m ≤ a)
        (hu' : b ≤ max u v) (h : IsOpen V ∧ ∀ x ∈ V,
          a * coveringRadius V x ≤ CoverdefsSpec.boundaryDistance V x ∧
          CoverdefsSpec.boundaryDistance V x ≤ b * coveringRadius V x) :
        IsOpen V ∧ ∀ x ∈ V,
          min l m * coveringRadius V x ≤ CoverdefsSpec.boundaryDistance V x ∧
          CoverdefsSpec.boundaryDistance V x ≤ max u v * coveringRadius V x := by
      refine ⟨h.1, fun x hx => ?_⟩
      have hr : 0 ≤ coveringRadius V x := by
        unfold CoverdefsSpec.coveringRadius
        split
        · exact derivativeNorm_nonneg (M := .plane) (N := .sphere) _ _
        · exact le_rfl
      exact ⟨(mul_le_mul_of_nonneg_right hl' hr).trans (h.2 x hx).1,
        (h.2 x hx).2.trans (mul_le_mul_of_nonneg_right hu' hr)⟩
    rintro V (hV | hV)
    · exact bound (min_le_left _ _) (le_max_left _ _) (hc V hV)
    · exact bound (min_le_right _ _) (le_max_right _ _) (hd V hV)

theorem historyBallPullbacksThick : historyBallPullbacksThick_type := by
  classical
  intro d f U hd hU
  let 𝒟 := {D | ∃ (p : S) (r : ℝ) (i : ℕ) (x : S),
    0 < r ∧ r < Real.pi / 2 ∧ sphericalDisk p r ⊆ U 0 ∧
    ratIterate f i x ∈ sphericalDisk p r ∧ D = historyBallPullback f p r i x}
  change IsUniformlyThick (𝒟 ∪ {Y | ∃ D ∈ 𝒟, ∃ j : ℕ, ∃ z ∈ D ∩ U j,
    Y = connectedComponentIn (D ∩ U j) z})
  obtain ⟨σ, hσ, homit⟩ := hU.2.2.1
  have hD : IsUniformlyThick 𝒟 := by
    apply thick_subfamily (en_pullthick hd f (range U) hU.2.2 σ hσ)
    rintro D ⟨p, r, i, x, hr, hrπ, hB, hx, rfl⟩
    refine ⟨_, i, x, sphericalDisk_open p r, Or.inr (ball_simplyConnected p hr hrπ), hx, rfl, ?_⟩
    intro j hj
    have hsub : ratIterate f j '' historyBallPullback f p r i x ⊆ U (i - j) := by
      rintro _ ⟨z, hz, rfl⟩
      have hm := connectedComponentIn_subset _ _ hz
      change ratIterate f i z ∈ sphericalDisk p r at hm
      rw [hU.2.1 (i - j)]
      change ratIterate f (i - j) (ratIterate f j z) ∈ U 0
      rw [← comp_apply (f := ratIterate f (i - j)), ← iterate_add_eq, Nat.sub_add_cancel hj]
      exact hB hm
    obtain ⟨a, ha, b, hb, c, hc, hs⟩ := homit _ (mem_range_self (i - j))
    exact ⟨a, fun h => ha (hsub h), b, fun h => hb (hsub h), c, fun h => hc (hsub h), hs⟩
  let 𝒜 := 𝒟 ∪ range U
  let ℬ := {V | ∃ W ∈ 𝒜, ∃ x ∈ W, V = connectedComponentIn W x} ∪
    {V | ∃ F : Finset (Set S), F.Nonempty ∧ (↑F : Set (Set S)) ⊆ 𝒜 ∧ V = ⋂ W ∈ F, W}
  have hℬ : IsUniformlyThick ℬ := enThick_stable (thick_union hD hU.2.2)
  have hInter : IsUniformlyThick {V | ∃ D ∈ 𝒟, ∃ j : ℕ, V = D ∩ U j} := by
    apply thick_subfamily hℬ
    rintro V ⟨D, hD, j, rfl⟩
    refine Or.inr ⟨{D, U j}, by simp, ?_, by simp⟩
    intro W hW
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hW
    rcases hW with rfl | rfl
    · exact Or.inl hD
    · exact Or.inr (mem_range_self j)
  refine thick_union hD (thick_subfamily (enThick_stable hInter) ?_)
  rintro Y ⟨D, hD, j, z, hz, rfl⟩
  exact Or.inl ⟨D ∩ U j, ⟨D, hD, j, rfl⟩, z, hz, rfl⟩

private theorem rat_derivative_pos {d : ℕ} (f : Rat d) {x : S}
    (hx : x ∉ criticalSet univ f.val) : 0 < sphereSphericalDeriv f.val x := by
  obtain ⟨c, hc⟩ := sphere_chart x
  obtain ⟨e, he⟩ := sphere_chart (f.val x)
  have hh := rat_holomorphic f
  have hn := Proper.sphere_componentwiseNonconstant (rat_data f).2.2
  have hder := (Germs.derivative_order (M := .sphere) (N := .sphere) c e hh hn (mem_univ x) hc he).2
  have hnz : deriv (coordinateMap (M := .sphere) (N := .sphere) c e f.val) (chart (M := .sphere) c x) ≠ 0 :=
    fun h => hx (hder.mpr h)
  change 0 < derivativeNorm (M := .sphere) (N := .sphere) f.val x
  rw [Germs.derivative_norm_in_charts (M := .sphere) (N := .sphere) c e hh (mem_univ x) hc he]
  apply div_pos (mul_pos (norm_pos_iff.mpr hnz) _) _
  all_goals change 0 < DiskSpec.sphericalDensity _; unfold DiskSpec.sphericalDensity; positivity

private theorem rational_quadratic_loss {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    {V W : Set S} (hp : IsProperAnalyticBoundaryMap V W f.val)
    {x : S} (hx : x ∈ V) (hxr : x ∉ criticalSet univ f.val) :
    let L := -Real.log (sphereSphericalDeriv f.val x * coveringRadius V x /
      coveringRadius W (f.val x))
    0 ≤ L ∧ L ≤ ((d : ℝ) - 1)^2 * ∑ᶠ c : criticalSet V f.val, sphereGreen V x c ^ 2 := by
  classical
  let p := f.val
  let L := -Real.log (sphereSphericalDeriv p x * coveringRadius V x / coveringRadius W (p x))
  change 0 ≤ L ∧ L ≤ ((d : ℝ) - 1)^2 * ∑ᶠ c : criticalSet V p, sphereGreen V x c ^ 2
  have hxV : x ∉ criticalSet V p := fun h => hxr ⟨mem_univ x, h.2⟩
  obtain ⟨ha, hb, hc⟩ := loss_one hp x hx
  have heL : hyperbolicDerivativeLoss V W p x = (L : EReal) := by
    unfold hyperbolicDerivativeLoss
    rw [ite_eq_right hxV]
    exact (EReal.coe_neg _).symm
  rw [heL] at ha hb
  refine ⟨EReal.coe_nonneg.mp ha, ?_⟩
  have hq := hb.trans ((le_min_iff.mp hc).2)
  let C := (AnalyticBoundary.finite_critical_set hp).toFinset
  let k := totalRamification V p
  let G : S → ℝ := sphereGreen V x
  have hC (c : S) : c ∈ C ↔ c ∈ criticalSet V p := Set.Finite.mem_toFinset _
  have hk : k = ∑ c ∈ C, ramificationOrder p c :=
    finite_sum_subtype (AnalyticBoundary.finite_critical_set hp) _
  have hsum :
      (∑ᶠ c : criticalSet V p,
        (ramificationOrder p c : ℝ≥0∞) * sphereGreenExtended V x c ^ 2) =
      ENNReal.ofReal (∑ c ∈ C, (ramificationOrder p c : ℝ) * G c ^ 2) := by
    rw [finite_sum_subtype (AnalyticBoundary.finite_critical_set hp)
      (fun c => (ramificationOrder p c : ℝ≥0∞) * sphereGreenExtended V x c ^ 2),
      ENNReal.ofReal_sum_of_nonneg (fun c hc => by positivity)]
    apply Finset.sum_congr rfl
    intro c hc
    have hne : c ≠ x := fun h => hxV (h ▸ (hC c).mp hc)
    have hg : sphereGreenExtended V x c = ENNReal.ofReal (G c) := sphereGreenExtended_of_ne hne
    rw [hg,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (green_nonnegative V x c)]
  have hnon : 0 ≤ (∑ c ∈ C, (ramificationOrder p c : ℝ) * G c ^ 2) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hq' : L ≤ (k : ℝ) / 2 * ∑ c ∈ C, (ramificationOrder p c : ℝ) * G c ^ 2 := by
    change (L : EReal) ≤ (((k : ℝ≥0∞) / 2 *
      ∑ᶠ c : criticalSet V p, (ramificationOrder p c : ℝ≥0∞) *
        sphereGreenExtended V x c ^ 2 : ℝ≥0∞) : EReal) at hq
    rw [hsum, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_mul (by positivity), EReal.coe_ennreal_ofReal,
      max_eq_left (by positivity)] at hq
    exact EReal.coe_le_coe_iff.mp hq
  obtain ⟨F, hF, htotal⟩ := rat_total_ramification hd f
  have hkd : k ≤ 2 * d - 2 := by
    rw [hk, ← htotal]
    exact Finset.sum_le_sum_of_subset (fun c hc => (hF c).mpr ⟨mem_univ c, ((hC c).mp hc).2⟩)
  have hdk : (k : ℝ) / 2 ≤ (d : ℝ) - 1 := by
    have hh : k + 2 ≤ 2 * d := by omega
    have hreal : (k : ℝ) + 2 ≤ 2 * d := by exact_mod_cast hh
    linarith
  have hd₀ : 0 ≤ (d : ℝ) - 1 := by exact sub_nonneg.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have hweighted : (∑ c ∈ C, (ramificationOrder p c : ℝ) * G c ^ 2) ≤
      ((d : ℝ) - 1) * ∑ c ∈ C, G c ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c hc
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have hm : localDegree p c ≤ d := rat_localDegree_le f c
    have hn : ramificationOrder p c + 1 ≤ d := by
      change localDegree p c - 1 + 1 ≤ d
      omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast hn)
  rw [finite_sum_subtype (AnalyticBoundary.finite_critical_set hp) (fun c => G c ^ 2)]
  calc
    L ≤ (k : ℝ) / 2 * ∑ c ∈ C, (ramificationOrder p c : ℝ) * G c ^ 2 := hq'
    _ ≤ ((d : ℝ) - 1) * (((d : ℝ) - 1) * ∑ c ∈ C, G c ^ 2) :=
      mul_le_mul hdk hweighted hnon hd₀
    _ = _ := by ring

theorem historyPullbackWidthLoss : historyPullbackWidthLoss_type := by
  intro d N f D y hd hy hstep hproper i hregular
  let w := fun j : Fin (N + 1) =>
    coveringRadius (D j) (y j) * sphereSphericalDeriv (ratIterate f j.val) (y j)
  change 0 < w i.castSucc ∧ 0 < w i.succ ∧ 0 ≤ Real.log (w i.castSucc / w i.succ) ∧
    Real.log (w i.castSucc / w i.succ) ≤ ((d : ℝ) - 1)^2 *
      ∑ᶠ c : criticalSet (D i.succ) f.val, sphereGreen (D i.succ) (y i.succ) c ^ 2
  have hchain (j : Fin N) :
      sphereSphericalDeriv (ratIterate f j.succ.val) (y j.succ) =
        sphereSphericalDeriv (ratIterate f j.castSucc.val) (y j.castSucc) *
          sphereSphericalDeriv f.val (y j.succ) := by
    obtain ⟨g, hg⟩ := rat_iterate f j.val
    have hh : Holomorphic (M := .sphere) (N := .sphere) univ (ratIterate f j.val) :=
      hg ▸ rat_holomorphic g
    have h := Germs.derivative_norm_comp (M := .sphere) (N := .sphere) (P := .sphere)
      (rat_holomorphic f) hh (mapsTo_univ _ _)
      (mem_univ (y j.succ))
    change sphereSphericalDeriv (ratIterate f j.val ∘ f.val) (y j.succ) =
      sphereSphericalDeriv (ratIterate f j.val) (f.val (y j.succ)) *
        sphereSphericalDeriv f.val (y j.succ) at h
    rw [hstep j] at h
    simpa only [Fin.val_succ, Fin.val_castSucc, iterate_add_eq,
      show ratIterate f 1 = f.val from Function.iterate_one _] using h
  have hpos (j : Fin (N + 1)) (hji : j.val ≤ i.succ.val) :
      0 < sphereSphericalDeriv (ratIterate f j.val) (y j) := by
    induction j using Fin.induction with
    | zero =>
      change 0 < sphereSphericalDeriv id (y 0)
      rw [sphereSphericalDeriv_id]
      exact one_pos
    | succ j ih =>
      rw [hchain j]
      exact mul_pos (ih (by simpa using Nat.le_of_succ_le hji))
        (rat_derivative_pos f (hregular j (show j.val ≤ i.val from Nat.le_of_succ_le_succ hji)))
  have hp := hproper i
  have hR₁ := radius_pos (LossCurvature.analyticBordered_hyperbolic hp.1) (hy i.succ)
  have hR₀ := radius_pos (LossCurvature.analyticBordered_hyperbolic hp.2.1) (hy i.castSucc)
  have hP₀ := hpos i.castSucc (by simp)
  have hP₁ := hpos i.succ le_rfl
  have hdf := rat_derivative_pos f (hregular i le_rfl)
  have hlog : Real.log (w i.castSucc / w i.succ) =
      -Real.log (sphereSphericalDeriv f.val (y i.succ) * coveringRadius (D i.succ) (y i.succ) /
        coveringRadius (D i.castSucc) (f.val (y i.succ))) := by
    rw [← Real.log_inv, hstep i]
    congr 1
    dsimp only [w]
    rw [hchain i]
    field_simp [hR₀.ne', hR₁.ne', hP₀.ne', hdf.ne']
  refine ⟨mul_pos hR₀ hP₀, mul_pos hR₁ hP₁, ?_⟩
  rw [hlog]
  exact rational_quadratic_loss f hd hp (hy i.succ) (hregular i le_rfl)

end YeChenII
