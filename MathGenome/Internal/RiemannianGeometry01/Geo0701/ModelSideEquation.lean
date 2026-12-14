import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelSideEquation
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ModelHinge
import MathGenome.Internal.RiemannianGeometry01.Geo0701.TriangleData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.HopfRinow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

set_option autoImplicit false

noncomputable section

open Filter Set
open scoped ENNReal Topology

namespace Geo0701.ModelSideEquation

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.SpaceFormData P202.HyperboloidData P202.ModelPolarData P202.MetricData
  P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.HopfRinowData
  P202.CompleteExponentialData P202.Geometry
open Specs.Geo0701.ModelSideEquation
open Specs.Geo0701.ModelHinge (IsUnitRay CosineLaw HingeGeometry)
open ModelIdentities
open ModelFunctions (s m b)

universe u

private abbrev dc (k t : ℝ) : ℝ := deriv (s k) t

private theorem companion_eq (k t : ℝ) : dc k t = 1 - k * m k t :=
  (hasDerivAt_deriv_m k t).deriv.symm.trans (hasDerivAt_deriv_m_one_sub k t).deriv

private theorem s_flat (t : ℝ) : s 0 t = t := by
  simp [P202.ConstantCurvaturePolarData.s]

private theorem m_flat (t : ℝ) : m 0 t = t ^ 2 / 2 := by
  let f := fun x => m 0 x - x ^ 2 / 2
  have hf (x : ℝ) : HasDerivAt f 0 x := by
    have hpoly : HasDerivAt (fun y : ℝ => y ^ 2 / 2) x x := by
      convert ((hasDerivAt_id x).pow 2).div_const 2 using 1
      · rfl
      · norm_num
    have h := (hasDerivAt_m 0 x).sub hpoly
    rw [s_flat, sub_self] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun x => (hf x).differentiableAt)
    (fun x => (hf x).deriv) t 0
  simpa [f, m_zero, sub_eq_zero] using h

private theorem cosineLaw_to_formula {k a t β e : ℝ}
    (h : CosineLaw k a t β e) :
    m k e = m k a + dc k a * m k t - s k a * s k t * Real.cos β := by
  by_cases hk : k = 0
  · subst k
    rw [CosineLaw, ite_eq_left rfl] at h
    simp only [m_flat, s_flat, companion_eq, zero_mul, sub_zero, one_mul]
    linarith
  · rw [CosineLaw, ite_eq_right hk] at h
    change dc k e = dc k a * dc k t + k * s k a * s k t * Real.cos β at h
    simp only [companion_eq] at h ⊢
    apply mul_left_cancel₀ hk
    linear_combination -h

private theorem solution_first (k a B t : ℝ) :
    HasDerivAt (fun x => m k a + dc k a * m k x - B * s k x)
      (dc k a * s k t - B * dc k t) t := by
  have hs : HasDerivAt (s k) (dc k t) t :=
    (hasDerivAt_s k t).congr_deriv (hasDerivAt_s k t).deriv.symm
  have h :=
    ((hasDerivAt_const t (m k a)).add ((hasDerivAt_m k t).const_mul (dc k a))).sub
      (hs.const_mul B)
  rw [zero_add] at h
  exact h

private theorem solution_second (k a B t : ℝ) :
    HasDerivAt (deriv (fun x => m k a + dc k a * m k x - B * s k x))
      (1 - k * (m k a + dc k a * m k t - B * s k t)) t := by
  have hs : HasDerivAt (s k) (dc k t) t :=
    (hasDerivAt_s k t).congr_deriv (hasDerivAt_s k t).deriv.symm
  rw [show deriv (fun x => m k a + dc k a * m k x - B * s k x) =
    (fun x => dc k a * s k x - B * dc k x) from funext fun x =>
      (solution_first k a B x).deriv]
  have h : HasDerivAt (fun x => dc k a * s k x - B * dc k x)
      (dc k a * dc k t - B * (-k * s k t)) t :=
    (hs.const_mul (dc k a)).sub ((hasDerivAt_deriv_s k t).const_mul B)
  apply h.congr_deriv
  rw [companion_eq k t, companion_eq k a]
  ring

section Geometry

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
  {C : Connection (tangentBundle S)} {x y : M}

open Specs.Geo0701.TriangleData (Side)

private theorem side_extends (hcomplete : GeodesicallyComplete S C)
    (side : Side g C x y) (hL : 0 < side.length) :
    ∃ q : ℝ → Phase S, IsUnitRay g C x side.initialVelocity q ∧
      EqOn q side.phase (Icc 0 side.length) := by
  have hzero : 0 ∈ Icc 0 side.length := ⟨le_rfl, hL.le⟩
  have hphase : side.phase 0 = ⟨x, side.initialVelocity⟩ :=
    Sigma.ext side.start_eq (eqRec_heq side.start_eq (side.phase 0).2).symm
  obtain ⟨J, q, hq⟩ := GeodesicIVP.maximal_exists S g C side.leviCivita
    ⟨x, side.initialVelocity⟩
  have hJ := hcomplete _ _ _ hq
  have hgeo : IsGeodesicOn S C univ q := hJ ▸ hq.2.2.1
  have hmatch : EqOn q side.phase side.domain.carrier :=
    (hq.2.2.2 side.domain side.phase (side.segment_subset hzero) hphase side.geodesic).2
  have hunit (t : ℝ) : tangentNorm g (q t).1 (q t).2 = 1 := by
    have h := GeodesicIVP.constant_speed S g C side.leviCivita
      D13Unified.OpenTimeInterval.whole q hgeo t (mem_univ _) 0 (mem_univ _)
    exact h.trans (by rw [hmatch (side.segment_subset hzero)]; exact side.unit_speed hL 0 hzero)
  exact ⟨q, ⟨hq.2.1, hgeo, hunit⟩, fun _ ht => hmatch (side.segment_subset ht)⟩

private theorem radius_bound [PreconnectedSpace M] (o : M) (side : Side g C x y)
    {t : ℝ} (ht : t ∈ Icc 0 side.length) :
    lengthDistance g o (side.point t) ≤
      (lengthDistance g o x + side.length + lengthDistance g o y) / 2 := by
  have hstart := TriangleData.Side.distanceAlong side (a := 0) (b := t) le_rfl ht.1 ht.2
  have hend := TriangleData.Side.distanceAlong side (a := t) (b := side.length) ht.1 ht.2 le_rfl
  change lengthDistance g (side.point 0) (side.point t) = t - 0 at hstart
  change lengthDistance g (side.point t) (side.point side.length) = side.length - t at hend
  rw [show side.point 0 = x from side.start_eq, sub_zero] at hstart
  rw [show side.point side.length = y from side.end_eq] at hend
  have hleft := CompleteExponentialMinimizers.lengthDistance_triangle g o x (side.point t)
  have hright := CompleteExponentialMinimizers.lengthDistance_triangle g o y (side.point t)
  rw [hstart] at hleft
  rw [CompleteExponentialMinimizers.lengthDistance_comm g y (side.point t), hend] at hright
  linarith

private theorem distance_continuousAt_start [PreconnectedSpace M] (o : M)
    (side : Side g C x y) :
    ContinuousWithinAt (fun t => lengthDistance g o (side.point t)) (Icc 0 side.length) 0 := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0 : ℝ) hε)] with t ht hball
  have hstart := TriangleData.Side.distanceAlong side (a := 0) (b := t) le_rfl ht.1 ht.2
  change lengthDistance g (side.point 0) (side.point t) = t - 0 at hstart
  rw [sub_zero] at hstart
  have hleft := CompleteExponentialMinimizers.lengthDistance_triangle g o (side.point 0) (side.point t)
  have hright := CompleteExponentialMinimizers.lengthDistance_triangle g o (side.point t) (side.point 0)
  rw [hstart] at hleft
  rw [CompleteExponentialMinimizers.lengthDistance_comm g (side.point t) (side.point 0), hstart] at hright
  have htε : t < ε := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg ht.1] using hball
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Geometry

/-- Transfer the cosine law along the actual extensions of the chosen sides. -/
private theorem sideEquation_of_hinge {n : ℕ} {M : Type u} [TopologicalSpace M]
    [PreconnectedSpace M] {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} {k : ℝ}
    (hinge : HingeGeometry k g C) (hcomplete : GeodesicallyComplete S C) :
    SideEquation k g C := by
  intro o x y radial side L a d w hL hper
  have hzero : 0 ∈ Icc 0 L := ⟨le_rfl, hL.le⟩
  change ENNReal.ofReal ((a + L + d L) / 2) < b k at hper
  have hd0 : d 0 = a := by
    change lengthDistance g o (side.phase 0).1 = lengthDistance g x o
    rw [side.start_eq, CompleteExponentialMinimizers.lengthDistance_comm g o x]
  have hdL : d L = lengthDistance g o y := by
    change lengthDistance g o (side.phase (lengthDistance g x y)).1 = _
    rw [side.end_eq]
  have hbound (t : ℝ) (ht : t ∈ Icc 0 L) : ENNReal.ofReal (d t) < b k := by
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (radius_bound o side ht))
    rw [hdL, show a = lengthDistance g o x from
      CompleteExponentialMinimizers.lengthDistance_comm g x o] at hper
    exact hper
  have hnonneg : 0 ≤ a := CompleteExponentialMinimizers.lengthDistance_nonneg g x o
  rcases hnonneg.eq_or_lt with haz | ha
  · have hox : x = o := (CompleteExponentialMinimizers.lengthDistance_eq_zero_iff g x o).1 haz.symm
    have heq : EqOn d id (Icc 0 L) := by
      intro t ht
      have h := TriangleData.Side.distanceAlong side (a := 0) (b := t) le_rfl ht.1 ht.2
      simpa only [d, show side.point 0 = x from side.start_eq, hox, sub_zero, id_eq] using h
    have hw : EqOn w (m k) (Icc 0 L) := fun t ht => congrArg (m k) (heq ht)
    refine ⟨hbound, (contDiff_m k).continuous.continuousOn.congr hw, ?_,
      fun _ => heq, fun h => (h.ne' haz.symm).elim⟩
    intro t ht
    have hlocal : w =ᶠ[𝓝 t] m k := eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hw
    exact (hasDerivAt_deriv_m_one_sub k t).congr_of_eventuallyEq hlocal.deriv |>.congr_deriv
      (by rw [hw ⟨ht.1.le, ht.2.le⟩])
  · have haI : a ∈ Specs.Geo0701.ModelFunctions.comparisonIntervalValue k :=
      (ModelFunctions.mem_comparisonInterval k a).2 ⟨ha, hd0 ▸ hbound 0 hzero⟩
    have hLb : ENNReal.ofReal L < b k := by
      have htri := CompleteExponentialMinimizers.lengthDistance_triangle g x o y
      have hLle : L ≤ (a + L + d L) / 2 := by
        rw [hdL]
        change lengthDistance g x y ≤
          (lengthDistance g x o + lengthDistance g x y + lengthDistance g o y) / 2
        linarith
      exact (ENNReal.ofReal_le_ofReal hLle).trans_lt hper
    obtain ⟨q, hq, hqr⟩ := side_extends hcomplete radial ha
    obtain ⟨r, hr, hrs⟩ := side_extends hcomplete side hL
    let β := Specs.Geo0701.TriangleData.includedAngle radial side ha hL
    let f := fun t => m k a + dc k a * m k t - (s k a * Real.cos β) * s k t
    have hw : EqOn w f (Icc 0 L) := by
      intro t ht
      rcases ht.1.eq_or_lt with he | hpos
      · subst t
        change m k (d 0) = f 0
        simp [f, hd0, s_zero, m_zero]
      have htI : t ∈ Specs.Geo0701.ModelFunctions.comparisonIntervalValue k :=
        (ModelFunctions.mem_comparisonInterval k t).2
          ⟨hpos, (ENNReal.ofReal_le_ofReal ht.2).trans_lt hLb⟩
      have law := (hinge x).2.2 _ _ q r hq hr a haI t htI
      have hqend : (q a).1 = o := (congrArg Sigma.fst (hqr ⟨ha.le, le_rfl⟩)).trans radial.end_eq
      rw [hqend, hrs ht] at law
      have h : m k (d t) = m k a + dc k a * m k t - s k a * s k t * Real.cos β :=
        cosineLaw_to_formula law
      change m k (d t) = f t
      rw [h]
      dsimp only [f]
      ring
    have hf (t : ℝ) := solution_first k a (s k a * Real.cos β) t
    refine ⟨hbound, (continuous_iff_continuousAt.mpr fun t =>
      (hf t).continuousAt).continuousOn.congr hw, ?_, fun h => (ha.ne' h).elim, ?_⟩
    · intro t ht
      have hlocal : w =ᶠ[𝓝 t] f := eventually_of_mem (Icc_mem_nhds ht.1 ht.2) hw
      have h := (solution_second k a (s k a * Real.cos β) t).congr_of_eventuallyEq hlocal.deriv
      change HasDerivAt (deriv w) (1 - k * f t) t at h
      rwa [← hw ⟨ht.1.le, ht.2.le⟩] at h
    · intro _
      change HasDerivWithinAt d (-Real.cos β) (Icc 0 L) 0 ∧ _
      constructor
      · -- Near zero, continuity keeps the distance in the local inverse's domain.
        have hsa := s_pos haI
        have hstrict : HasStrictDerivAt (m k) (s k a) a :=
          (contDiff_m k).contDiffAt.hasStrictDerivAt' (hasDerivAt_m k a) (by simp)
        let inv := hstrict.localInverse (m k) (s k a) a hsa.ne'
        have hinv : HasDerivAt inv (s k a)⁻¹ (w 0) := by
          change HasDerivAt inv (s k a)⁻¹ (m k (d 0))
          rw [hd0]
          exact (hstrict.to_localInverse hsa.ne').hasDerivAt
        have hfirst : HasDerivWithinAt w (-(s k a * Real.cos β)) (Icc 0 L) 0 := by
          have h := (hf 0).hasDerivWithinAt.congr hw (hw hzero)
          simpa only [s_zero, deriv_s_zero, mul_zero, mul_one, zero_sub] using h
        have hcomp := hinv.comp_hasDerivWithinAt 0 hfirst
        have hdcont : Tendsto d (𝓝[Icc 0 L] 0) (𝓝 a) := by
          rw [← hd0]
          exact distance_continuousAt_start o side
        have hinverse : inv ∘ w =ᶠ[𝓝[Icc 0 L] 0] d :=
          hdcont.eventually (hstrict.eventually_left_inverse hsa.ne')
        have hresult := hcomp.congr_of_eventuallyEq_of_mem hinverse.symm hzero
        convert hresult using 1
        field_simp [hsa.ne']
      · intro t ht
        refine (hw ht).trans ?_
        change f t = m k a + dc k a * m k t - s k a * s k t * Real.cos β
        dsimp only [f]
        ring

theorem euclidean : euclideanType := by
  intro n hn G hG
  let := hG.1
  exact sideEquation_of_hinge (ModelHinge.euclidean n hn G hG)
    ((HopfRinow.hopf_rinow G.manifold G.metric G.connection G.leviCivita).1.mp hG.2.2.1)

theorem spherical : sphericalType := by
  intro n hn k hk A B hB
  let := hB.1
  exact sideEquation_of_hinge (ModelHinge.spherical n hn k hk A B hB)
    ((HopfRinow.hopf_rinow B.manifold B.metric B.connection B.leviCivita).1.mp hB.2.2.1)

theorem hyperbolic : hyperbolicType := by
  intro n hn k hk S g C hS hg hC
  have hR : 0 < (Real.sqrt (-k))⁻¹ := inv_pos.mpr (Real.sqrt_pos.2 (neg_pos.mpr hk))
  have hh := ModelHinge.hyperbolic n hn k hk S g C hS hg hC
  let := (HyperboloidModel.topology n _ hR).1
  obtain ⟨chart, hc, hsource, _, hprojection⟩ := hS
  have hacc := HyperboloidModel.hyperboloid_coordinateAcceleration hR S chart hc hsource
    hprojection g hg C hC
  exact sideEquation_of_hinge hh
    (HyperboloidModel.geodesicallyComplete_of_global_geodesics S C
      (HyperboloidModel.global_geodesic_exists_of_coordinateAcceleration hR S chart hc hsource
        hprojection g hg C hacc))

end Geo0701.ModelSideEquation
