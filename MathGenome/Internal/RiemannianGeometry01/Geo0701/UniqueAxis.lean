import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.UniqueAxis
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ConnectorConvexity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteLocalIsometry
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Convex.Jensen

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.UniqueAxis

open SmoothManifolds.AtlasData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.LeviCivitaData
  P202.CompleteExponentialData P202.KillingHopfData P202.SecondVariationData
  P202.CurveConnectionData
open P202.Geometry
open Specs.Geo0701.GeodesicLines Specs.Geo0701.ConnectorConvexity Specs.Geo0701.UniqueAxis
  Specs.Geo0701.HadamardConnectors
open Set
open D13Unified (OpenTimeInterval)

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

theorem iterateDisplacement : iterateDisplacementType.{u} := by
  intro n M _ _ S g A hA x y j
  let d := lengthDistance g
  let f : M → M := A
  have hi (k : ℕ) : d (f^[k] x) (f^[k] y) = d x y := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact (hA.2.2 (f^[k] x) (f^[k] y)).trans ih
  have tri := CompleteExponentialMinimizers.lengthDistance_triangle g
  have symm := CompleteExponentialMinimizers.lengthDistance_comm g
  have h₁ := tri x y (f^[j] x)
  have h₂ := tri y (f^[j] y) (f^[j] x)
  have h₃ := tri y x (f^[j] y)
  have h₄ := tri x (f^[j] x) (f^[j] y)
  change |d x (f^[j] x) - d y (f^[j] y)| ≤ 2 * d x y
  rw [symm y x] at h₃
  rw [show lengthDistance g (f^[j] y) (f^[j] x) = lengthDistance g x y from
    (symm (f^[j] y) (f^[j] x)).trans (hi j)] at h₂
  rw [show lengthDistance g (f^[j] x) (f^[j] y) = lengthDistance g x y from hi j] at h₄
  dsimp only [d]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem translationLength : translationLengthType.{u} := by
  intro n M _ _ S g C hC A hA q r hq hr a b ha hb hqa hrb
  have displacement (p : ℝ → Phase S) (hp : isUnitLineValue g C hC p)
      (c : ℝ) (hc : 0 < c)
      (hpc : ∀ t, A (linePositionValue p t) = linePositionValue p (t + c))
      (j : ℕ) :
      lengthDistance g (linePositionValue p 0) ((A : M → M)^[j] (linePositionValue p 0)) =
        (j : ℝ) * c := by
    have hiter (k : ℕ) :
        (A : M → M)^[k] (linePositionValue p 0) = linePositionValue p ((k : ℝ) * c) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, hpc, Nat.cast_succ, add_mul, one_mul]
    rw [hiter]
    change lengthDistance g (p 0).1 (p ((j : ℝ) * c)).1 = _
    rw [hp.2.2, sub_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) hc.le)]
  by_contra hab
  have hpos : 0 < |a - b| := abs_pos.mpr (sub_ne_zero.mpr hab)
  let D := 2 * lengthDistance g (linePositionValue q 0) (linePositionValue r 0)
  obtain ⟨j, hj⟩ := exists_nat_gt (D / |a - b|)
  have hlt : D < (j : ℝ) * |a - b| := (div_lt_iff₀ hpos).mp hj
  have hbound := iterateDisplacement g A hA (linePositionValue q 0) (linePositionValue r 0) j
  rw [displacement q hq a ha hqa, displacement r hr b hb hrb, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg j)] at hbound
  exact (not_lt_of_ge hbound) hlt

private theorem convex_periodic_constant {f : ℝ → ℝ} {c : ℝ}
    (hf : ConvexOn ℝ univ f) (hc : 0 < c) (hp : Function.Periodic f c) (x y : ℝ) :
    f x = f y := by
  have hle (x y : ℝ) : f y ≤ f x := by
    obtain ⟨j, hj⟩ := exists_nat_ge (|y - x| / c)
    have hj' : |y - x| ≤ (j : ℝ) * c := (div_le_iff₀ hc).mp hj
    have hy : y ∈ Icc (x - (j : ℝ) * c) (x + (j : ℝ) * c) := by
      have hh := abs_le.mp hj'
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
    simpa only [hp.sub_nat_mul_eq j, (hp.nat_mul j) x, max_self] using
      hf.le_max_of_mem_Icc (mem_univ _) (mem_univ _) hy
  exact le_antisymm (hle y x) (hle x y)

private theorem global_initial_unique (C : Connection (tangentBundle S))
    {p q : ℝ → Phase S} (hp : IsGeodesicOn S C univ p)
    (hq : IsGeodesicOn S C univ q) (hinit : p 0 = q 0) (t : ℝ) : p t = q t := by
  obtain ⟨I, r, hr⟩ := C0105.maximal_exists S C (p 0)
  have hp' := hr.2.2.2 OpenTimeInterval.whole p (mem_univ (0 : ℝ)) rfl hp
  have hq' := hr.2.2.2 OpenTimeInterval.whole q (mem_univ (0 : ℝ)) hinit.symm hq
  exact (hp'.2 (mem_univ t)).symm.trans (hq'.2 (mem_univ t))

private theorem line_range_of_tangent (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    {p q : ℝ → Phase S} (hp : IsGeodesicOn S C univ p)
    (hq : isUnitLineValue g C hC q) (b c : ℝ)
    (hinit : q 0 = (⟨(p b).1, c • (p b).2⟩ : Phase S)) :
    range (linePositionValue q) = range (linePositionValue p) := by
  have hc : c ≠ 0 := by
    intro hc
    have hh := hq.2.1 0
    rw [hinit, hc, zero_smul, SmoothMetrics.tangentNorm_zero] at hh
    exact zero_ne_one hh
  have hgeo : IsGeodesicOn S C univ (affineCurve S p c b) := by
    simpa only [affineDomain, mem_univ, ofPred_true] using
      C0105.affine_geodesic S C univ p c b hp
  have hinit' : q 0 = affineCurve S p c b 0 := by
    have htime : c * 0 + b = b := by simp
    exact hinit.trans
      (congrArg (fun s => (⟨(p s).1, c • (p s).2⟩ : Phase S)) htime).symm
  have heq (t : ℝ) : (q t).1 = (p (c * t + b)).1 := by
    have h := global_initial_unique C hq.1 hgeo hinit' t
    have hposition := congrArg (fun w : Phase S => w.1) h
    exact hposition
  apply Set.Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨c * t + b, (heq t).symm⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨(t - b) / c, ?_⟩
    change (q ((t - b) / c)).1 = (p t).1
    rw [heq, mul_div_cancel₀ _ hc, sub_add_cancel]

theorem uniqueImage : uniqueImageType.{u} := by
  intro n M _ _ _ S g C hC R hR hK hc A q r hq hr
  obtain ⟨hA, hq, a, ha, hshiftq⟩ := hq
  obtain ⟨_, hr, b, hb, hshiftr⟩ := hr
  have hab := translationLength g C hC A hA q r hq hr a b ha hb hshiftq hshiftr
  subst b
  obtain ⟨F, hF⟩ := C0105.family_exists S C
  obtain ⟨L, hL, hlines⟩ := ConnectorConvexity.convexity S g C hC R hR hK hc F hF
  obtain ⟨_, hconv, hvar⟩ := hlines q r hq hr
  let f := halfSquaredDistance g q r
  have hperiod : Function.Periodic f a := by
    intro t
    change lengthDistance g (q (t + a)).1 (r (t + a)).1 ^ 2 / 2 = _
    have hq' : A (q t).1 = (q (t + a)).1 := hshiftq t
    have hr' : A (r t).1 = (r (t + a)).1 := hshiftr t
    rw [← hq', ← hr', hA.2.2]
    rfl
  have hf (t : ℝ) : f t = f 0 := convex_periodic_constant hconv ha hperiod t 0
  by_cases hzero : f 0 = 0
  · have heq (t : ℝ) : (q t).1 = (r t).1 := by
      apply (CompleteExponentialMinimizers.lengthDistance_eq_zero_iff g _ _).mp
      have h := (hf t).trans hzero
      change lengthDistance g (q t).1 (r t).1 ^ 2 / 2 = 0 at h
      by_contra hd
      linarith [sq_pos_of_ne_zero hd]
    exact congrArg Set.range (funext heq)
  have hpos : 0 < f 0 := lt_of_le_of_ne (by unfold f halfSquaredDistance; positivity) (Ne.symm hzero)
  have hfconst : f = fun _ => f 0 := funext hf
  have hderiv : deriv (deriv f) 0 = 0 := by rw [hfconst]; simp
  obtain ⟨_, ⟨cq, hcq⟩, ⟨cr, hcr⟩⟩ := (hvar 0).2 hderiv hpos
  let w := L ((q 0).1, (r 0).1)
  let p := F.curve w
  let σ := connector F L (q 0).1 (r 0).1
  have hσ : (fun s => connectorVariation F L q r 0 (0, s)) = σ := by
    funext s
    simp only [connectorVariation, zero_add, σ]
  have hwhole := MetricGeodesicCompleteness.metric_complete_geodesically_complete
    S g C hC hc w (F.interval w) p (hF w)
  have hp : IsGeodesicOn S C univ p := by
    rw [← hwhole]
    exact (hF w).2.2.1
  have hT (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : segmentTangent S σ 0 1 s = (p s).2 := by
    apply CurveCovariantDerivative.velocity_unique hs (uniqueDiffOn_Icc zero_lt_one s hs)
    · exact FirstVariation.segmentVelocity_spec (hL.affine (q 0).1 (r 0).1).1 zero_lt_one hs
    · obtain ⟨hcont, e, he, hes, hd⟩ :=
        CurveCovariantDerivative.ordinary_velocity_iff.mp (hp s (mem_univ s)).1
      exact ⟨hcont.continuousWithinAt, e, he, hes, hd.hasDerivWithinAt⟩
  have phase_eq (s c : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      (⟨connectorVariation F L q r 0 (0, s),
        c • segmentTangent S (fun t => connectorVariation F L q r 0 (0, t)) 0 1 s⟩ : Phase S) =
      ⟨(p s).1, c • (p s).2⟩ := by
    calc
      _ = (⟨σ s, c • segmentTangent S σ 0 1 s⟩ : Phase S) :=
        congrArg (fun γ : ℝ → M => (⟨γ s, c • segmentTangent S γ 0 1 s⟩ : Phase S)) hσ
      _ = _ := congrArg (fun v => (⟨(p s).1, c • v⟩ : Phase S)) (hT s hs)
  have hcq' := hcq.trans (phase_eq 0 cq (by simp))
  have hcr' := hcr.trans (phase_eq 1 cr (by simp))
  exact (line_range_of_tangent g C hC hp hq 0 cq hcq').trans
    (line_range_of_tangent g C hC hp hr 1 cr hcr').symm

theorem centralizer : centralizerType.{u} := by
  intro n M _ _ _ S g C hC R hR hK hc A B hB hcomm q hq
  let r := CompleteLocalIsometry.mapPhase g g B hB.1 q
  have hr : isPositiveAxisValue g C hC A r := by
    obtain ⟨hA, hline, a, ha, hshift⟩ := hq
    refine ⟨hA, ⟨?_, ?_, ?_⟩, a, ha, ?_⟩
    · exact CompleteLocalIsometry.localIsometry_geodesic g g B hB.1 C C hC hC hline.1
    · intro t
      obtain ⟨L, hL, hmetric⟩ := hB.1.2
      have heq : SmoothManifolds.differential S S B hB.1.1.1 (q t).1 = L (q t).1 :=
        (SmoothManifolds.differential_exists S S B hB.1.1.1 (q t).1).unique
          (SmoothManifolds.differential_spec S S B hB.1.1.1 (q t).1) (hL (q t).1)
      change tangentNorm g (B (q t).1)
        (SmoothManifolds.differential S S B hB.1.1.1 (q t).1 (q t).2) = 1
      rw [heq, tangentNorm, hmetric]
      exact hline.2.1 t
    · intro s t
      exact (hB.2.2 (q s).1 (q t).1).trans (hline.2.2 s t)
    · intro t
      change A (B (q t).1) = B (q (t + a)).1
      rw [hcomm, hshift]
  have himage := uniqueImage S g C hC R hR hK hc A r q hr hq
  refine ⟨⟨r, hr, fun _ => rfl⟩, ?_⟩
  exact (Set.range_comp B (linePositionValue q)).symm.trans himage

end Geo0701.UniqueAxis
