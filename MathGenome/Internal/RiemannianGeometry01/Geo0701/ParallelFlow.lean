import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ParallelFlow
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0105
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0109
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.MaximalFlow

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Geo0701.ParallelFlow

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData SmoothManifolds.IntegralCurveData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
  P202.CurveConnectionData P202.ScalarData P202.GeodesicData P202.HopfRinowData
open Specs.Geo0701.ParallelFlow Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem integral_velocity (X : Field S) {I : Set ℝ} (hI : IsOpen I)
    {γ : ℝ → M} (hγ : IsIntegralCurveOn (originalField S X) I γ)
    {t : ℝ} (ht : t ∈ I) :
    HasVelocityWithinAt S γ univ t (X.val (γ t)) := by
  obtain ⟨e, he, hp⟩ := S.smoothStructure.property.1.1 (γ t)
  exact ⟨(hγ.1.continuousAt (hI.mem_nhds ht)).continuousWithinAt,
    e, he, hp, (hγ.2 t ht e he hp).2.hasDerivWithinAt⟩

private theorem geodesic_of_parallel_integral (C : Connection (tangentBundle S))
    (X : Field S) (hX : ∀ Y : Field S, C.cov Y X = 0)
    {I : D13Unified.OpenTimeInterval} {γ : ℝ → M}
    (hγ : IsIntegralCurveOn (originalField S X) I.carrier γ) :
    IsGeodesicOn S C I.carrier (fun t => (⟨γ t, X.val (γ t)⟩ : Phase S)) := by
  intro t ht
  have hvel := integral_velocity X I.isOpen hγ ht
  refine ⟨hvel, ?_⟩
  have h := P202.Geometry.CurveCovariantDerivative.derivative_section_field
    C X X (mem_univ t) hvel
  rw [hX X] at h
  exact h

/-- The geodesic starting at the gradient remains in the graph of that field.
Local uniqueness gives openness of the set of matching times, and continuity
in the tangent bundle gives closedness. -/
private theorem global_integral_exists
    (C : Connection (tangentBundle S)) (X : Field S)
    (hX : ∀ Y : Field S, C.cov Y X = 0) (hc : GeodesicallyComplete S C)
    (F : CurveFamily M)
    (hF : SmoothManifolds.MaximalFlowData.IsMaximalFamily (originalField S X) F)
    (x : M) : ∃ γ : ℝ → M, γ 0 = x ∧
      IsIntegralCurveOn (originalField S X) univ γ := by
  obtain ⟨I, q, hq⟩ := Geo0701.C0105.maximal_exists S C ⟨x, X.val x⟩
  have hI := hc _ _ _ hq
  obtain ⟨G, _, hG⟩ := Geo0701.C0105.spray_exists S C
  have hqcont : Continuous q := by
    have h := ((hG I q).mpr hq.2.2.1).1
    rwa [hI, continuousOn_univ] at h
  let γ : ℝ → M := fun t => (q t).1
  let graph : M → Phase S := fun y => ⟨y, X.val y⟩
  have hgraph : Continuous graph := continuous_iff_continuousAt.mpr
    (fun y => ((originalField S X).smooth y).1)
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr (fun t =>
    ((SmoothManifolds.TangentBundle.projection_smooth S (tangentStructure S) (q t)).1).comp
      hqcont.continuousAt)
  let A : Set ℝ := {t | q t = graph (γ t)}
  have hclosed : IsClosed A := by
    let : T2Space (Phase S) := (phaseManifold S).topologicalManifold.hausdorff
    exact isClosed_eq hqcont (hgraph.comp hγ)
  have hopen : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr (fun s hs => ?_)
    obtain ⟨J, hJ, hmax⟩ := Geo0701.C0105.maximal_affine S C _ I q hq
      1 s one_ne_zero (hI ▸ mem_univ s)
    have hstart : affineCurve S q 1 s 0 = graph (γ s) := by
      simpa [affineCurve, A] using hs
    let r : ℝ → Phase S := fun t => graph (F.curve (γ s) t)
    have hr : IsGeodesicOn S C (F.interval (γ s)).carrier r :=
      geodesic_of_parallel_integral C X hX (hF (γ s)).2.2.1
    have hr0 : r 0 = affineCurve S q 1 s 0 := by
      rw [hstart]
      exact congrArg graph (hF (γ s)).2.1
    have heq := (hmax.2.2.2 (F.interval (γ s)) r (hF (γ s)).1 hr0 hr).2
    have hlocal : ∀ᶠ t in 𝓝 s, t - s ∈ (F.interval (γ s)).carrier := by
      have hsub : ContinuousAt (fun t : ℝ => t - s) s :=
        continuousAt_id.sub continuousAt_const
      apply hsub.preimage_mem_nhds
      rw [sub_self]
      exact (F.interval (γ s)).isOpen.mem_nhds (hF (γ s)).1
    filter_upwards [hlocal] with t ht
    have hphase : q t = r (t - s) := by
      simpa [affineCurve] using heq ht
    change q t = graph (q t).1
    rw [hphase]
  have hzero : q 0 = graph x := hq.2.1
  have hγzero : γ 0 = x := congrArg Sigma.fst hzero
  have hA : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩
    ⟨0, by show q 0 = graph (γ 0); rw [hγzero, hzero]⟩
  refine ⟨γ, hγzero, P202.Geometry.GeodesicIVP.integral_of_chart_derivatives
    (originalField S X) isOpen_univ hγ.continuousOn ?_⟩
  intro t ht
  have hv := (hq.2.2.1 t (hI ▸ ht)).1
  have heq : q t = graph (γ t) := show t ∈ A from hA.symm ▸ ht
  have hvel : (q t).2 = X.val (q t).1 :=
    (Sigma.mk.inj heq).2.eq
  rw [hvel] at hv
  obtain ⟨_, e, he, hp, hd⟩ := hv
  exact ⟨e, he, hp, hasDerivWithinAt_univ.mp hd⟩

private theorem potential_along_integral (g : RiemannianMetric S) (b : GlobalSmooth S)
    (hunit : ∀ p, tangentNorm g p ((gradient g b).val p) = 1)
    {γ : ℝ → M} (hγ : IsIntegralCurveOn (originalField S (gradient g b)) univ γ)
    (t : ℝ) : b.val (γ t) = b.val (γ 0) + t := by
  have hder (s : ℝ) : HasDerivAt (fun r => b.val (γ r)) 1 s := by
    have hv : HasVelocityWithinAt S γ univ s ((gradient g b).val (γ s)) :=
      integral_velocity (S := S) (gradient g b) isOpen_univ hγ (mem_univ s)
    have hs := (SmoothManifolds.mem_globalSmoothAlgebra_iff S b.val).mp b.property (γ s)
    have h := P202.Geometry.CurveCovariantDerivative.scalar_chain hv b.val
      ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp hs)
    have hp := P202.Geometry.SmoothMetrics.tangentNorm_sq g (γ s) ((gradient g b).val (γ s))
    rw [hunit] at hp
    have heq := Geo0701.C0109.scalar_calculus.1 g b (γ s) ((gradient g b).val (γ s))
    rw [← heq, ← hp, one_pow] at h
    exact hasDerivWithinAt_univ.mp h
  have hz (s : ℝ) : HasDerivAt (fun r => b.val (γ r) - r) 0 s := by
    have h := (hder s).sub (hasDerivAt_id s)
    rw [sub_self] at h
    exact h
  have h := is_const_of_deriv_eq_zero (fun s => (hz s).differentiableAt)
    (fun s => (hz s).deriv) t 0
  simpa only [sub_zero, sub_eq_iff_eq_add] using h

theorem global_gradient_flow : global_gradient_flowType.{u} := by
  intro n M _ _ S g C hC hcomplete b hunit hparallel
  let X := gradient g b
  let X' := originalField S X
  obtain ⟨F, hF⟩ := SmoothManifolds.MaximalFlow.maximal_family_exists S (tangentStructure S) X'
  have hgeo := (Geo0701.C0301.hopfRinow S g C hC).1.mp hcomplete
  have hall (x : M) : (F.interval x).carrier = univ := by
    obtain ⟨γ, hzero, hγ⟩ := global_integral_exists C X hparallel hgeo F hF x
    have hsubset := ((hF x).2.2.2 D13Unified.OpenTimeInterval.whole γ
      (mem_univ 0) hzero hγ).1
    exact eq_univ_of_univ_subset hsubset
  have hcurve (x : M) : IsIntegralCurveOn X' univ (F.curve x) :=
    hall x ▸ (hF x).2.2.1
  refine ⟨F, ⟨hF, hall, ?_, fun x => (hF x).2.1, ?_, ?_, ?_,
    fun x t => hunit (F.curve x t), ?_⟩⟩
  · intro z
    exact (SmoothManifolds.MaximalFlow.domain_open_smooth S (tangentStructure S) X' F hF).2
      z (show z.1 ∈ (F.interval z.2).carrier by rw [hall]; exact mem_univ _)
  · intro x s t
    have hs : s ∈ (F.interval x).carrier := hall x ▸ mem_univ s
    have hst : s + t ∈ (F.interval x).carrier := hall x ▸ mem_univ (s + t)
    exact ((SmoothManifolds.MaximalFlow.lifespan_flow_law S (tangentStructure S) X' F hF
      x s hs).2 t hst).symm
  · intro x t
    rw [potential_along_integral g b hunit (hcurve x), (hF x).2.1]
  · intro x
    exact geodesic_of_parallel_integral C X hparallel
      (I := D13Unified.OpenTimeInterval.whole) (hcurve x)
  · intro x η s hη heq t
    exact SmoothManifolds.IntegralCurves.overlap_unique S (tangentStructure S) X'
      D13Unified.OpenTimeInterval.whole D13Unified.OpenTimeInterval.whole
      η (F.curve x) hη (hcurve x) s ⟨mem_univ s, mem_univ s⟩ heq
      ⟨mem_univ t, mem_univ t⟩

end Geo0701.ParallelFlow
