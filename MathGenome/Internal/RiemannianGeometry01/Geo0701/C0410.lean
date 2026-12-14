import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0410
import MathGenome.Internal.RiemannianGeometry01.Geo0701.JacobiSegments
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RauchComparison

set_option autoImplicit false

namespace Geo0701.C0410

open Specs.Geo0701.C0410
open Specs.Geo0701.JacobiSegments (SegmentJacobiSystem)
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData
  P202.ExponentialJacobiData P202.GeodesicData P202.JacobiData P202.LeviCivitaData
  P202.MetricData P202.RauchComparisonData P202.ConstantCurvaturePolarData
  P202.NoInteriorConjugateData P202.SecondVariationData
open D13Unified (OpenTimeInterval)
open Set

open private transportField transportField_heq transported_zero_iff from MathGenome.Internal.RiemannianGeometry01.Geo0701.JacobiSegments

universe u

theorem rauch : rauchType.{u} := by
  intro n hn M N _ _ S Sbar g gbar C Cbar hC hCbar R Rbar hR hRbar
    I Ibar q qbar hq hqbar b hb hsub hsubbar hunit hunitbar hbound hnc
  rcases hb.eq_or_lt with hzero | hpos
  · subst b
    refine ⟨?_, ?_⟩
    · intro t ht
      exact (not_lt_of_ge ht.2 ht.1).elim
    · intro J Jbar _ _ hJ0 hJbar0 _ _ w wbar _ _ _ t ht
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      subst t
      rw [hJ0, hJbar0, P202.Geometry.SmoothMetrics.tangentNorm_zero,
        P202.Geometry.SmoothMetrics.tangentNorm_zero]
  · exact P202.Geometry.RauchComparison.rauch hn S Sbar g gbar C Cbar hC hCbar
      R Rbar hR hRbar I Ibar q qbar hq hqbar (hsub ⟨le_rfl, hpos.le⟩)
      (hsubbar ⟨le_rfl, hpos.le⟩) b hpos hsub hsubbar hunit hunitbar hbound hnc

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem constant_radial_curvature (g : RiemannianMetric S) (R : CurvatureTensor S)
    {k : ℝ} (hk : ConstantSectional g R k) (p : M) (T v : TangentSpace S p)
    (hT : pairing g p T T = 1) (hv : pairing g p v v = 1)
    (horth : pairing g p v T = 0) : curvatureForm g R p T v v T = k := by
  have hi := P202.Geometry.RauchComparison.orthonormal_independent g p T v hT hv horth
  exact (P202.Geometry.RauchComparison.sectionalCurvature_of_orthonormal g R p T v hT hv horth hi).symm.trans (hk p T v hi)

theorem constant_curvature : constantCurvatureType.{u} := by
  intro n hn M N _ _ S Sbar g gbar C Cbar hC hCbar R Rbar hR hRbar
    I Ibar q qbar hq hqbar b hb hsub hsubbar hunit hunitbar k hk hnc
  refine rauch hn S Sbar g gbar C Cbar hC hCbar R Rbar hR hRbar
    I Ibar q qbar hq hqbar b hb hsub hsubbar hunit hunitbar ?_ hnc
  intro t ht v vbar hv hv1 hvbar hvbar1
  rcases hk with ⟨hconst, hlower⟩ | ⟨hconst, hupper⟩
  · rw [constant_radial_curvature g R hconst (q t).1 (q t).2 v (hunit t ht) hv1 hv]
    exact hlower t ht vbar hvbar hvbar1
  · rw [constant_radial_curvature gbar Rbar hconst (qbar t).1 (qbar t).2 vbar
      (hunitbar t ht) hvbar1 hvbar]
    exact hupper t ht v hv hv1

private theorem norm_transport (g : RiemannianMetric S)
    {p r : M} (h : p = r) {x : TangentSpace S p} {y : TangentSpace S r}
    (hxy : HEq x y) : tangentNorm g p x = tangentNorm g r y := by
  cases h
  cases hxy
  rfl

private theorem normal_transport (g : RiemannianMetric S) {p r : Phase S}
    (h : p = r) {x : TangentSpace S p.1} {y : TangentSpace S r.1}
    (hxy : HEq x y) (hy : pairing g r.1 y r.2 = 0) : pairing g p.1 x p.2 = 0 := by
  cases h
  cases hxy
  exact hy

private theorem phase_trace_base {γ : ℝ → M} {q : ℝ → Phase S} {b : ℝ}
    (htrace : EqOn q (segmentPhase γ b) (Icc 0 b)) :
    EqOn γ (fun t => (q t).1) (Icc 0 b) :=
  fun _ ht => (congrArg Sigma.fst (htrace ht)).symm

private theorem conjugate_iff_on_prefix (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    {I : OpenTimeInterval} {q : ℝ → Phase S} (hq : IsGeodesicOn S C I.carrier q)
    {γ : ℝ → M} {b : ℝ} (hb : 0 < b) (hsub : Icc 0 b ⊆ I.carrier)
    (htrace : EqOn γ (fun s => (q s).1) (Icc 0 b))
    {t : ℝ} (ht : t ∈ Ioc 0 b) (htI : t ∈ I.carrier) :
    SegmentConjugate C R γ 0 t ↔
      ConjugateAlong S C R I q ⟨0, hsub ⟨le_rfl, hb.le⟩⟩ ⟨t, htI⟩ := by
  have hprefix : Icc 0 t ⊆ Icc 0 b := Icc_subset_Icc le_rfl ht.2
  exact JacobiSegments.conjugate_iff g C hC R hR I q hq ht.1 (hprefix.trans hsub)
    γ (fun _ hs => htrace (hprefix hs))

private theorem extend_jacobi (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S) (hR : RepresentsCurvature C R)
    {I : OpenTimeInterval} {q : ℝ → Phase S} (hq : IsGeodesicOn S C I.carrier q)
    {γ : ℝ → M} {b : ℝ} (hb : 0 < b) (hsub : Icc 0 b ⊆ I.carrier)
    (hphase : EqOn q (segmentPhase γ b) (Icc 0 b))
    {J D : (t : ℝ) → TangentSpace S (γ t)} (hJD : SegmentJacobiSystem C R γ 0 b J D) :
    ∃ K E : (t : ℝ) → TangentSpace S (q t).1,
      IsJacobiField C R I.carrier q K ∧
      HasCovariantDerivativeAt C (fun t => (q t).1) K 0 (E 0) ∧
      (∀ t ∈ Icc 0 b, HEq (K t) (J t) ∧ HEq (E t) (D t)) := by
  have hbase := phase_trace_base hphase
  let K' := transportField hbase J
  let E' := transportField hbase D
  have hK' (t : ℝ) (ht : t ∈ Icc 0 b) : HEq (K' t) (J t) :=
    (transportField_heq hbase J ht).symm
  have hE' (t : ℝ) (ht : t ∈ Icc 0 b) : HEq (E' t) (D t) :=
    (transportField_heq hbase D ht).symm
  have hsystem :=
    (JacobiSegments.system_congr C R hb hbase
      (fun t ht => (hK' t ht).symm) (fun t ht => (hE' t ht).symm)).mp hJD
  obtain ⟨K, E, hKE, hagree, _⟩ :=
    (JacobiSegments.extension g C hC R hR I q hq hb hsub K' E').mp hsystem
  refine ⟨K, E, ⟨E, hKE⟩, (hKE 0 (hsub ⟨le_rfl, hb.le⟩)).1, ?_⟩
  intro t ht
  exact ⟨(heq_of_eq (hagree t ht).1).trans (hK' t ht),
    (heq_of_eq (hagree t ht).2).trans (hE' t ht)⟩

theorem segment : segmentType.{u} := by
  intro n hn M N _ _ S Sbar g gbar C Cbar hC hCbar R Rbar hR hRbar
    γ γbar b hb hγ hγbar hunit hunitbar hbound hnc
  obtain ⟨I, q, hsub, hq, hphase⟩ := (GeodesicSegments.affine_iff_extension C γ hb).mp hγ
  obtain ⟨Ibar, qbar, hsubbar, hqbar, hphasebar⟩ :=
    (GeodesicSegments.affine_iff_extension Cbar γbar hb).mp hγbar
  have hbase := phase_trace_base hphase
  have hbasebar := phase_trace_base hphasebar
  have h0 : (0 : ℝ) ∈ Icc 0 b := ⟨le_rfl, hb.le⟩
  have hunit' : UnitSpeedOn g q (Icc 0 b) := by
    intro t ht
    rw [hphase ht]
    exact hunit t ht
  have hunitbar' : UnitSpeedOn gbar qbar (Icc 0 b) := by
    intro t ht
    rw [hphasebar ht]
    exact hunitbar t ht
  have hbound' : RadialSectionalBound g gbar R Rbar q qbar (Icc 0 b) := by
    intro t ht
    rw [hphase ht, hphasebar ht]
    exact hbound t ht
  have hnc' : NoConjugateTime Cbar Rbar Ibar qbar b (hsubbar h0) := by
    intro t ht htI hconj
    exact hnc t ht
      ((conjugate_iff_on_prefix gbar Cbar hCbar Rbar hRbar hqbar hb hsubbar hbasebar ht htI).mpr
        hconj)
  obtain ⟨hfree, hcompare⟩ := rauch hn S Sbar g gbar C Cbar hC hCbar R Rbar hR hRbar
    I Ibar q qbar hq hqbar b hb.le hsub hsubbar hunit' hunitbar' hbound' hnc'
  refine ⟨?_, ?_⟩
  · intro t ht hconj
    have htI := hsub ⟨ht.1.le, ht.2⟩
    exact hfree t ht htI
      ((conjugate_iff_on_prefix g C hC R hR hq hb hsub hbase ht htI).mp hconj)
  · intro J D Jbar Dbar hJD hJDbar hJ0 hJbar0 hJn hJbarn hnorm t ht
    obtain ⟨K, E, hK, hE0, htrace⟩ :=
      extend_jacobi g C hC R hR hq hb hsub hphase hJD
    obtain ⟨Kbar, Ebar, hKbar, hEbar0, htracebar⟩ :=
      extend_jacobi gbar Cbar hCbar Rbar hRbar hqbar hb hsubbar hphasebar hJDbar
    have hnorm' := (norm_transport g (hbase h0).symm (htrace 0 h0).2).trans
      (hnorm.trans (norm_transport gbar (hbasebar h0).symm (htracebar 0 h0).2).symm)
    have hle := hcompare K Kbar hK hKbar
      ((transported_zero_iff (hbase h0).symm (htrace 0 h0).1).mpr hJ0)
      ((transported_zero_iff (hbasebar h0).symm (htracebar 0 h0).1).mpr hJbar0)
      (fun s hs => normal_transport g (hphase hs) (htrace s hs).1 (hJn s hs))
      (fun s hs => normal_transport gbar (hphasebar hs) (htracebar s hs).1 (hJbarn s hs))
      (E 0) (Ebar 0) hE0 hEbar0 hnorm' t ht
    rw [norm_transport gbar (hbasebar ht).symm (htracebar t ht).1,
      norm_transport g (hbase ht).symm (htrace t ht).1] at hle
    exact hle

end Geo0701.C0410
