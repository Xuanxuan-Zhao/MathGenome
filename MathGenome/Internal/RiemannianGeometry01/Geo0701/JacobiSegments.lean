import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.JacobiSegments
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0205
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicSegments
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CutCriterion
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.IndexLemma

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Geo0701.JacobiSegments

open Specs.Geo0701.JacobiSegments
open SmoothManifolds.AtlasData SmoothManifolds.ModelData SmoothManifolds.TangentData
open P202.ConnectionData P202.CurveConnectionData P202.CurvatureData
  P202.ExponentialJacobiData P202.GeodesicData P202.JacobiData P202.LeviCivitaData
  P202.MetricData P202.NoInteriorConjugateData P202.SecondVariationData
open P202.Geometry P202.Geometry.GeodesicCriticalityCorners
open D13Unified (OpenTimeInterval)
open Set
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem curvature_term_heq (R : CurvatureTensor S)
    {p q : M} (hpq : p = q)
    {j v : TangentSpace S p} {k w : TangentSpace S q}
    (hj : HEq j k) (hv : HEq v w) :
    HEq (-(R.val p j v v)) (-(R.val q k w w)) := by
  cases hpq
  cases hj
  cases hv
  rfl

private theorem system_transport (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) {a b : ℝ} {γ δ : ℝ → M}
    (hab : a < b) (hbase : EqOn γ δ (Icc a b))
    {J D : (t : ℝ) → TangentSpace S (γ t)}
    {K E : (t : ℝ) → TangentSpace S (δ t)}
    (hJ : ∀ t ∈ Icc a b, HEq (J t) (K t))
    (hD : ∀ t ∈ Icc a b, HEq (D t) (E t))
    (h : SegmentJacobiSystem C R γ a b J D) :
    SegmentJacobiSystem C R δ a b K E := by
  intro t ht
  have hfirst := hasCovariantDerivativeWithinAt_congr_eqOn C ht hbase hJ (h t ht).1
  have hsecond := hasCovariantDerivativeWithinAt_congr_eqOn C ht hbase hD (h t ht).2
  have htan : HEq (segmentTangent S γ a b t) (segmentTangent S δ a b t) :=
    segmentVelocity_heq_of_eqOn (F := fun z => γ z.2) (G := fun z => δ z.2) hab ht hbase
  have hterm := curvature_term_heq R (hbase ht) (hJ t ht) htan
  exact ⟨
    eq_of_heq ((cast_heq _ _).trans (hD t ht)) ▸ hfirst,
    eq_of_heq ((cast_heq _ _).trans hterm) ▸ hsecond⟩

theorem system_congr : systemCongrType.{u} := by
  intro n M _ S C R a b γ δ hab hbase J D K E hJ hD
  exact ⟨system_transport C R hab hbase hJ hD,
    system_transport C R hab hbase.symm (fun t ht => (hJ t ht).symm)
      (fun t ht => (hD t ht).symm)⟩

private noncomputable def transportField {γ δ : ℝ → M} {U : Set ℝ}
    (h : EqOn γ δ U) (J : (t : ℝ) → TangentSpace S (γ t))
    (t : ℝ) : TangentSpace S (δ t) := by
  classical
  exact if ht : t ∈ U then cast (congrArg (TangentSpace S) (h ht)) (J t) else 0

private theorem transportField_heq {γ δ : ℝ → M} {U : Set ℝ}
    (h : EqOn γ δ U) (J : (t : ℝ) → TangentSpace S (γ t))
    {t : ℝ} (ht : t ∈ U) : HEq (J t) (transportField h J t) := by
  classical
  rw [transportField, dite_eq_left ht]
  exact (cast_heq _ _).symm

private theorem field_transport (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) {a b : ℝ} {γ δ : ℝ → M}
    (hab : a < b) (hbase : EqOn γ δ (Icc a b))
    {J : (t : ℝ) → TangentSpace S (γ t)} {K : (t : ℝ) → TangentSpace S (δ t)}
    (hJ : ∀ t ∈ Icc a b, HEq (J t) (K t))
    (h : IsSegmentJacobiField C R γ a b J) :
    IsSegmentJacobiField C R δ a b K := by
  obtain ⟨D, hD⟩ := h
  exact ⟨transportField hbase D,
    system_transport C R hab hbase hJ (fun _ ht => transportField_heq hbase D ht) hD⟩

theorem field_congr : fieldCongrType.{u} := by
  intro n M _ S C R a b γ δ hab hbase J K hJ
  exact ⟨field_transport C R hab hbase hJ,
    field_transport C R hab hbase.symm (fun t ht => (hJ t ht).symm)⟩

private theorem restrict_system (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) (I : OpenTimeInterval) (q : ℝ → Phase S)
    (hq : IsGeodesicOn S C I.carrier q)
    {a b : ℝ} (hab : a < b) (hsub : Icc a b ⊆ I.carrier)
    {K E : (t : ℝ) → TangentSpace S (q t).1}
    (h : ∀ t ∈ I.carrier,
      HasCovariantDerivativeAt C (fun r => (q r).1) K t (E t) ∧
      HasCovariantDerivativeAt C (fun r => (q r).1) E t
        (-(R.val (q t).1 (K t) (q t).2 (q t).2))) :
    SegmentJacobiSystem C R (fun t => (q t).1) a b K E := by
  intro t ht
  constructor
  · exact SecondVariation.hasCovariantDerivativeWithinAt_mono C (h t (hsub ht)).1
      (subset_univ _)
  · rw [IndexLemma.segmentTangent_eq_phase C I q hq hab hsub ht]
    exact SecondVariation.hasCovariantDerivativeWithinAt_mono C (h t (hsub ht)).2
      (subset_univ _)

theorem extension : extensionType.{u} := by
  intro n M _ S g C hC R hR I q hq a b hab hsub J D
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  constructor
  · intro hJD
    obtain ⟨K, ⟨E, hKE⟩, hKa, hder, huniq⟩ :=
      C0205.exists_unique S g C hC R hR I q hq a (hsub ha) (J a) (D a)
    have hEa : E a = D a := CurveCovariantDerivative.covariantDerivative_unique C
      (mem_univ a) uniqueDiffWithinAt_univ (hKE a (hsub ha)).1 hder
    have haff := CutCriterion.affine_segment_of_geodesic C I q hq hab hsub
    have h0 : (0 : ℝ) ∈ Ioo (-(1 : ℝ)) 1 := by norm_num
    have hc1 := FirstVariation.variation_coordinateC1On_slice haff.1 h0
    have hc := FirstVariation.variation_continuousOn_slice haff.1 h0
    have hT : ContinuousOn (fun t => (⟨(q t).1, (q t).2⟩ :
        Bundle.TotalSpace (Euclidean n) (TangentSpace S))) (Icc a b) := by
      intro t ht
      exact NoInteriorConjugate.covariantDerivative_continuousWithinAt C
        (SecondVariation.hasCovariantDerivativeWithinAt_mono C (hq t (hsub ht)).2
          (subset_univ _))
    have hsystem {V W : (t : ℝ) → TangentSpace S (q t).1}
        (h : SegmentJacobiSystem C R (fun r => (q r).1) a b V W) (t : ℝ)
        (ht : t ∈ Icc a b) :
        HasCovariantDerivativeWithinAt C (fun r => (q r).1) V (Icc a b) t (W t) ∧
          HasCovariantDerivativeWithinAt C (fun r => (q r).1) W (Icc a b) t
            (-(R.val (q t).1 (V t) (q t).2 (q t).2)) := by
      simpa only [IndexLemma.segmentTangent_eq_phase C I q hq hab hsub ht] using h t ht
    have hagree := NoInteriorConjugate.jacobi_system_unique_on_piece C R hab.le hc1 hc
      (T := fun t => (q t).2) hT (hsystem (restrict_system C R I q hq hab hsub hKE)) (hsystem hJD) ha ⟨hKa, hEa⟩
    refine ⟨K, E, hKE, hagree, ?_⟩
    intro L F hLF htrace
    have hinit := htrace a ha
    have hL := huniq L ⟨F, hLF⟩ hinit.1 (hinit.2 ▸ (hLF a (hsub ha)).1)
    intro t ht
    have hderL : HasCovariantDerivativeAt C (fun r => (q r).1) K t (F t) := by
      apply JacobiVariation.covariantDerivative_congr_field C (hLF t ht).1
      filter_upwards [I.isOpen.mem_nhds ht] with r hr
      exact hL r hr
    exact ⟨hL t ht, CurveCovariantDerivative.covariantDerivative_unique C
      (mem_univ t) uniqueDiffWithinAt_univ hderL (hKE t ht).1⟩
  · rintro ⟨K, E, hKE, htrace, _⟩
    exact system_transport C R hab (fun _ _ => rfl)
      (fun t ht => heq_of_eq (htrace t ht).1)
      (fun t ht => heq_of_eq (htrace t ht).2) (restrict_system C R I q hq hab hsub hKE)

private theorem transported_zero_iff {p q : M} (hpq : p = q)
    {v : TangentSpace S p} {w : TangentSpace S q} (hvw : HEq v w) :
    v = 0 ↔ w = 0 := by
  cases hpq
  cases hvw
  rfl

private theorem conjugate_transport (C : Connection (tangentBundle S))
    (R : CurvatureTensor S) {a b : ℝ} {γ δ : ℝ → M}
    (hab : a < b) (hbase : EqOn γ δ (Icc a b))
    (h : SegmentConjugate C R γ a b) : SegmentConjugate C R δ a b := by
  obtain ⟨J, hJ, ha, hb, t, ht, hn⟩ := h
  have hz {s : ℝ} (hs : s ∈ Icc a b) : J s = 0 ↔ transportField hbase J s = 0 :=
    transported_zero_iff (hbase hs) (transportField_heq hbase J hs)
  exact ⟨transportField hbase J,
    field_transport C R hab hbase (fun _ hs => transportField_heq hbase J hs) hJ,
    (hz ⟨le_rfl, hab.le⟩).mp ha, (hz ⟨hab.le, le_rfl⟩).mp hb, t, ht, hn ∘ (hz ht).mpr⟩

theorem conjugate_iff : conjugateIffType.{u} := by
  intro n M _ S g C hC R hR I q hq a b hab hsub γ hbase
  have ha : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have hb : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  constructor
  · intro h
    obtain ⟨J, ⟨D, hJD⟩, hJa, hJb, t, ht, hJn⟩ := conjugate_transport C R hab hbase h
    obtain ⟨K, E, hKE, htrace, _⟩ :=
      (extension g C hC R hR I q hq hab hsub J D).mp hJD
    let L : RestrictedField S I q := fun s => K s.val
    refine ⟨L, ⟨⟨K, ⟨E, hKE⟩, fun _ => rfl⟩,
      (htrace a ha).1.trans hJa, (htrace b hb).1.trans hJb⟩, ?_⟩
    intro hL0
    exact hJn ((htrace t ht).1.symm.trans (congrFun hL0 ⟨t, hsub ht⟩))
  · rintro ⟨L, hL, hLn⟩
    obtain ⟨hsec, hLa, hLb⟩ := hL
    obtain ⟨t, ht, htn⟩ :=
      CutCriterion.jacobi_section_nonzero_on_segment g C hC R hR I q hq hab hsub L hsec hLn
    obtain ⟨K, hK, hKL⟩ := hsec
    apply conjugate_transport C R hab hbase.symm
    exact ⟨K, NoInteriorConjugate.segment_jacobi_of_open C R hq hab hsub hK,
      (hKL ⟨a, hsub ha⟩).trans hLa, (hKL ⟨b, hsub hb⟩).trans hLb,
      t, ht, fun hz => htn ((hKL ⟨t, hsub ht⟩).symm.trans hz)⟩

end Geo0701.JacobiSegments
