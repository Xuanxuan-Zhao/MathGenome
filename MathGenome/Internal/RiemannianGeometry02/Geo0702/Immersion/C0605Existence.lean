import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.C0605Existence
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.C0605Line
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Immersion.EuclideanDevelopment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 320000

noncomputable section

namespace Geo0702.Immersion.C0605Existence

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.Geometry
open ConnectionForms (section_evaluation_surjective section_zero_apply)
open Specs.Geo0702.Immersion.C0605
open Specs.Geo0702.Immersion.FundamentalData (thetaValue shapeValue)
open Specs.Geo0702.Immersion.EuclideanDevelopment (euclideanPairing)
open Geo0702.Immersion.C0605Line

universe u

variable {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}

private def realization {g : RiemannianMetric S} (A : ShapeField g)
    (C : Connection (tangentBundle S)) {p : M}
    (R : letI := lineTopology S
      Specs.Geo0702.Immersion.EuclideanDevelopment.Development g C (normalData A) p) :
    LocalRealization A p := by
  letI := lineTopology S
  rcases R with ⟨U, hU, hp, target, hchart, f, hf, T, hT, hdf, _, hsmooth, hderiv⟩
  let e := lineUnit S
  let df (q : U) : TangentSpace S q.val →ₗ[ℝ] Euclidean 3 :=
    (T q).toLinearMap.comp (thetaValue (E := fun x => ⋀[ℝ]^0 (TangentSpace S x)) q.val)
  refine {
    U := U
    isOpen_U := hU
    mem_U := hp
    target := target
    target_chart := hchart
    f := f
    smooth := hf
    df := df
    differential := fun q => hdf q
    isometric := fun q x y => ?_
    normal := fun q => T q (0, e.val q.val)
    normal_smooth := fun q i => ?_
    unit := fun q => ?_
    perpendicular := fun q x => ?_
    weingarten := fun q v i => ?_ }
  · change euclideanPairing 3 (T q (x, 0)) (T q (y, 0)) = _
    refine (hT q (x, 0) (y, 0)).trans ?_
    change pairing g q.val x y + scalar (S := S) q.val 0 * scalar (S := S) q.val 0 =
      pairing g q.val x y
    simp only [map_zero, zero_mul, add_zero]
  · simpa only [section_zero_apply] using hsmooth 0 e q i
  · refine (hT q (0, e.val q.val) (0, e.val q.val)).trans ?_
    change pairing g q.val 0 0 +
      scalar (S := S) q.val (e.val q.val) * scalar (S := S) q.val (e.val q.val) = 1
    have he : scalar (S := S) q.val (e.val q.val) = 1 := unit_scalar (S := S) q.val
    simp only [map_zero, zero_add, he, mul_one]
  · change euclideanPairing 3 (T q (x, 0)) (T q (0, e.val q.val)) = 0
    refine (hT q (x, 0) (0, e.val q.val)).trans ?_
    change pairing g q.val x 0 +
      scalar (S := S) q.val 0 * scalar (S := S) q.val (e.val q.val) = 0
    simp only [map_zero, zero_mul, add_zero]
  · have hExt : ∃ X : Field S, X.val q.val = v :=
      section_evaluation_surjective (tangentBundle S) q.val v
    obtain ⟨X, rfl⟩ := hExt
    let x := X.val q.val
    let ax := A.linear q.val x
    have ht : (C.cov X (0 : Field S)).val q.val = 0 :=
      (congrArg (fun Y : Field S => Y.val q.val) (map_zero (C.cov X))).trans
        (section_zero_apply q.val)
    have hnormal : (normalData A).connection.cov X e = 0 := cov_unit (S := S) X
    have hn : ((normalData A).connection.cov X e).val q.val = 0 :=
      (congrArg (fun ξ : Section (lineBundle S) => ξ.val q.val) hnormal).trans
        (section_zero_apply q.val)
    have he : scalar (S := S) q.val (e.val q.val) = 1 := unit_scalar (S := S) q.val
    have hshape : shapeValue g (normalData A) q.val (e.val q.val) x = ax :=
      (shape_scalar A q.val (e.val q.val) x).trans
        ((congrArg (fun a : ℝ => a • ax) he).trans (one_smul ℝ ax))
    have hb : (normalData A).form q.val x ((0 : Field S).val q.val) = 0 :=
      (congrArg ((normalData A).form q.val x) (section_zero_apply q.val)).trans (map_zero _)
    have hscaled : (0 - ax, (0 : ⋀[ℝ]^0 (TangentSpace S q.val))) =
        (-1 : ℝ) • (ax, (0 : ⋀[ℝ]^0 (TangentSpace S q.val))) := by
      rw [LeviCivita.tangent_sub_as_add, zero_add]
      change (_, (0 : ⋀[ℝ]^0 (TangentSpace S q.val))) = (_, (-1 : ℝ) • 0)
      rw [smul_zero]
    have hpair :
        ((C.cov X (0 : Field S)).val q.val - shapeValue g (normalData A) q.val (e.val q.val) x,
          ((normalData A).connection.cov X e).val q.val +
            (normalData A).form q.val x ((0 : Field S).val q.val)) =
          (-1 : ℝ) • (ax, (0 : ⋀[ℝ]^0 (TangentSpace S q.val))) := by
      exact (congrArg₂ Prod.mk (congrArg₂ (· - ·) ht hshape)
        ((congrArg₂ (· + ·) hn hb).trans (zero_add 0))).trans hscaled
    change _ = -(T q (ax, 0) i)
    calc
      _ = T q ((C.cov X (0 : Field S)).val q.val -
          shapeValue g (normalData A) q.val (e.val q.val) x,
          ((normalData A).connection.cov X e).val q.val +
            (normalData A).form q.val x ((0 : Field S).val q.val)) i := by
        simpa only [section_zero_apply] using hderiv X 0 e q i
      _ = T q ((-1 : ℝ) • (ax, 0)) i := congrArg (fun z => T q z i) hpair
      _ = -(T q (ax, 0) i) := by
        have hs := map_smul (T q) (-1 : ℝ) (ax, 0)
        have hi := congrArg (fun z : Euclidean 3 => z i) hs
        exact hi.trans (neg_one_mul _)

theorem local_existence : LocalExistence.{u} := by
  intro M _ S g C hC A hg hc p
  letI := lineTopology S
  obtain ⟨R⟩ := EuclideanDevelopment.exists_development («B» := lineBundle S)
    g C hC (normalData A) (equations C hC A hg hc) p
  exact ⟨realization A C R⟩

/-- The differential of a local realization is injective by positivity of the metric. -/
theorem differential_injective {g : RiemannianMetric S} {A : ShapeField g} {p : M}
    (R : LocalRealization A p) (q : R.U) : Function.Injective (R.df q) := by
  intro x y hxy
  let v := x + (-1 : ℝ) • y
  have hv : R.df q v = 0 := by
    change R.df q (x + (-1 : ℝ) • y) = 0
    rw [map_add, map_smul, hxy, neg_one_smul, add_neg_cancel]
  have h := R.isometric q v v
  rw [hv, map_zero] at h
  have hv' : v = 0 := by
    by_contra hne
    exact (ne_of_gt (g.positive q.val v hne)) h.symm
  have hdiff : x - y = 0 := (LeviCivita.tangent_sub_as_add q.val x y).trans hv'
  apply Subtype.ext
  apply LinearMap.ext
  intro f
  have hf := congrArg (fun z : TangentSpace S q.val => z.val f) hdiff
  change x.val f - y.val f = 0 at hf
  exact sub_eq_zero.mp hf

end Geo0702.Immersion.C0605Existence
