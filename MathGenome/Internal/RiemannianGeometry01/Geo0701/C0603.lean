import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0603
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.TheoremaEgregium
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SurfaceConnectionForm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Geo0701.C0603

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.BundleData SmoothManifolds.BundleOperationsData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.EgregiumData P202.Geometry
open P202Specs.SurfaceConnectionForm (coordinateBasis gaussianCurvature)
open Specs.Geo0701.C0603
universe u

/-- The coordinate vector defined by the bundle trivialization has the
corresponding unit coordinate in the original manifold chart. -/
private theorem coordinateVector_in_chart {n : ℕ} {a : SmoothManifolds.ModelKind}
    {M : Type u} [TopologicalSpace M] {S : SmoothManifold n a M}
    (c : TangentIndex S) (q : M) (hq : q ∈ c.val.source) (j : Fin n) :
    (tangentStructure S).fiberCoordinates.equiv c.val c.property q hq
        (coordinateVector c j q) = Pi.single j 1 := by
  have hbase : q ∈ (tangentBundle S).baseSet c := (tangentRealization S).baseSet c ▸ hq
  rw [← (tangentRealization S).coordinates c q hq (coordinateVector c j q)]
  change (tangentBundle S).fiberCoordinates c q hbase
    (((tangentBundle S).fiberCoordinates c q hbase).symm (Pi.single j 1)) = _
  exact ((tangentBundle S).fiberCoordinates c q hbase).apply_symm_apply _

/-- In the identity chart the ordinary Euclidean inner product has Gram
matrix one, so the upstream Cartesian flatness theorem applies. -/
private theorem ordinary_standard {n : ℕ}
    {T : SmoothManifold n .euclidean (Euclidean n)} (h : RiemannianMetric T)
    (hordinary : OrdinaryEuclideanMetric h) : StandardEuclideanMetric T h := by
  obtain ⟨c, hc, hid, hmetric⟩ := hordinary
  refine ⟨c, hc, hid, ?_⟩
  intro q
  ext j k
  change pairing h q (coordinateVector c j q) (coordinateVector c k q) = _
  rw [hmetric]
  rw [coordinateVector_in_chart, coordinateVector_in_chart]
  change inner ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single k 1) =
    (1 : Matrix (Fin n) (Fin n) ℝ) j k
  classical
  simpa [Matrix.one_apply, eq_comm] using
    (orthonormal_iff_ite.mp
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)) j k)

theorem euclidean_surface_curvature : euclidean_surface_curvatureType := by
  intro M _ S T g h hordinary F i hi C K hC hK R₀ R hR₀ hR P
  obtain ⟨hP, D, W, G, hform, hpull, hformula⟩ :=
    TheoremaEgregium.euclidean_surface_formula g h (ordinary_standard h hordinary)
      F i hi C K hC hK R₀ R hR₀ hR P
  refine ⟨hP, D, W, G, hform, hpull, hformula, ?_⟩
  intro c hc p ν hν
  let e := coordinateBasis c hc p
  have heq : ![e 0, e 1] = e := by
    funext j
    fin_cases j <;> rfl
  have he : LinearIndependent ℝ ![e 0, e 1] := heq ▸ e.linearIndependent
  obtain ⟨hpos, hshape, hratio, _, _⟩ := hformula p.val ν hν e he
  have hgauss := P202.SurfaceConnectionForm.gaussianCurvature_eq_sectional
    g C hC R₀ hR₀ p.val (e 0) (e 1) he
  exact ⟨hpos, hgauss.trans hshape, hgauss.trans hratio⟩

theorem localIsometry_curvature : localIsometry_curvatureType.{u} :=
  TheoremaEgregium.localIsometry_curvature

theorem localIsometry_gaussianCurvature : localIsometry_gaussianCurvatureType.{u} := by
  intro M N _ _ S T g h C K hC hK R₀ R hR₀ hR f hi p
  let b := P202.SurfaceBoundaryData.referenceBasis g p
  have hb := P202.SurfaceConnectionForm.referencePair_independent g p
  obtain ⟨hw, hsec⟩ := localIsometry_curvature
    g h C K hC hK R₀ R hR₀ hR f hi hi.1.1 p (b 0) (b 1) hb
  rw [P202.SurfaceConnectionForm.gaussianCurvature_eq_referenceSectional g R₀ p]
  exact hsec.trans (P202.SurfaceConnectionForm.gaussianCurvature_eq_sectional h K hK R hR
    (f p) _ _ hw).symm

end Geo0701.C0603
