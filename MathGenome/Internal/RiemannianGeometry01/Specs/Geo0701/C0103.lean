import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.LeviCivita

/-! Independent statements of GEO-07, Theorem C01.03. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

namespace Specs.Geo0701.C0103

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.MetricData P202.TorsionMetricData P202.LeviCivitaData
open scoped BigOperators Matrix

universe u

/-- Every smooth Riemannian metric determines a unique Levi–Civita connection. -/
def existsUniqueType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S),
    ∃! C : Connection (tangentBundle S), IsLeviCivita g C

/-- The Koszul identity for smooth vector fields, evaluated at every point. -/
def koszulFormulaType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (X Y Z : Field S) (p : M),
      2 * pairing g p ((C.cov X Y).val p) (Z.val p) =
        scalarDerivative S (fun q => pairing g q (Y.val q) (Z.val q)) p (X.val p) +
        scalarDerivative S (fun q => pairing g q (Z.val q) (X.val q)) p (Y.val p) -
        scalarDerivative S (fun q => pairing g q (X.val q) (Y.val q)) p (Z.val p) -
        pairing g p (X.val p) ((bracket Y Z).val p) +
        pairing g p (Y.val p) ((bracket Z X).val p) +
        pairing g p (Z.val p) ((bracket X Y).val p)

/-- The Christoffel symbols in every chart of the maximal smooth atlas. -/
def christoffelFormulaType : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (c : TangentIndex S) (p : (tangentBundle S).baseSet c) (k i j : Fin n),
      christoffel C c p k i j = (1 / 2 : ℝ) * ∑ l : Fin n,
        (metricMatrix g c p.val)⁻¹ k l *
          (scalarDerivative S (fun q => metricMatrix g c q j l) p.val
              (coordinateVector c i p.val) +
           scalarDerivative S (fun q => metricMatrix g c q i l) p.val
              (coordinateVector c j p.val) -
           scalarDerivative S (fun q => metricMatrix g c q i j) p.val
              (coordinateVector c l p.val))

/-- The differential of a local isometry is parallel for the source
Levi–Civita connection and the pulled-back target Levi–Civita connection. -/
def localIsometryIntertwinesType : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    (g : RiemannianMetric S) (h : RiemannianMetric T)
    (C : Connection (tangentBundle S)) (K : Connection (tangentBundle T)),
    IsLeviCivita g C → IsLeviCivita h K →
    ∀ (f : M → N) (hi : IsLocalIsometry g h f),
      let hf := hi.1.1
      let P := P202.PullbackData.bundle (tangentBundle T) S f hf
      letI := P.space.topology
      ∃! D : Connection P.space.bundle,
        P202.PullbackData.IsPullback (tangentBundle T) K f hf P D ∧
        ∀ Y : Field S, ∃ t : Section P.space.bundle,
          (∀ q, t.val q = _root_.SmoothManifolds.differential S T f hf q (Y.val q)) ∧
          ∀ (X : Field S) (p : M),
            (D.cov X t).val p =
              _root_.SmoothManifolds.differential S T f hf p ((C.cov X Y).val p)

end Specs.Geo0701.C0103
