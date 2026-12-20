import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Euler.AngularForm

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace Specs.Geo0702.Euler.AngularFibreGeometry

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
open _root_.SmoothManifolds.MapData _root_.SmoothManifolds.MapClassData
open _root_.Geo0702.FrameData (BundleOrientation)
open P202.Geometry.PullbackConnections (pullFrame)
open Specs.Geo0702.Euler.AngularForm Specs.Geo0702.Euler.Pfaffian
open Bundle Module

universe u v

/-- The unit fibre with its induced topology has one embedded smooth atlas
that works for every positive orthonormal basis at its base point. -/
def unitFibreGeometryType : Prop :=
  ∀ {n m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean (2*m)) E)]
    {B : SmoothVectorBundle S (2*m) ι E}
    (hm : 0 < m) (g : SmoothFiberMetric B) (o : BundleOrientation B)
    (hU : IsOpen (nonzeroSet (2*m) E)),
    let T := (frameDomainValue B.totalManifold (nonzeroSet (2*m) E) hU).manifold
    ∀ hp : IsSmoothMap T S (projection (r := 2*m) (E := E)),
    let P := P202.PullbackData.bundle B T projection hp
    letI := P.space.topology
    ∀ (g' : SmoothFiberMetric P.space.bundle) (o' : BundleOrientation P.space.bundle),
      (∀ z, g'.form z = g.form (projection z)) →
      (∀ z, o'.fiber z = o.fiber (projection z)) →
      ∀ p : M, letI : TopologicalSpace (E p) := fibreTopology (r := 2*m) p
        ∃ Q : SmoothManifold (2*m-1) .euclidean (UnitFibre g p),
          IsSmoothEmbedding Q T (fibreInclusion g p) ∧
          ∀ e : Basis (Fin (2*m)) ℝ (E p),
            (∀ i j, g.form p (e i) (e j) = if i = j then 1 else 0) →
            e.orientation = o.fiber p →
            (∀ i, SmoothOnBase Q (unitCoordinate e i) Set.univ) ∧
            ∃ (V : Set M) (hV : IsOpen V) (hmem : p ∈ V)
              (b : LocalFrame B V hV),
              isPositiveOrthonormalValue g o b ∧ b.basis ⟨p, hmem⟩ = e ∧
              let U : Set (Punctured (r := 2*m) (E := E)) := projection ⁻¹' V
              let hW : IsOpen U := hV.preimage
                (continuous_iff_continuousAt.mpr (fun z => (hp z).1))
              let c := pullFrame B projection hp P hV b
              let j : UnitFibre g p → U := fun x => ⟨fibreInclusion g p x, hmem⟩
              IsSmoothMap Q (frameDomainValue T U hW).manifold j ∧
                isPositiveOrthonormalValue g' o' c ∧
                (∀ x, c.basis (j x) = e)

end Specs.Geo0702.Euler.AngularFibreGeometry
