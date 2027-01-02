import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CellStructures
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixDualIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixRealize

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.MatrixPairedSpec
open Geometry BandSpec JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy

def fills {d : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C 2) : Prop :=
  ∀ m ∈ blocks T.lower, ∃ a : C(P202.Cellular.Disk 2,T.initial.W.X), ∀ z : P202.Cellular.Sphere 2,
    T.lower.old (a (P202.Cellular.boundaryInclusion 2 z)) =
      m.2 (axis 2 (d+1-2) (OneLayer.coord 2 (P202.Cellular.boundaryInclusion 2 z)))

def statement : Prop :=
  ∀ (B : IncomingManifold), 5 ≤ B.M.dim → ∀ (x : B.M) (n : ℕ), 0 < n →
  ∀ (R : Matrix (Fin n) (Fin n) (RingOf (Pi1 B.M x))), IsUnit R →
  ∃ (D : MarkedCobordism B) (L N : HandleData.Closed.{0} B.M.dim) (C : Cobordism L N)
    (T : TwoLayer C 2) (U : TwoLayer (DualData.turn C) (B.M.dim - 2))
    (a : B.M ≃ₜ L.X) (b : D.M₁ ≃ₜ N.X) (f : D.W ≃ₜ C.W.X),
    IsDiffeomorphism B.M.presentation L.smooth a ∧
    IsDiffeomorphism D.M₁.presentation N.smooth b ∧
    IsDiffeomorphism D.W.presentation C.W.smooth f ∧
    f ∘ D.incoming.incl = C.incoming.map ∘ a ∧
    f ∘ D.outgoing.incl = C.outgoing.map ∘ b ∧
    fills T ∧
    let y := f (D.incoming.incl x)
    let p : HCover.Spec.Total y → C.W.X := SubgroupCover.endpoint ⊥
    let i : PointedMap B.M C.W.X x y :=
      ⟨⟨f ∘ D.incoming.incl,f.continuous.comp D.incoming.embedding.2.continuous⟩,rfl⟩
    ConnectedSpace (HCover.Spec.Total y) → regularCover p →
    ∀ e : Pi1 C.W.X y ≃* deckGroup p, (∀ g q, (e g).val q = HCover.Spec.prepend g q) →
    let A := R.map (MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp i.induced))
    MatrixRealizeSpec.incidence T p A ∧ MatrixDualSpec.Matched T U p A

end IndexGeometry.TOP08.MatrixPairedSpec
