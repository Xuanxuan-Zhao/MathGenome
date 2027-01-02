import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_A1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_5

noncomputable section
namespace IndexGeometry.TOP08.HandleGeometrySpec
open Geometry JointTopology HandleData SurgeryData JointTopology.Homotopy P202Specs.Topology
open JointTopology.Surgery.Whitehead JointTopology.Surgery.SDeckAction.Spec
open TwoLevelSpec

/-- For a specified presentation, choose oriented lifted cores giving an
invertible matrix over the incoming fundamental group. -/
def basedIncidence : Prop :=
  ∀ (B : IncomingManifold) (D : HCobordism B) (x : B.M)
    (L N : HandleData.Closed.{0} B.M.dim) (C : Cobordism L N) (T : TwoLayer C 2)
    (a : B.M ≃ₜ L.X) (b : D.val.M₁ ≃ₜ N.X) (f : D.val.W ≃ₜ C.W.X),
    f ∘ D.val.incoming.incl = C.incoming.map ∘ a →
    f ∘ D.val.outgoing.incl = C.outgoing.map ∘ b →
    let y := f (D.val.incoming.incl x)
    let p : HCover.Spec.Total y → C.W.X := SubgroupCover.endpoint ⊥
    ∃ (i : PointedMap B.M C.W.X x y) (e : Pi1 C.W.X y ≃* deckGroup p)
      (X : Stage (Pi1 B.M x)),
      ⇑i.map = f ∘ D.val.incoming.incl ∧ Function.Bijective i.induced ∧
      (∀ g q, (e g).val q = HCover.Spec.prepend g q) ∧
      MatrixRealizeSpec.incidence T p (X.2.val.map
        (MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp i.induced)))

/-- The identity can occur at any size reached by stabilization and moves. -/
def cancelAfterChanges : Prop :=
  ∀ (B : IncomingManifold) (D : HCobordism B), 5 ≤ B.M.dim →
    ∀ (x : B.M) X (n : ℕ), exhibits D x X false →
      reduction X ⟨n, 1⟩ → exhibits D x ⟨n, 1⟩ true

def statement : Prop :=
  TwoLevelSpec.ordered ∧ MarkedSpec.acyclic ∧ basedIncidence ∧
  TwoLevelSpec.existence ∧ TwoLevelSpec.changes ∧ cancelAfterChanges ∧
  MatrixRealizeSpec.statement

end IndexGeometry.TOP08.HandleGeometrySpec
