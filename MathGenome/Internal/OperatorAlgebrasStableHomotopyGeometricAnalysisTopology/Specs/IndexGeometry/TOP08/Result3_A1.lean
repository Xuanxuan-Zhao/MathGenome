import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerRemoval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixRealize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SWhitehead

noncomputable section
namespace IndexGeometry.TOP08.TwoLevelSpec
open Geometry JointTopology HandleData SurgeryData JointTopology.Homotopy P202Specs.Topology SideMorse TestSphere
open JointTopology.Surgery.Whitehead
open JointTopology.Surgery.SDeckAction.Spec

variable {B : IncomingManifold}

/-- A relative Morse presentation on the original smooth body with both end maps. -/
def ordered : Prop :=
  ∀ (B : IncomingManifold) (D : HCobordism B), 5 ≤ B.M.dim →
    ∃ R : Region.{0} B.M.dim, IsEmpty R.S.X ∧
      R.W = (⟨D.val.W,D.val.W.kind,D.val.incoming.dim ▸ D.val.W.presentation⟩ : Body (B.M.dim+1)) ∧
      R.A = (⟨B.M,B.M.kind,B.M.presentation⟩ : Body B.M.dim) ∧
      R.B = (⟨D.val.M₁,D.val.M₁.kind,
        Nat.succ.inj (D.val.outgoing.dim.symm.trans D.val.incoming.dim) ▸ D.val.M₁.presentation⟩ :
        Body B.M.dim) ∧ HEq R.lo D.val.incoming.incl ∧ HEq R.hi D.val.outgoing.incl ∧
      ∃ J : Height R, ∃ xs, Ordered J xs ∧ ∀ x ∈ xs, x.1 = 2 ∨ x.1 = 3

/-- Keep the marked cobordism fixed through changes of presentation. -/
def exhibits (D : HCobordism B) (x : B.M) (X : Stage (Pi1 B.M x)) (matched : Bool) : Prop :=
  ∃ (L N : HandleData.Closed.{0} B.M.dim) (C : Cobordism L N)
    (T : TwoLayer C 2) (a : B.M → L.X) (b : D.val.M₁ → N.X) (f : D.val.W → C.W.X),
    IsDiffeomorphism B.M.presentation L.smooth a ∧
    IsDiffeomorphism D.val.M₁.presentation N.smooth b ∧
    IsDiffeomorphism D.val.W.presentation C.W.smooth f ∧
    f ∘ D.val.incoming.incl = C.incoming.map ∘ a ∧
    f ∘ D.val.outgoing.incl = C.outgoing.map ∘ b ∧
    (matched = true → Nonempty (ReorderData.Matching T.lower T.upper) ∧ Nonempty (Cylinder C)) ∧
    let y := f (D.val.incoming.incl x)
    let p : HCover.Spec.Total y → C.W.X := SubgroupCover.endpoint ⊥
    SimplyConnectedSpace (HCover.Spec.Total y) ∧ regularCover p ∧
    ∃ (i : PointedMap B.M C.W.X x y) (e : Pi1 C.W.X y ≃* deckGroup p),
      ⇑i.map = f ∘ D.val.incoming.incl ∧ Function.Bijective i.induced ∧
      (∀ g q, (e g).val q = HCover.Spec.prepend g q) ∧
      MatrixRealizeSpec.incidence T p (X.2.val.map
        (MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp i.induced)))

def existence : Prop :=
  ∀ (B : IncomingManifold) (D : HCobordism B), 5 ≤ B.M.dim → ∀ x : B.M,
    ∃ X, exhibits D x X false

def changes : Prop :=
  ∀ (B : IncomingManifold) (D : HCobordism B), 5 ≤ B.M.dim → ∀ (x : B.M) X Y,
    exhibits D x X false → reduction X Y → exhibits D x Y false

def cancellation : Prop :=
  ∀ (B : IncomingManifold) (D : HCobordism B), 5 ≤ B.M.dim → ∀ (x : B.M) (n : ℕ),
    exhibits D x ⟨n,1⟩ false → exhibits D x ⟨n,1⟩ true

def realization : Prop := MatrixRealizeSpec.statement

end IndexGeometry.TOP08.TwoLevelSpec
