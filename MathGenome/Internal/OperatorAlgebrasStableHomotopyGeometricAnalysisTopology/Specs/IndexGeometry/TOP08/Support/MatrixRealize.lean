import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Bands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HCobordism

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.MatrixRealizeSpec
open Geometry BandSpec JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy

/-- The differential on the lifted oriented core classes in handle order.
Rows are upper handles. -/
def incidence {d n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    (T : TwoLayer C 2) {E : Type} [TopologicalSpace E] (p : E → C.W.X)
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))) : Prop :=
  let j := T.upper.old ∘ T.lower.afterStrip
  let V := range T.upper.old
  let A := j '' range T.lower.beforeStrip
  let Q := liftedPair p V A
  let U := liftedPair p (range id) V
  let S := liftedSequence p (range id) (show A ⊆ V from by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩)
  ∃ (i : Fin n ≃ {m // m ∈ T.lower.marks}) (k : Fin n ≃ {m // m ∈ blocks T.upper})
    (h : DegreewiseShortExact S)
    (c : Fin n → (diskPair 2 ⟶ Q)) (u : Fin n → (diskPair 3 ⟶ U))
    (z : Fin n → H (diskPair 2) 2) (w : Fin n → H (diskPair 3) 3),
    (∀ a, IsGenerator ℤ (z a) ∧ IsGenerator ℤ (w a)) ∧
    (∀ a x, p ((c a).map x).val = j ((i a).val.2 (axis 2 (d+1-2) (OneLayer.coord 2 x)))) ∧
    (∀ a x, p ((u a).map x).val = (k a).val.2 (axis 3 (d-2) (OneLayer.coord 3 x))) ∧
    let δ := connecting h 3 2 (by decide) ≫ pushH 2 (forgetOuter p A V)
    ∀ a, δ (pushH 3 (u a) (w a)) =
      ∑ b, (show H Q 2 from (rep (action p (MonoidHom.id _) V A) 2).asAlgebraHom
        (R a b) (pushH 2 (c b) (z b)))

/-- The marked oriented cobordism carries the presentation via smooth
identifications of the body and both boundary parametrizations. -/
def realizes (B : IncomingManifold) (x : B.M) {n : ℕ}
    (R : Matrix (Fin n) (Fin n) (RingOf (Pi1 B.M x))) : Prop :=
  ∃ (D : HCobordism B) (L N : HandleData.Closed.{0} B.M.dim) (C : Cobordism L N)
    (T : TwoLayer C 2) (a : B.M → L.X) (b : D.val.M₁ → N.X) (f : D.val.W → C.W.X),
    IsDiffeomorphism B.M.presentation L.smooth a ∧
    IsDiffeomorphism D.val.M₁.presentation N.smooth b ∧
    IsDiffeomorphism D.val.W.presentation C.W.smooth f ∧
    f ∘ D.val.incoming.incl = C.incoming.map ∘ a ∧
    f ∘ D.val.outgoing.incl = C.outgoing.map ∘ b ∧
    let y := f (D.val.incoming.incl x)
    let p : HCover.Spec.Total y → C.W.X := SubgroupCover.endpoint ⊥
    SimplyConnectedSpace (HCover.Spec.Total y) ∧ regularCover p ∧
    ∃ (i : PointedMap B.M C.W.X x y) (e : Pi1 C.W.X y ≃* deckGroup p),
      ⇑i.map = f ∘ D.val.incoming.incl ∧ Function.Bijective i.induced ∧
      (∀ g q, (e g).val q = HCover.Spec.prepend g q) ∧
      incidence T p (R.map (MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp i.induced)))

def statement : Prop :=
  ∀ (B : IncomingManifold), 5 ≤ B.M.dim → ∀ (x : B.M) (n : ℕ)
    (R : Matrix (Fin n) (Fin n) (RingOf (Pi1 B.M x))), IsUnit R → realizes B x R

end IndexGeometry.TOP08.MatrixRealizeSpec
