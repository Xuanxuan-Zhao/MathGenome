import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_6
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace JointTopology.UnitIncidence
open Incidence Homotopy.HCover.Spec P202Specs.Topology.SubgroupCover
open CategoryTheory HomologicalComplex Topology Set HandleData SurgeryData LayerData DiskCopies DiskSpec
open Surgery.SDeckAction.Spec Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation LocalDegree ChartSignSpec
open P202Specs.RelativeFundamentalClass.Triple
def statement : Prop :=
  ∃ (L M : Closed.{0} 2) (C : Cobordism L M) (T : TwoLayer C 1),
    ConnectedSpace C.W.X ∧
    let k := 1
    let d := 2
    ∃ (base : C.W.X),
    let D := Total base
    let p : D → C.W.X := endpoint ⊥
    regularCover p ∧ ConnectedSpace D ∧
    let q := d+1-k
    let j := T.upper.old ∘ T.lower.afterStrip
    let V := range T.upper.old
    let A := j '' range T.lower.beforeStrip
    let Q := liftedPair p V A
    let I := {m // m ∈ T.lower.marks}
    let S := liftedSequence p (range id) (show A ⊆ V from by
      rintro _ ⟨x,_,rfl⟩
      exact ⟨_,rfl⟩)
    ∃ (i : I) (m : {m // m ∈ blocks T.upper}),
    T.lower.marks = [i.val] ∧ blocks T.upper = [m.val] ∧
    let a := fun x : Surface 1 => m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
    let P := {x | T.lower.outgoing.map (a x) ∈ i.val.2 '' belt k q}
    ∃ (order : Fin 3 ≃ P) (f : Surface k → E k),
      (∀ x r, T.lower.outgoing.map (a x) = i.val.2 r → f x = r.1.val) ∧
      ∃ α : ∀ x : P, Chart k x.val, (∀ x : P, BeltCount.transverse (α x) f) ∧
      (∀ x : P, let γ := fun v : E 1 => ((α x).e v).val.val
                ContDiffAt ℝ (⊤ : ℕ∞) γ 0 ∧ Function.Injective (fderiv ℝ γ 0)) ∧
    ∃ (h : DegreewiseShortExact S),
    ∃ l : I → Handle k q → D, (∀ i, Continuous (l i) ∧ p ∘ l i = j ∘ i.val.2) ∧
    ∃ o : I → H (punctured k) k, (∀ i, IsGenerator ℤ (o i)) ∧
      ∃ (u : diskPair (k+1) ⟶ liftedPair p (range id) V)
        (w : H (diskPair (k+1)) (↑(k+1 : ℕ))), IsGenerator ℤ w ∧
      (∀ x, p (u.map x).val = m.val.2 (axis 2 1 (OneLayer.coord 2 x))) ∧
    let δ := connecting h (↑(k+1 : ℕ)) k (by simp) ≫ pushH k (forgetOuter p A V)
    ∃ (z : I → H (diskPair k) k) (c : I → (diskPair k ⟶ Q)),
      (∀ i, IsGenerator ℤ (z i) ∧ pushH k (intoLocal k) (z i) = o i) ∧
      (∀ i x, ((c i).map x).val = l i (axis k q (OneLayer.coord k x))) ∧
      ∃ m : Module (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
      letI := m
      (∀ r (x : H Q k), r • x = (rep (action p (MonoidHom.id _) V A) k).asAlgebraHom r x) ∧
      ∃ b : Module.Basis I (MonoidAlgebra ℤ (deckGroup p)) (H Q k),
      (∀ i, b i = pushH k (c i) (z i)) ∧
      b.repr (δ (pushH (↑(k+1 : ℕ)) u w)) i = 1
end JointTopology.UnitIncidence
