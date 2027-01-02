import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleLocalRounding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBatchJoin

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel
open JointTopology HandleData HandleOrder Set Structures Topology
open scoped unitInterval
variable {d k q : ℕ} {A M B : Closed.{0} d}
  {L : Cobordism A M} {R : Cobordism M B} {C : Cobordism A B}
  {r s : ℕ} {f : A.X → M.X → Prop} {g : M.X → B.X → Prop}
variable {W : Body.{0} (d+1)}
/-- Keep the specified parametrizations when extracting a child realization. -/
structure Child (W : Body.{0} (d+1)) (l : Batch k q L r f)
    (E : Place (patches W.smooth.smoothStructure.val) L) (U : Set A.X) where
  T : Trace (patches W.smooth.smoothStructure.val) ∅ k q r
  low : T.low = E.low
  high : T.high = E.high
  region : T.region = range E.e
  H : AttachmentCharts T
  support : ∀ i z, z ∈ closure (H.tube i) →
    T.cyl (z,0) ∈ (E.e ∘ L.incoming.map) '' U
  marked :
        let lo := E.e ∘ L.incoming.map
        let hi := E.e ∘ L.outgoing.map
        let V := range E.e
        Labels.moves V lo lo ∧ Labels.moves V hi hi ∧
        range lo = T.low ∧ range hi = T.high ∧
        (∀ x, matchesAt (charts A.smooth) (tests (patches W.smooth.smoothStructure.val)) lo x) ∧
        (∀ y, matchesAt (charts M.smooth) (tests (patches W.smooth.smoothStructure.val)) hi y) ∧
        (∀ x y, f x y ↔ ∃ z, z ∉ ⋃ i, range (T.foot i) ∧
          lo x = T.cyl (z,0) ∧ hi y = T.cyl (z,1)) ∧
        ∃ a : Fin r → Labels.Mark W.X A M k q, List.ofFn a = Labels.marks l E.e ∧
          ∀ i, Labels.moves V (a i).disk (T.disk i) ∧
            (∀ w x, (a i).foot w x ↔ lo x = T.cyl (T.foot i w,0)) ∧
            (∀ w y, (a i).free w y ↔ hi y = T.disk i (SurgeryData.free w))

def joinedCylinderSpec : Prop :=
  ∀ {d k q : ℕ} {A M B : Closed.{0} d}
  {L : Cobordism A M} {R : Cobordism M B} {C : Cobordism A B}
  {r s : ℕ} {f : A.X → M.X → Prop} {g : M.X → B.X → Prop}
    {W : Body.{0} (d+1)}
    (cut : Cut L R C) (l : Batch k q L r f) (h : Batch k q R s g)
    (apart : ∀ y, (∃ x, f x y) ∨ (∃ z, g y z))
    (hl : BatchModel l) (hr : BatchModel h)
    (E : Place (patches W.smooth.smoothStructure.val) C)
    {O : Set A.X} (op : IsOpen O)
    (big : {x | ¬ ∃ z y, f x y ∧ g y z} ⊆ O)
    (F : Labels.OuterFaces (.join cut l h apart) E.e),
    ∃ (EL : Place (patches W.smooth.smoothStructure.val) L)
      (ER : Place (patches W.smooth.smoothStructure.val) R),
      EL.e = E.e ∘ cut.i ∧ ER.e = E.e ∘ cut.j ∧
    ∃ (U : Set A.X) (V : Set M.X)
      (D : Child W l EL U)
      (G : Child W h ER V)
    (T : Trace (patches W.smooth.smoothStructure.val) ∅ k q (r+s))
    (P : LocalRounding T) (u : A.X ≃ T.N.X),
    T.region = range E.e ∧
    (∀ x, T.cyl (u x,0) = E.e (C.incoming.map x)) ∧
    (∀ i w, T.foot i w = u ((F.lower i).a w)) ∧
    (∀ i w, T.disk i (SurgeryData.free w) = E.e (C.outgoing.map ((F.upper i).a w))) ∧
    (∀ x y z, f x y → g y z → T.cyl (u x,1) = E.e (C.outgoing.map z)) ∧
    (∀ i, closure (P.tube i) ⊆ u '' O) ∧
    (∀ i : Fin r, ∃ a : I, 0 < a.val ∧ ∀ w : Handle k q,
      ‖w.1.val‖ ≤ a.val → ‖w.2.val‖ ≤ a.val → D.T.disk i w = T.disk (i.castAdd s) w) ∧
    (∀ i : Fin s, ∃ a : I, 0 < a.val ∧ ∀ w : Handle k q,
      ‖w.1.val‖ ≤ a.val → ‖w.2.val‖ ≤ a.val → G.T.disk i w = T.disk (i.natAdd r) w)
end IndexGeometry.TOP08.HandleBlockGeometry.Stages.Place.BatchModel
