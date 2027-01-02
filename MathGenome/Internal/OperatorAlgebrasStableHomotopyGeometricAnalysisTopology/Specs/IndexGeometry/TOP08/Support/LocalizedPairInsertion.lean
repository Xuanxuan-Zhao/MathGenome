import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.MatrixPairedTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SingleCrossing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.MarkedStabilization
open JointTopology HandleData SurgeryData Set Topology Filter SmoothManifolds
open P202Specs.SpheresDisks
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
variable {d k q n : ℕ} {L M N : HandleData.Closed.{0} d}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y M}
  {f : W.X → Y.X} {ms : List (Mark L Y k q)}

open PairedLowerSpec JointTopology.Incidence JointTopology.LayerData
def crosses {q l : ℕ} {a : Framing L 2 q} (S : Replacement a M)
    (b : Framing M 3 l) (h : q = l+1) : Prop := by
  subst q
  exact SingleCrossing.TransverseOnce S b

/-- The localized meridian over a single step, including its entire
framing and the homotopy from the two characteristic disks. -/
structure Meridian {a : Framing L 2 (d+1-2)} (S : Step F G a) (e : C(disk 2,L.X))
    (r : HandleData.Sphere (d+1-2)) where
  J : MatrixPairedTrace.Link.Double 2
  t : C(Surface 2,M.X)
  b : Framing M 3 (d-2)
  cross : ∀ h : d+1-2 = d-2+1, crosses S.endMap b h
  motion : C(Surface 2 × unitInterval,M.X)
  start : ∀ x, motion (x,0) = t x
  finish : ∀ x, motion (x,1) = b.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)
  outerDisk : ∀ x, G.map (t (J.outside x)) = S.glue.old (F.map (e x))
  innerDisk : ∀ x, G.map (t (J.inside x)) =
    S.glue.block (OneLayer.coord 2 x,SHemisphere.edge r)

/-- The local operations at the original lower cut, before reattaching
the old upper layer. The first step belongs to the enlarged lower batch.
The second step attaches on the rounded meridian. -/
structure LocalPair {C : Cobordism L N} (T : TwoLayer C 2)
    (i : Fin n ≃ {m // m ∈ T.lower.marks}) where
  bottom : Face T.lower.cut L
  compact : CompactSpace T.lower.cut.X
  bottomMap : bottom.map = T.lower.beforeStrip ∘ T.initial.incoming.map
  sep : Disjoint (range bottom.incl) (range T.lower.outgoing.incl)
  cov : range bottom.incl ∪ range T.lower.outgoing.incl = univ
  middle : HandleData.Closed.{0} d
  D : Cobordism L middle
  foot : Framing T.middle 2 (d+1-2)
  S : Step T.lower.outgoing D.outgoing foot
  base : S.glue.old ∘ bottom.map = D.incoming.map
  marks : List (Mark T.initialLevel D.W 2 (d+1-2))
  batch : Batch T.initial.outgoing 2 (d+1-2) D.outgoing
    (S.glue.old ∘ T.lower.beforeStrip) marks
  j : Fin (n+1) ≃ {m // m ∈ marks}
  fresh : (j (Fin.last n)).val.2 = S.glue.block
  previous : ∀ x : Fin n, (j x.castSucc).val =
    ((i x).val.1,S.glue.old ∘ (i x).val.2)
  e : C(disk 2,T.middle.X)
  r : HandleData.Sphere (d+1-2)
  roundFoot : RoundFoot foot r e
  link : Meridian S e r
  disk : ∀ x, T.lower.outgoing.map (e x) ∈ range T.lower.beforeStrip
  disjoint : ∀ y ∈ range link.b.a ∪ range link.motion, ∀ m ∈ T.lower.marks,
    D.outgoing.map y ∉ range (S.glue.old ∘ m.2)
  topLevel : HandleData.Closed.{0} d
  top : Cobordism L topLevel
  U : Step D.outgoing top.outgoing link.b
  upperBase : U.glue.old ∘ D.incoming.map = top.incoming.map

variable {C : Cobordism L N} {T : TwoLayer C 2} {i : Fin n ≃ {m // m ∈ T.lower.marks}}
structure LiftedFeet (P : LocalPair T i) where
  U : Step P.D.outgoing T.intermediate.outgoing P.link.b
  base : U.glue.old ∘ P.D.incoming.map = T.intermediate.incoming.map
  φ : Framing T.middle 3 (d-2) → Framing P.middle 3 (d-2)
  lift : ∀ m ∈ T.upper.marks,
    T.intermediate.outgoing.map ∘ m.1.a = U.glue.old ∘ P.D.outgoing.map ∘ (φ m.1).a ∧
    Disjoint (range (φ m.1).a) (range P.link.b.a)
  motion : ∀ m ∈ T.upper.marks, ∃ h : C(Surface 2 × unitInterval,P.D.W.X),
    (∀ x, h (x,0) = P.S.glue.old (T.lower.outgoing.map
      (m.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)))) ∧
    ∀ x, h (x,1) = P.D.outgoing.map ((φ m.1).a (⟨x.val.val,x.property⟩,⟨0,by simp⟩))

end IndexGeometry.TOP08.MarkedStabilization

namespace IndexGeometry.TOP08.LocalizedPairInsertion
open JointTopology HandleData SurgeryData LayerData Set MarkedStabilization

def insertType : Prop :=
  ∀ {d : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}, 5 ≤ d →
    ∀ (T : TwoLayer C 2), Nonempty L.X → ∀ {n : ℕ}
      (i : Fin n ≃ {m // m ∈ T.lower.marks}) (V : Set T.middle.X),
      IsOpen V → V.Nonempty →
      (∀ m ∈ T.upper.marks, Disjoint V (range m.1.a)) →
      (∀ y ∈ V, ∃ x : T.initialLevel.X, (∀ m ∈ T.lower.marks, x ∉ range m.1.a) ∧
        T.lower.outgoing.map y = T.lower.beforeStrip (T.initial.outgoing.map x)) →
      ∃ P : LocalPair T i, Nonempty (LiftedFeet P)

end IndexGeometry.TOP08.LocalizedPairInsertion
