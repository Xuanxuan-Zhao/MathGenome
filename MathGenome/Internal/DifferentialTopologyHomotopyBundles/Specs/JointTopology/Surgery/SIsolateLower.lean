import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SReorderLower

noncomputable section
namespace JointTopology.ReorderData
open HandleData SurgeryData Set Topology
universe u

def isolateLowerType : Prop :=
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
  ∀ (P : TwoLayer C k) (_m : Matching P.lower P.upper) (i : Index P.lower),
  let H := P.lower
  let F := P.initial.outgoing
  let I := {j : Index H // j ≠ i}
  let q := d+1-k
  (∃ j : Index H, j ≠ i) →
  ∃ (U : Body.{u} (d+1)) (X : Closed.{u} d) (E : Face U X)
    (S : Step F E (H.marks.get i).1) (f : U.X → H.cut.X)
    (ms : List (Mark X H.cut k q)) (p : Batch E k q H.outgoing f ms)
    (α : I ≃ Fin ms.length),
    let R : HandleLayer E H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,f,ms,p,id,.skip⟩
    f ∘ S.glue.old ∘ P.initial.incoming.map = H.beforeStrip ∘ P.initial.incoming.map ∧
    (∀ y : P.middle.X, ∀ w : Wall q k,
      H.outgoing.map y = (H.marks.get i).2 (free w) ↔
      H.outgoing.map y = f (S.glue.block (free w))) ∧
    (∀ j : I, E.map ∘ (ms.get (α j)).1.a =
      S.glue.old ∘ F.map ∘ (H.marks.get j.val).1.a) ∧
    (∀ j : I, ∀ y : P.middle.X, ∀ z ∈ freeFace k q,
      H.outgoing.map y = (H.marks.get j.val).2 z ↔
      H.outgoing.map y = (ms.get (α j)).2 z) ∧
    ∀ j : I, collarSet R (α j) ⊆ faceSet H j.val ∪ collarSet H j.val

end JointTopology.ReorderData
