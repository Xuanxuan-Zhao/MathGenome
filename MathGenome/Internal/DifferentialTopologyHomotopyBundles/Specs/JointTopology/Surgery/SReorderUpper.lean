import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SReorder

namespace JointTopology.ReorderData
open HandleData SurgeryData Set
universe u

/-- Factor the upper layer at a chosen matched handle, retaining the incoming germ. -/
def reorderUpperType : Prop :=
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
  ∀ (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower),
  let c := (P.upper.marks.get (m.partner i)).1
  let I := {j : Index P.lower // j ≠ i}
  ∃ (N : Closed.{u} d) (D : Cobordism A N) (L : Collared D)
    (S : Step P.intermediate.outgoing D.outgoing c) (e : PatchMap P.middle N),
    S.glue.old ∘ P.intermediate.incoming.map = D.incoming.map ∧
    Disjoint (closure S.glue.rounding.zone) (range D.incoming.map) ∧
    e.src = (range c.a)ᶜ ∧
    (∀ x : e.src, D.outgoing.map (e.map x) =
      S.glue.old (P.intermediate.outgoing.map x.val)) ∧
    ∃ (F : Cobordism A B) (H : HandleLayer D.outgoing F.outgoing (k+1) (d-k))
      (u : I ≃ Index H) (f : F.W.X → C.W.X),
      H.old ∘ D.incoming.map = F.incoming.map ∧
      (∀ j : I, Carries e (P.upper.marks.get (m.partner j.val)).1.a
        (H.marks.get (u j)).1.a) ∧
      IsDiffeomorphism F.W.smooth C.W.smooth f ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ a (s : Ico (0:ℝ) L.left.width)
        (t : Ico (0:ℝ) P.collars.left.width), s.val = t.val → s.val < δ →
        f (H.old (L.left.j (a,s))) = P.collars.left.j (a,t)

end JointTopology.ReorderData
