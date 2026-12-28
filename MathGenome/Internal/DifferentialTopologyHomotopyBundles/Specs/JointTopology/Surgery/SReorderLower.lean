import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SReorder

noncomputable section
namespace JointTopology.ReorderData
open HandleData SurgeryData Set Topology
universe u

/-- Commute a matched pair past the omitted lower handles at any given
single upper cut. The old and new comparisons use the marked cut levels. -/
def lowerType : Prop :=
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
  ∀ (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower),
  let c := (P.upper.marks.get (m.partner i)).1
  ∀ (N : Closed.{u} d) (D : Cobordism A N) (L : Collared D)
    (S : Step P.intermediate.outgoing D.outgoing c),
    S.glue.old ∘ P.intermediate.incoming.map = D.incoming.map →
    Disjoint (closure S.glue.rounding.zone) (range D.incoming.map) →
  ∀ (e : PatchMap P.middle N), e.src = (range c.a)ᶜ →
    (∀ x : e.src, D.outgoing.map (e.map x) = S.glue.old (P.intermediate.outgoing.map x.val)) →
  ∃ (endPair : Closed.{u} d) (pairBody : Cobordism A endPair)
    (first : TwoLayer pairBody k) (sameStart : first.initialLevel = P.initialLevel)
    (single : Matching first.lower first.upper) (chosen : Index first.lower),
    (∀ j : Index first.lower, j = chosen) ∧
    HEq (first.lower.marks.get chosen).1 (P.lower.marks.get i).1 ∧
  ∃ common : PatchMap P.middle first.middle,
    common.src ⊆ patch P.lower i ∧ faceSet P.lower i ⊆ common.src ∧
    (∀ x : common.src, ∀ z,
      P.lower.outgoing.map x.val = (P.lower.marks.get i).2 z ↔
      first.lower.outgoing.map (common.map x) = (first.lower.marks.get chosen).2 z) ∧
    Carries common c.a (first.upper.marks.get (single.partner chosen)).1.a ∧
  ∃ (lowerRest : HandleLayer pairBody.outgoing D.outgoing k (d+1-k))
    (labels : {j : Index P.lower // j ≠ i} ≃ Index lowerRest)
    (oldPatch : PatchMap P.initialLevel endPair),
    (∀ x : oldPatch.src,
      first.upper.outgoing.map (oldPatch.map x) =
        first.upper.beforeStrip (first.lower.old
          (first.initial.outgoing.map (cast (congrArg (fun T : Closed d => T.X) sameStart.symm) x.val)))) ∧
    (∀ j, Carries oldPatch (P.lower.marks.get j.val).1.a
      (lowerRest.marks.get (labels j)).1.a) ∧
    lowerRest.old ∘ pairBody.incoming.map = D.incoming.map ∧
    (∀ j, ∀ z ∈ freeFace k (d+1-k), ∃ x : e.src,
      P.lower.outgoing.map x.val = (P.lower.marks.get j.val).2 z ∧
      lowerRest.outgoing.map (e.map x) = (lowerRest.marks.get (labels j)).2 z) ∧
    (∀ j (x : e.src), e.map x ∈ collarSet lowerRest (labels j) →
      x.val ∈ faceSet P.lower j.val ∪ collarSet P.lower j.val) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ a (s : Ico (0:ℝ) first.collars.left.width)
      (t : Ico (0:ℝ) L.left.width), s.val = t.val → s.val < δ →
        lowerRest.old (first.collars.left.j (a,s)) = L.left.j (a,t)

end JointTopology.ReorderData
