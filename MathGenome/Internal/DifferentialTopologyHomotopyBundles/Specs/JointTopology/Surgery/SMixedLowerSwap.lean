import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SReorderLower

noncomputable section
namespace JointTopology.ReorderData
open HandleData SurgeryData Set Topology
universe u

def mixedLowerSwapType : Prop :=
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
  ∀ (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower),
  let H := P.lower
  let F := P.initial.outgoing
  let I := {j : Index H // j ≠ i}
  let q := d+1-k
  (∃ j : Index H, j ≠ i) →
  let c := (P.upper.marks.get (m.partner i)).1
  ∀ (N : Closed.{u} d) (D : Cobordism A N) (_L : Collared D)
    (Supper : Step P.intermediate.outgoing D.outgoing c),
    Supper.glue.old ∘ P.intermediate.incoming.map = D.incoming.map →
    Disjoint (closure Supper.glue.rounding.zone) (range D.incoming.map) →
  ∀ (e : PatchMap P.middle N), e.src = (range c.a)ᶜ →
    (∀ x : e.src, D.outgoing.map (e.map x) =
      Supper.glue.old (P.intermediate.outgoing.map x.val)) →
  ∀ (U : Body.{u} (d+1)) (X : Closed.{u} d) (E : Face U X)
    (S : Step F E (H.marks.get i).1) (f : U.X → H.cut.X)
    (ms : List (Mark X H.cut k q)) (p : Batch E k q H.outgoing f ms)
    (α : I ≃ Fin ms.length),
    let R : HandleLayer E H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,f,ms,p,id,.skip⟩
    (f ∘ S.glue.old ∘ P.initial.incoming.map = H.beforeStrip ∘ P.initial.incoming.map ∧
    (∀ y : P.middle.X, ∀ w : Wall q k,
      H.outgoing.map y = (H.marks.get i).2 (free w) ↔
      H.outgoing.map y = f (S.glue.block (free w))) ∧
    (∀ j : I, E.map ∘ (ms.get (α j)).1.a =
      S.glue.old ∘ F.map ∘ (H.marks.get j.val).1.a) ∧
    (∀ j : I, ∀ y : P.middle.X, ∀ z ∈ freeFace k q,
      H.outgoing.map y = (H.marks.get j.val).2 z ↔
      H.outgoing.map y = (ms.get (α j)).2 z) ∧
    ∀ j : I, collarSet R (α j) ⊆ faceSet H j.val ∪ collarSet H j.val) →
  ∀ (V : Step H.outgoing D.outgoing c),
    V.glue.old ∘ H.beforeStrip ∘ P.initial.incoming.map = D.incoming.map →
    V.glue.rounding.zone = Supper.glue.rounding.zone →
    V.endMap = Supper.endMap →
    (∀ x : e.src, D.outgoing.map (e.map x) = V.glue.old (H.outgoing.map x.val)) →
  ∀ (b : Framing X (k+1) (d-k)),
    H.outgoing.map ∘ c.a = f ∘ E.map ∘ b.a →
    (∀ l : Fin ms.length, Disjoint (range b.a) (range (ms.get l).1.a)) →
  ∃ (Y : Body.{u} (d+1)) (B₁ : Closed.{u} d) (G : Face Y B₁)
    (T : Step E G b) (H₁ : HandleLayer G D.outgoing k q) (β : I ≃ Index H₁),
    H₁.old ∘ T.glue.old ∘ S.glue.old ∘ P.initial.incoming.map = D.incoming.map ∧
    (∀ j, G.map ∘ (H₁.marks.get (β j)).1.a =
      T.glue.old ∘ E.map ∘ (ms.get (α j)).1.a) ∧
    (∀ j, ∀ z ∈ freeFace k q, ∃ x : e.src,
      H.outgoing.map x.val = (H.marks.get j.val).2 z ∧
      H₁.outgoing.map (e.map x) = (H₁.marks.get (β j)).2 z) ∧
    ∀ j (x : e.src), e.map x ∈ collarSet H₁ (β j) →
      x.val ∈ faceSet H j.val ∪ collarSet H j.val

end JointTopology.ReorderData
