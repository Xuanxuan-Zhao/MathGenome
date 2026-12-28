import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCrossingNormalize

noncomputable section
namespace JointTopology.Cancellation
open HandleData SurgeryData Crossing Filter Topology Set
universe u

/-- In the interior of the free face the belt is x = 0. The derivative
of x on the attaching sphere is an isomorphism exactly at a transverse
intersection (paper.tex 4757–4764). Both sphere charts are existential. -/
def SingleCrossing {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k (q+1)}
    (B : Replacement a M) (F : Framing M (k+1) q) : Prop :=
  ∃ (c : Coordinates k) (b : Coordinates q), Chart c ∧ Chart b ∧
    F.a (c.symm 0,disk 0) = B.insert (b.symm 0,disk 0) ∧
    attaching F ∩ beltSphere B = {F.a (c.symm 0,disk 0)} ∧
    ∃ (X : V k → V k) (A : V k ≃L[ℝ] V k),
      (∀ᶠ u in 𝓝 (0 : V k), ∃ y x, F.a (c.symm u,disk 0) = B.insert (y,x) ∧
        x.val = X u) ∧ HasFDerivAt X (A : V k →L[ℝ] V k) 0

/-- TOP02-6-A1. Here n = d+1 = k+q+1 by the framing dimension. -/
def cancellationType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M P : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {E : Cobordism A P}
    (c : Collared C) (a : Framing L k (q+1)) (F : Framing M (k+1) q)
    (S : Step C.outgoing D.outgoing a) (T : Step D.outgoing E.outgoing F),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    T.glue.old ∘ D.incoming.map = E.incoming.map →
    SingleCrossing S.endMap F →
    ∃ (G : E.W.X → C.W.X) (g : P.X → L.X),
      IsDiffeomorphism E.W.smooth C.W.smooth G ∧ IsDiffeomorphism P.smooth L.smooth g ∧
      G ∘ E.outgoing.map = C.outgoing.map ∘ g ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        G (T.glue.old (S.glue.old (c.left.j (x,s)))) = c.left.j (x,s)

end JointTopology.Cancellation
