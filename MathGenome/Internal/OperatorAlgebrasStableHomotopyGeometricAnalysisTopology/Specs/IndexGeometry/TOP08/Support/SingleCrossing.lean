import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_10
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DBallTube

noncomputable section
namespace IndexGeometry.TOP08.SingleCrossing
open JointTopology HandleData SurgeryData Crossing Set Filter Topology
universe u

/-- The belt is the zero section in the marked free face. Transversality
means the derivative onto the normal disk coordinates is surjective. -/
def TransverseOnce {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k (q+1)}
    (R : Replacement a M) (b : Framing M (k+1) q) : Prop :=
  ∃ c : Coordinates k, Chart c ∧
    (∀ t, b.a (t,disk 0) ∈ beltSphere R ↔ t = c.symm 0) ∧
    ∃ X : V k → V k,
      (∀ᶠ u in 𝓝 (0 : V k), ∃ p, R.insert p = b.a (c.symm u,disk 0) ∧ X u = p.2.val) ∧
      Function.Surjective (fderiv ℝ X 0)

def bridgeType : Prop :=
  ∀ {d k q : ℕ} {L M : Closed.{u} d} {a : Framing L k (q+1)}
    {R : Replacement a M} {b : Framing M (k+1) q},
    TransverseOnce R b → Cancellation.SingleCrossing R b

def CarriesFeet {d : ℕ} (P L : Closed.{u} d) (g : P.X → L.X) : Prop :=
  ∀ {i j : ℕ} (b : Framing P i j), ∃ b' : Framing L i j, b'.a = g ∘ b.a

def cancelType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M P : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {E : Cobordism A P}
    (c : Collared C) {a : Framing L k (q+1)} {b : Framing M (k+1) q}
    (S : Step C.outgoing D.outgoing a) (T : Step D.outgoing E.outgoing b),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    T.glue.old ∘ D.incoming.map = E.incoming.map →
    TransverseOnce S.endMap b →
    ∃ (G : E.W.X → C.W.X) (g : P.X → L.X),
      IsDiffeomorphism E.W.smooth C.W.smooth G ∧ IsDiffeomorphism P.smooth L.smooth g ∧
      G ∘ E.outgoing.map = C.outgoing.map ∘ g ∧ CarriesFeet P L g ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        G (T.glue.old (S.glue.old (c.left.j (x,s)))) = c.left.j (x,s)

def zeroType : Prop := BallTube.cancelType.{u}

/-- A matched presentation gives a product with the prescribed incoming
collar coordinate near zero and an outgoing identification back to A. -/
def matchedType : Prop :=
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
    ∀ P : TwoLayer C k, ReorderData.Matching P.lower P.upper →
    ∃ (J : Cylinder C) (g : B.X → A.X),
      IsDiffeomorphism B.smooth A.smooth g ∧ CarriesFeet B A g ∧
      (∀ y, J.j (g y,1) = C.outgoing.map y) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) P.collars.left.width) (t : unitInterval),
        s.val = t.val → s.val < ε → J.j (x,t) = P.collars.left.j (x,s)

end IndexGeometry.TOP08.SingleCrossing
