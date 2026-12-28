import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAttachTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DAbsorb
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C3_2

noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set
open scoped ContDiff
universe u

def heightType : Prop :=
  ∀ (d : ℕ) (A e : ℝ), 0 < A → 0 < e → e < A →
    ∃ B : V d → ℝ, ContDiff ℝ ∞ B ∧ HasCompactSupport B ∧
      ∀ z, max 0 (A - ‖z‖^2) ≤ B z ∧ B z ≤ max 0 (A - ‖z‖^2) + e/2 ∧
        (e ≤ |A - ‖z‖^2| → B z = max 0 (A - ‖z‖^2))

def shrinkType : Prop :=
  ∀ {d : ℕ} {L : Closed.{u} d} (a : Framing L 1 d) (c : ℝ),
    0 < c → c ≤ 1 → ∀ U : Set L.X, IsOpen U → range a.a ⊆ U →
    ∃ (H : unitInterval × L.X → L.X) (K : Set L.X),
      IsAmbientIsotopy L.smooth H ∧ IsCompact K ∧ K ⊆ U ∧
      (∀ t x, x ∉ K → H (t,x) = x) ∧
      ∀ (t : unitInterval) (p : Wall 1 d), ∃ y : Disk d, y.val = (1-t.val+t.val*c) • p.2.val ∧
        H (t,a.a p) = a.a (p.1,y)

/-- The two ends are distinguished only by their images. The map back
to the original cobordism carries the full parametrizations of later feet. -/
def cancelType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A L M N : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {E : Cobordism A N}
    (c : Collared C) {z : Framing L 0 (d+1)}
    (Z : Step C.outgoing D.outgoing z) {a : Framing M 1 d}
    (T : Step D.outgoing E.outgoing a),
    Z.glue.old ∘ C.incoming.map = D.incoming.map →
    T.glue.old ∘ D.incoming.map = E.incoming.map →
    (∃ i : Sphere 1, ∀ p, D.outgoing.map (a.a p) ∈
      (@ite (Set D.W.X) (p.1 = i) (Classical.propDecidable _)  (range Z.glue.block) (range Z.glue.old))) →
    ∃ (F : E.W.X → C.W.X) (g : N.X → L.X),
      IsDiffeomorphism E.W.smooth C.W.smooth F ∧
      IsDiffeomorphism N.smooth L.smooth g ∧
      F ∘ E.outgoing.map = C.outgoing.map ∘ g ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        F (T.glue.old (Z.glue.old (c.left.j (x,s)))) = c.left.j (x,s)) ∧
      ∀ {k q : ℕ} (b : Framing N k q), ∃ b' : Framing L k q, b'.a = g ∘ b.a

end JointTopology.BallTube
