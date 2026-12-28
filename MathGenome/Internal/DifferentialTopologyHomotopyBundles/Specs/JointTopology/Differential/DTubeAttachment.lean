import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

noncomputable section
namespace JointTopology.BallTube
open HandleData SurgeryData Set Topology
open scoped ContDiff
universe u

def modelAttachmentType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {A L M : Closed.{u} d} {C : Cobordism A L}
    (c : Collared C) {D : Cobordism A M} {z : Framing L 0 (d+1)}
    (Z : Step C.outgoing D.outgoing z),
    Z.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ {e u : ℝ} {φ : ℝ → ℝ},
    let H : ℝ := 1/2
    let b : ℝ := 1/4
    let K := {p : V d × ℝ // φ ((p.2-b)-(H-p.2-‖p.1‖^2)) -
      ((p.2-b)+(H-p.2-‖p.1‖^2)) ≤ 0}
    0 < e → b + 2*e < u → u + 2*e < H → ContDiff ℝ ∞ φ →
    (∀ w, |w| ≤ φ w ∧ φ w ≤ |w| + e ∧ |deriv φ w| ≤ 1 ∧
      (e ≤ |w| → φ w = |w|)) →
    ∀ (J : K → D.W.X), IsEmbedding J → range J = range Z.glue.block →
    (∀ x, matchesAt (ambient Subtype.val) (charts D.W.smooth) J x) →
    ∀ (a : Framing M 1 d) (i : Sphere 1) (R : V d ≃ₗᵢ[ℝ] V d) (r : ℝ),
    0 < r → r ≤ 1 → r^2 < H-b-e →
    (∀ x : Disk d, ∃ p : K, p.val = (r • R x.val,b) ∧ D.outgoing.map (a.a (i,x)) = J p) →
    (∀ j : Sphere 1, j ≠ i → ∃ f : Disk d → L.X, IsEmbedding f ∧
      (∀ x, matchesAt (ambient Subtype.val) (charts L.smooth) f x) ∧
      ∀ x : Disk d, ∃ y : Disk d, y.val = r • x.val ∧
        D.outgoing.map (a.a (j,x)) = Z.glue.old (C.outgoing.map (f y))) →
    ∃ B : Attachment D.W C.W (D.outgoing.map ∘ a.a),
      B.old ∘ D.incoming.map = C.incoming.map ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        B.old (Z.glue.old (c.left.j (x,s))) = c.left.j (x,s)) ∧
      (∀ x, B.old x ∈ range C.outgoing.map ↔ ∃ v : complement a, D.outgoing.map v.val = x) ∧
      (∀ p, B.block p ∈ range C.outgoing.map ↔ p ∈ freeFace 1 d) ∧
      let S := B.rounding
      (∀ p : angle S.radius,
        (S.change p).val.1 - (S.change p).val.2 = p.val.1 - p.val.2 ∧
        (p.val.1 + p.val.2 = -|p.val.1 - p.val.2| ↔
          (S.change p).val.1 + (S.change p).val.2 = S.graph (p.val.1 - p.val.2))) ∧
      (∀ p : Rim 1 d × S.domain, S.chart p ∈ range C.outgoing.map ↔
        S.graph (p.2.val.1 - p.2.val.2) = p.2.val.1 + p.2.val.2)

end JointTopology.BallTube
