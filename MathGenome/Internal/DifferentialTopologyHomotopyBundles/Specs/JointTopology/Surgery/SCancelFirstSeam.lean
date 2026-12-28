import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstRelative

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open HandleData SurgeryData SmoothManifolds FramedFilling
open CancelData (Width)
universe u

def firstSeamType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
    {C : Cobordism A L} {D : Cobordism A M} {a : Framing L k (q+1)}
    {N : Framing M (k+1) q} (S : Step C.outgoing D.outgoing a)
    (p : Prepared S.endMap N) (c₀ : Collared C),
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ B : PlaneChart p,
    (∀ v : Wall k (q+1), let x := FirstChart.block p.axes (v.1.val,v.2.val)
      ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v) →
    (∀ b : band p.T p.ρ, ∃ y : B.U, y.val = FramedFilling.flat p.T p.ρ b ∧
      ∃ t : complement a, B.put y = t.val ∧ S.endMap.keep t = p.N.a b.val) →
    ∀ (w : B.WidthChoice) (G : UnionSpace w.transition),
      ∃ c : Collared C, ∃ e : Width, e.val ≤ p.w.val ∧ ∃ R : Relative S p G c e, WallRepair R

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
