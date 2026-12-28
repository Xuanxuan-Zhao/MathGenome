import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstCompare

noncomputable section
namespace JointTopology.Cancellation.SignedChart
open Set Filter Topology
universe u
open HandleData SurgeryData SmoothManifolds
open CancelData (Point Width Radius P Q Y H firstRegion)
variable {d k q : ℕ} [NeZero k] [NeZero q] {L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q} {J : Replacement a M}
namespace PlaneChart
variable {p : Prepared J N} {B : PlaneChart p} {w : B.WidthChoice}
  (G : UnionSpace w.transition)
namespace Domain
def region (e : Width) : Set G.Z :=
  {z | height G z ≤ 0} ∪ G.chart '' {x | x.val ∈ firstRegion p.r e}
end Domain
end PlaneChart
end JointTopology.Cancellation.SignedChart

namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas
open Set Filter Topology HandleData SurgeryData SmoothManifolds Domain
open CancelData (Point Width Y P H)
open FramedFilling Radial
universe u
variable {d k q : ℕ} [NeZero k] [NeZero q]
  {A L M : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {e : Width} (c : Collared C)

namespace Deep

def outside : Set C.W.X :=
  (c.right.j '' {t | t.2.val ≤ c.right.width/2})ᶜ

end Deep

/-- The image of a collar together with the block in any presentation
of the glued space. The presentation can be changed by a homeomorphism
supported at the seam. -/
def collarBlock (P₀ : Pushout C.W D.W (C.outgoing.map ∘ a.a)) :=
  P₀.old '' range c.right.j ∪ range P₀.block

/-- Sufficient data at an arbitrarily reduced width. All statements
about the second attachment still use the original marking. -/
structure Presentation (G : UnionSpace w.transition) (c : Collared C) (e : Width) where
  push : Pushout C.W D.W (C.outgoing.map ∘ a.a)
  fixed : ∀ x, push.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old
  smooth : ∀ x ∈ Deep.outside c, matchesAt (charts C.W.smooth) (charts D.W.smooth) push.old x
  put : G.Z → D.W.X
  product : openProduct (fun s f z => plots G s (Subtype.val ∘ f) z)
    (charts D.W.smooth) ((region G e).domRestrict put)
  image : put '' region G e = collarBlock c push
  overlap : ∀ t : CollarDom c.right, c.right.width/2 < t.2.val → push.old (c.right.j t) = put (inward G c.right t)
  axis : ∀ x : w.main, ‖x.val.2.2‖ ≤ p.δ.val → Y x.val ≤ 3 → H p.r e x.val = 0 →
    -x.val.2.1 - P x.val ≤ p.σ → ∀ y, p.axial x.val y →
      put (G.chart x) = D.outgoing.map y
  disk : ∀ b : band p.T p.ρ, p.σ < longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) →
    ‖(FramedFilling.flat p.T p.ρ b).2‖ ≤ p.δ.val →
    ∀ x : w.main, x.val = ((FramedFilling.flat p.T p.ρ b).1,0,(FramedFilling.flat p.T p.ρ b).2) →
      put (G.chart x) = D.outgoing.map (p.N.a b.val)

def transferType : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q]
    {A L M : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
    {a : Framing L k (q+1)} {N : Framing M (k+1) q}
    {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
    {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
    {e : Width} {c : Collared C}, Presentation G c e → e.val ≤ p.w.val →
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∃ K : Comparison G c, K.Marked

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas
