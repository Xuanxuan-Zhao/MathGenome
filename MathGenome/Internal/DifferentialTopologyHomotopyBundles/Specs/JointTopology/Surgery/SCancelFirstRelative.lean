import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCancelFirstPresentation

noncomputable section
namespace JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
open Set Filter Topology HandleData SurgeryData SmoothManifolds Domain
open CancelData (Point Width H P Y)
open FramedFilling Radial
open scoped ContDiff
universe u

section
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : Closed.{u} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {C : Cobordism A L} {D : Cobordism A M}
  (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N)
  {B : PlaneChart p} {w : B.WidthChoice}

/-- Topological identification relative to the deep collar. No smooth
compatibility across the attaching wall is part of this structure. -/
structure Relative (G : UnionSpace w.transition) (c₀ : Collared C) (e : Width) where
  push : Pushout C.W D.W (C.outgoing.map ∘ a.a)
  fixed : ∀ x, push.old =ᶠ[𝓝 (C.incoming.map x)] S.glue.old
  smooth : ∀ x ∈ Deep.outside c₀, matchesAt (charts C.W.smooth) (charts D.W.smooth) push.old x
  put : G.Z → D.W.X
  emb : IsOpenEmbedding ((region G e).domRestrict put)
  image : put '' region G e = collarBlock c₀ push
  overlap : ∀ t : CollarDom c₀.right, c₀.right.width/2 < t.2.val →
    push.old (c₀.right.j t) = put (inward G c₀.right t)
  deep : ∀ x : region G e, height G x.val < -(w.ε/2) →
    matchesAt (fun s f z => plots G s (Subtype.val ∘ f) z) (charts D.W.smooth)
      ((region G e).domRestrict put) x

end

def relativeBaseType : Prop :=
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
      ∃ e : Width, e.val ≤ p.w.val ∧ Nonempty (Relative S p G c₀ e)

variable {d k q : ℕ} [NeZero k] [NeZero q]
  {A L M : Closed.{u} d} {C : Cobordism A L} {D : Cobordism A M}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {e : Width} {c : Collared C}

/-- The marked comparison needs a local change only on the positive side
of a compact part of the wall. No global inverse for g is required. -/
def WallRepair (R : Relative S p G c e) : Prop :=
  (∀ x : w.main, ‖x.val.2.2‖ ≤ p.δ.val → Y x.val ≤ 3 → H p.r e x.val = 0 →
    -x.val.2.1 - P x.val ≤ p.σ → ∀ y, p.axial x.val y →
      R.put (G.chart x) = D.outgoing.map y
) ∧
  (∀ b : band p.T p.ρ, p.σ < longitude (p.ρ • b.val.2.val) (edge p.T p.ρ b.val) →
    ‖(FramedFilling.flat p.T p.ρ b).2‖ ≤ p.δ.val →
    ∀ x : w.main, x.val = ((FramedFilling.flat p.T p.ρ b).1,0,(FramedFilling.flat p.T p.ρ b).2) →
      R.put (G.chart x) = D.outgoing.map (p.N.a b.val)) ∧
  let test := fun (F : G.Z → D.W.X) (z : region G e) =>
    matchesAt (fun s f t => plots G s (Subtype.val ∘ f) t) (charts D.W.smooth)
      ((region G e).domRestrict F) z
  ∃ (K V : Set (Point k q)) (g : Point k q → Point k q),
    IsCompact K ∧ K ⊆ {x | x.2.1 = 0} ∧ IsOpen V ∧ Bornology.IsBounded V ∧
    K ⊆ V ∧ closure V ⊆ w.main ∩ {x | 0 < H p.r e x} ∧
    ContDiffOn ℝ ∞ g V ∧ MapsTo g V (w.main ∩ {x | 0 < H p.r e x}) ∧
    (∀ x ∈ K, Function.Injective (fderiv ℝ g x)) ∧
    (∀ x ∈ V, x.2.1 = 0 → g x = x) ∧
    (∀ x ∈ V, x.2.1 ≤ 0 → (g x).2.1 ≤ 0) ∧
    (∀ x ∈ V, 0 ≤ x.2.1 → 0 ≤ (g x).2.1) ∧
    (∀ x ∈ V, x.2.1 = 0 → x ∉ K → g =ᶠ[𝓝 x] id) ∧
    (∀ z : region G e, z.val ∉ G.chart '' {x : w.main | x.val ∈ K} → test R.put z) ∧
    ∃ F : G.Z → D.W.X,
      (∀ y : w.main, y.val ∈ V → 0 < y.val.2.1 →
        ∀ hy : g y.val ∈ w.main, F (G.chart y) = R.put (G.chart ⟨g y.val,hy⟩)) ∧
      (∀ z ∉ G.chart '' {y : w.main | y.val ∈ V ∧ 0 < y.val.2.1}, F z = R.put z) ∧
      ∀ x ∈ K, ∃ hx : x ∈ w.main, ∃ hz : G.chart ⟨x,hx⟩ ∈ region G e,
        test F ⟨G.chart ⟨x,hx⟩,hz⟩

end JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam
