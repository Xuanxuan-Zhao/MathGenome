import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.SpheresDisks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixDualIncidence
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HCobordism
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SHemisphere

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.PairedLowerSpec
open Geometry JointTopology Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.SpheresDisks

variable {d k q n : ℕ} {L N : HandleData.Closed.{0} d}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y N}

/-- Positive length extension and its two parametrized ends. -/
structure Strip (P : HandleLayer F G k q) where
  layer : Layer P.cut Y N
  old : layer.old = P.afterStrip
  foot : ∀ x, (layer.foot x).val = P.outgoing.map x
  top : ∀ x, layer.strip (x,1) = G.map x

/-- A round foot of radius two in a chart. The radial coordinate increases
in the outward normal direction. -/
structure RoundFoot (a : Framing L 2 q) (r : HandleData.Sphere q)
    (e : C(disk 2,L.X)) where
  split : V q ≃ₗᵢ[ℝ] (WithLp 2 (ℝ × V (q-1)))
  south : (split r.val).ofLp = (-1,0)
  chart : V 2 × V (q-1) → L.X
  product : openProduct (ambient id) (charts L.smooth) chart
  wallEq : ∀ z, a.a z = chart ((2 + (split z.2.val).ofLp.1) • z.1.val,
    (split z.2.val).ofLp.2)
  diskEq : ∀ x, e x = chart (x.val,0)

structure Double where
  outside : disk 2 → Surface 2
  inside : disk 2 → Surface 2
  left : Topology.IsEmbedding outside
  right : Topology.IsEmbedding inside
  cover : ∀ x, x ∈ range outside ∨ x ∈ range inside
  meet : ∀ y, inside y ∈ range outside ↔ y ∈ (diskPair 2).subspace

/-- The order at the cut is retained when pushing the list into the body. -/
structure Order (P : HandleLayer F G k q) (lo : Fin n ≃ {m // m ∈ P.marks}) where
  hi : Fin n ≃ {m // m ∈ blocks P}
  push : ∀ i, (hi i).val = ((lo i).val.1,P.afterStrip ∘ (lo i).val.2)
  order : List (Fin n)
  atCut : order.map (fun i => (lo i).val) = P.marks
  atEnd : order.map (fun i => (hi i).val) = blocks P

structure LowerData (B : IncomingManifold) (n : ℕ) where
  D : MarkedCobordism B
  dim : D.M₁.dim = B.M.dim
  L : HandleData.Closed.{0} B.M.dim
  N : HandleData.Closed.{0} B.M.dim
  C : Cobordism L N
  a : B.M ≃ₜ L.X
  level : D.M₁ ≃ₜ N.X
  f : D.W ≃ₜ C.W.X
  smoothA : IsDiffeomorphism B.M.presentation L.smooth a
  smoothLevel : IsDiffeomorphism D.M₁.presentation N.smooth level
  smoothF : IsDiffeomorphism D.W.presentation C.W.smooth f
  incoming : f ∘ D.incoming.incl = C.incoming.map ∘ a
  outgoing : f ∘ D.outgoing.incl = C.outgoing.map ∘ level
  collars : Collared C
  initialLevel : HandleData.Closed.{0} B.M.dim
  initial : Cobordism L initialLevel
  cylinder : Cylinder initial
  P : HandleLayer initial.outgoing C.outgoing 2 (B.M.dim+1-2)
  lowerBase : P.old ∘ initial.incoming.map = C.incoming.map
  strip : Strip P
  reverseInitial : Cobordism N N
  reverseCylinder : Cylinder reverseInitial
  reverseTop : ∀ x, reverseCylinder.j (x,1) = reverseInitial.outgoing.map x
  rev : HandleLayer reverseInitial.outgoing C.incoming (B.M.dim+1-2) 2
  reverseBase : rev.old ∘ reverseInitial.incoming.map = C.outgoing.map
  reverseStrip : Strip rev
  separate : Disjoint (range collars.left.j) (range collars.right.j)
  incomingGerm : ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < collars.left.width ∧
    ∀ a (t : unitInterval) (s : Ico (0 : ℝ) collars.left.width), t.val ≤ δ →
      s.val = r * t.val → P.old (cylinder.j (a,t)) = collars.left.j (a,s)
  outgoingGerm : ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < collars.right.width ∧
    ∀ a (t : unitInterval) (s : Ico (0 : ℝ) collars.right.width), t.val ≤ δ →
      s.val = r * t.val → rev.old (reverseCylinder.j (a,t)) = collars.right.j (a,s)
  cleanLeft : Disjoint (range collars.left.j) (range strip.layer.strip)
  cleanRight : Disjoint (range collars.right.j) (range reverseStrip.layer.strip)
  lo : Fin n ≃ {m // m ∈ P.marks}
  back : Fin n ≃ {m // m ∈ rev.marks}
  forwardOrder : Order P lo
  reverseOrder : Order rev back
  clean : ∀ i, Disjoint (range collars.left.j) (range (forwardOrder.hi i).val.2) ∧
    Disjoint (range collars.right.j) (range (reverseOrder.hi i).val.2)
  exchange : ∀ i z, P.outgoing.map ((back i).val.1.a z) = (lo i).val.2 (free z)
  throughStrip : ∀ i z, strip.layer.strip ((back i).val.1.a z,0) =
    (forwardOrder.hi i).val.2 (free z)
  r : Fin n → HandleData.Sphere (B.M.dim+1-2)
  exterior : Fin n → C(disk 2,initialLevel.X)
  round : ∀ i, RoundFoot (lo i).val.1 (r i) (exterior i)
  apart : Pairwise fun i j => Disjoint (range (round i).chart) (range (round j).chart)
  boundary : ∀ i (x : disk 2) (h : ‖x.val‖ = 1),
    exterior i x = (lo i).val.1.a (rim (⟨x.val,h⟩,r i))
  J : Fin n → Double
  t : Fin n → C(Surface 2,N.X)
  old : ∀ i x, P.outgoing.map (t i ((J i).outside x)) =
    P.beforeStrip (initial.outgoing.map (exterior i x))
  freeEq : ∀ i x, P.outgoing.map (t i ((J i).inside x)) =
    (lo i).val.2 (OneLayer.coord 2 x,SHemisphere.edge (r i))
  T : Fin n → Surgery.Datum D.M₁ 2 (B.M.dim-3)
  A : Fin n → Surgery.Datum D.M₁ 2 (B.M.dim-3)
  sep : Pairwise fun i j => Disjoint (range (Sum.elim T A i).a) (range (Sum.elim T A j).a)
  motion : ∀ i, ∃ H : C(unitInterval × Surgery.S 2,D.M₁),
    (∀ x : Surface 2, level (H (0,P202.SpheresDisks.diskBoundaryHomeomorph 3 x)) = t i x) ∧
      ∀ u, H (1,u) = Surgery.core (T i) u
  aux : ∀ i, ∃ (b : D.M₁) (H : C(unitInterval × Surgery.S 2,D.M₁)),
    (∀ u, H (0,u) = b) ∧ ∀ u, H (1,u) = Surgery.core (A i) u

abbrev LowerData.M {B : IncomingManifold} (D : LowerData B n) := D.D.M₁

def statement : Prop := ∀ B : IncomingManifold, 5 ≤ B.M.dim →
  ∀ n : ℕ, 0 < n → Nonempty (LowerData B n)

end IndexGeometry.TOP08.PairedLowerSpec
