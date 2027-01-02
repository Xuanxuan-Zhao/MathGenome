import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideExchangeCore

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
open SmoothManifolds
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

structure InnerBlock (C : Region.{u} d) (g : C.W.X → ℝ) (a b : ℝ) (k q : ℕ) (size : ℝ) where
  dim : k + q = d+1
  interval : 0 ≤ a ∧ a < b ∧ b ≤ 1
  pos : 0 < size
  inner : block k q size → C.W.X
  emb : IsEmbedding inner
  smooth : ∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) inner z
  time : ∀ z, g (inner z) = a + (b-a)*((f z.val + 1)/2)
  foot : Wall k q → C.W.X
  free : Wall q k → C.W.X
  low : ∀ p, ∃ z, z.val = QuadraticData.bottom size p ∧ inner z = foot p
  high : ∀ p, ∃ z, z.val = (QuadraticData.bottom size p).swap ∧ inner z = free p
  left : IsEmbedding foot ∧ range foot ⊆ level g a ∧
    ∀ z, matchesAt (wallPlots k q) (charts C.W.smooth) foot z
  right : IsEmbedding free ∧ range free ⊆ level g b ∧
    ∀ z, matchesAt (wallPlots q k) (charts C.W.smooth) free z
  critical : ∃ z, z.val = 0 ∧ HasIndex C.W.smooth g (inner z) k ∧
    ∀ x ∈ slab g a b, IsCritical C.W.smooth g x ↔ x = inner z

structure MarkedBlocks (P : Piece H a b k q) (Q : Piece H b c i j) (S : Schedule P Q) where
  L : Track P i j
  D : Track Q q k
  linkL : L.high = Q.foot
  linkD : D.low = P.free
  graphL : ∀ p, P.graph (L.low p) (Q.foot p)
  graphD : ∀ p, Q.graph (P.free p) (D.high p)
  apart : Disjoint (range P.inner ∪ range D.run) (range L.run ∪ range Q.inner)
  escape : ∃ r : Radius, ∀ p, p.1.2.val < r.val →
    C.side p ∉ (range P.inner ∪ range D.run) ∪ (range L.run ∪ range Q.inner)
  advanced : InnerBlock C S.read a (cut a b c) i j Q.size
  postponed : InnerBlock C S.read (cut a b c) c k q P.size
  earlyImage : range advanced.inner = (range L.run ∪ range Q.inner) ∩ slab S.read a (cut a b c)
  lateImage : range postponed.inner = (range P.inner ∪ range D.run) ∩ slab S.read (cut a b c) c
  foot : advanced.foot = L.low
  free : postponed.free = D.high
  bottom : ∃ s ∈ Ioo a ((a+b)/2), S.later.map s = cut a b c ∧
    StraightOn P (firstTime P) (Icc a s) ∧ ∀ p, postponed.foot p = H.flow.move (P.foot p) s
  top : ∃ u ∈ Ioo ((b+c)/2) c, S.earlier.map u = cut a b c ∧
    StraightOn Q (last Q) (Icc u c) ∧ ∀ p, advanced.free p = H.flow.move (Q.free p) u
  earlyRim : ∀ (w : Rim i j) (t : Icc a (cut a b c)), ∃ v z,
    S.earlier.map v = t.val ∧ z.val = recover (dirs w,relativeTime a (cut a b c) t.val,Q.size) ∧
    (v ∈ Icc b c → ∃ y, y.val = recover (dirs w,relativeTime b c v,Q.size) ∧
      advanced.inner z = Q.inner y) ∧
    ∀ h : v ∈ Icc a b, advanced.inner z = L.run (rim w,⟨v,h⟩)
  lateRim : ∀ (w : Rim k q) (t : Icc (cut a b c) c), ∃ v z,
    S.later.map v = t.val ∧ z.val = recover (dirs w,relativeTime (cut a b c) c t.val,P.size) ∧
    (v ∈ Icc a b → ∃ y, y.val = recover (dirs w,relativeTime a b v,P.size) ∧
      postponed.inner z = P.inner y) ∧
    ∀ h : v ∈ Icc b c, postponed.inner z = D.run (rim w.swap,⟨v,h⟩)

def markedBlocksType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} {S : Schedule P Q},
    Disjoint (range P.free) (range Q.foot) → Prepared P Q S → Nonempty (MarkedBlocks P Q S)

end IndexGeometry.TOP08.SideMorse.Exchange
