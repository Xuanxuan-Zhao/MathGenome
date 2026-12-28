import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.Handles

noncomputable section
namespace JointTopology.GlueData
open SmoothManifolds ModelData OrientationData HandleData Topology Set
universe u
variable {n : ℕ}

structure Input (n : ℕ) where
  M : Body.{u} (n+1)
  N : Body.{u} (n+1)
  cm : CompactSpace M.X
  cn : CompactSpace N.X
  A : Closed.{u} n
  B : Closed.{u} n
  F : Face M A
  G : Face N B
  L : Collar A.smooth M F.map
  R : Collar B.smooth N G.map
  h : A.X → B.X
  diffeo : IsDiffeomorphism A.smooth B.smooth h

variable (D : Input.{u} n)

abbrev Strip := D.A.X × Ioo (-D.L.width) D.R.width

structure Space where
  Y : Type u
  [top : TopologicalSpace Y]
  compact : CompactSpace Y
  hausdorff : T2Space Y
  countable : SecondCountableTopology Y
  i : D.M.X → Y
  j : D.N.X → Y
  left : IsEmbedding i
  right : IsEmbedding j
  meet : ∀ x y, i x = j y ↔ ∃ a, D.F.map a = x ∧ D.G.map (D.h a) = y
  quotient : IsQuotientMap (Sum.elim i j)
  seam : Strip D → Y
  patch : IsOpenEmbedding seam
  minus : ∀ z (hz : z.2.val ≤ 0), seam z =
    i (D.L.j (z.1, ⟨-z.2.val, neg_nonneg.mpr hz, by simpa using neg_lt_neg z.2.property.1⟩))
  plus : ∀ z (hz : 0 ≤ z.2.val), seam z =
    j (D.R.j (D.h z.1, ⟨z.2.val, hz, z.2.property.2⟩))

attribute [instance] Space.top

def reverses (o : Orientation D.M.smooth) (p : Orientation D.N.smooth) : Prop :=
  ∃ (a : Orientation D.A.smooth) (b : Orientation D.B.smooth)
    (l : Orientation D.F.natural) (r : Orientation D.G.natural),
    DetData.IsBoundaryOrientation o l ∧ DetData.IsBoundaryOrientation p r ∧
    signed a l D.F.incl false ∧ signed b r D.G.incl false ∧ signed a b D.h true

def topologyType : Prop := ∀ {n : ℕ} (D : Input.{u} n), Nonempty (Space D)

def glueType : Prop := ∀ {n : ℕ} (D : Input.{u} n) (Q : Space D),
  ∃ (k : ModelKind) (S : Manifold (n+1) k Q.Y),
    IsSmoothEmbedding D.M.smooth S Q.i ∧ IsSmoothEmbedding D.N.smooth S Q.j ∧
    (∀ x ∉ range D.F.map, matchesAt (charts D.M.smooth) (charts S) Q.i x) ∧
    (∀ y ∉ range D.G.map, matchesAt (charts D.N.smooth) (charts S) Q.j y) ∧
    openProduct (pair (charts D.A.smooth) (ambient Subtype.val)) (charts S) Q.seam ∧
    boundary S = Q.i '' (boundary D.M.smooth \ range D.F.map) ∪
      Q.j '' (boundary D.N.smooth \ range D.G.map) ∧
    ∀ o p, reverses D o p → ∃ q : Orientation S, signed o q Q.i false ∧ signed p q Q.j false

def zeroType : Prop := ∀ (M N : Body.{u} 0), CompactSpace M.X → CompactSpace N.X →
  CompactSpace (M.X ⊕ N.X) ∧
  ∃ S : Manifold 0 .euclidean (M.X ⊕ N.X), IsBoundaryless S ∧
    openProduct (charts M.smooth) (charts S) Sum.inl ∧
    openProduct (charts N.smooth) (charts S) Sum.inr ∧
    ∀ (o : Orientation M.smooth) (p : Orientation N.smooth),
      ∃ q : Orientation S, signed o q Sum.inl false ∧ signed p q Sum.inr false

end JointTopology.GlueData
