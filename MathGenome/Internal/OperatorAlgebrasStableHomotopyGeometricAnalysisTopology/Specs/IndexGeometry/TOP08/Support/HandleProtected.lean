import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleBlockGeometry

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Protected
open JointTopology HandleData Set Topology P202.Cellular Structures Subdivision
open SmoothManifolds.CornerData SmoothManifolds.ModelData
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}

variable [CWStructure X]
variable {A : Atlas X (d+1)} {L U S : Set X} {c : ℕ → ℕ}
structure Layer (Q : Tri X) (T : Trace A S k q m) where
  E : T.Enlargement
  ext : ProductRegion X
  exterior : range ext.map = E.exterior
  coordinates : ∀ x ∈ E.outside, ∀ t, ∃ y : ↥ext.base, y.val = T.cyl (x,0) ∧ ext.map (y,t) = T.cyl (x,t)
  prism : Prism Q S ext
  regular : ext.regular A
  faces : CellularSet T.low ∧ CellularSet T.high ∧ CellularSet T.region
  blocks : ∀ i, CellularSet (E.block i) ∧ CellularSet (E.base i) ∧ CellularSet (E.wallSide i)
  collars : ∀ Y, Y = T.low ∨ Y = T.high →
    ∃ R : ProductRegion X, R.base = Y ∧ R.regular A ∧ Nonempty (Prism Q S R) ∧
      range R.map ⊆ T.region ∧ ∀ y ∈ Y, range R.map ∈ nhdsWithin y T.region

structure Slab (Q : Tri X) (S : Set X) (R : ProductRegion X) where
  prismMap : ProductRegion X
  bottom : prismMap.base = R.base
  top : prismMap.top = R.top
  image : range prismMap.map = range R.map
  side : prismMap.vertical S = S ∩ range R.map
  prisms : Prism Q S prismMap

structure AssemblyData (D : Schedule A L U S c) where
  cw : CWStructure X
  Q : @Tri X _ cw
  smooth : SmoothTriangulation A Q.K Q.h
  marked : letI := cw; CellularSet L ∧ CellularSet U ∧ CellularSet S
  initial : letI := cw; Slab Q S D.initial
  layers : letI := cw; ∀ n, Layer Q (D.trace n)
  strips : letI := cw; ∀ n, Slab Q S (D.after n)

def closedSpec : Prop :=
  ∀ {d} {M N : Closed.{0} d} {C : Cobordism M N} {c}
    (D : Schedule (patches C.W.smooth.smoothStructure.val)
      (range C.incoming.map) (range C.outgoing.map) ∅ c), SmoothSchedule D →
    Nonempty (AssemblyData D)

def sidedSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d}
    {W : CornerManifold (d+1) X} {L U S c} (p : Sided W L U S c), SmoothSided p →
    Nonempty (AssemblyData p.toSchedule)

end IndexGeometry.TOP08.HandleBlockGeometry.Protected
