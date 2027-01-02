import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Subdivision
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result1_A4

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry
open JointTopology HandleData Set Topology P202.Cellular Structures Subdivision
open SmoothManifolds.CornerData SmoothManifolds.ModelData
open scoped unitInterval
open Classical
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}

abbrev Atlas (X : Type) (n : ℕ) := Set (Patch X (Euclidean n))

def tests (A : Atlas X d) : Plots X :=
  fun s f x => ContinuousAt f x ∧ ∀ c ∈ A, f x ∈ c.dom → ambient c.coord s f x

def cornerAtlas (W : CornerManifold d X) : Atlas X d :=
  (fun c : CornerChart d X => Patch.mk c.2.source (fun x => (c.2 x).val)) '' W.atlas

/-- Product coordinates on a regular slab or exterior. -/
structure ProductRegion (X : Type) [TopologicalSpace X] where
  base : Set X
  map : ↥base × I → X
  emb : IsEmbedding map
  zero : ∀ x, map (x,0) = x.val

def ProductRegion.top (R : ProductRegion X) := range (fun x => R.map (x,1))
def ProductRegion.vertical (R : ProductRegion X) (S : Set X) :=
  R.map '' {z | z.1.val ∈ S}

def restricted (A : Atlas X d) (Y : Set X) : Plots ↥Y :=
  fun s f x => tests A s (Subtype.val ∘ f) x

def ProductRegion.regular (R : ProductRegion X) (A : Atlas X d) :=
  ∀ z, matchesAt (pair (restricted A R.base) (ambient Subtype.val)) (tests A) R.map z

/-- The raw simultaneous attachment. No triangulation or enlargement is supplied. -/
structure Trace (A : Atlas X (d+1)) (side : Set X) (k q m : ℕ) where
  N : Body.{0} d
  compact : CompactSpace N.X
  cyl : N.X × I → X
  cylinder : IsEmbedding cyl
  foot : Fin m → Wall k q → N.X
  framed : ∀ i, IsEmbedding (foot i) ∧
    ∀ z, matchesAt (wallPlots k q) (charts N.smooth) (foot i) z
  apart : Pairwise fun i j => Disjoint (range (foot i)) (range (foot j))
  interiorFeet : ∀ i, Disjoint (range (foot i)) (boundary N.smooth)
  disk : Fin m → Handle k q → X
  disks : ∀ i, IsEmbedding (disk i)
  separate : Pairwise fun i j => Disjoint (range (disk i)) (range (disk j))
  glue : ∀ i p z, cyl p = disk i z ↔ ∃ w, p = (foot i w,1) ∧ wall w = z
  fixed : ∀ p, cyl p ∈ side ↔ p.1 ∈ boundary N.smooth
  away : ∀ i, Disjoint (range (disk i)) side
  product : ∀ z : N.X × I, z.1 ∉ ⋃ i, range (foot i) →
    matchesAt (pair (charts N.smooth) (ambient Subtype.val)) (tests A) cyl z
  bottom : ∀ x, matchesAt (charts N.smooth) (tests A) (fun y => cyl (y,0)) x

namespace Trace
variable {A : Atlas X (d+1)} {S : Set X} (T : Trace A S k q m)
def low := range (fun x => T.cyl (x,0))
def high := (T.cyl '' {p | p.2 = 1 ∧ p.1 ∉ ⋃ i, T.foot i '' {z | ‖z.2.val‖ < 1}}) ∪
  ⋃ i, T.disk i '' freeFace k q
def region := range T.cyl ∪ ⋃ i, range (T.disk i)
def smoothLevel (Y : Set X) : Prop :=
  ∃ (N : Body.{0} d) (j : N.X → X), CompactSpace N.X ∧ IsEmbedding j ∧ range j = Y ∧
    (∀ x, matchesAt (charts N.smooth) (tests A) j x) ∧ j ⁻¹' S = boundary N.smooth
end Trace

/-- The levels below and above each index include empty product levels.
Regular intervals can be cut into shorter intervals to insert empty levels. -/
structure Schedule (A : Atlas X (d+1)) (L U S : Set X) (c : ℕ → ℕ) where
  bound : ∀ n, d+1 < n → c n = 0
  initial : ProductRegion X
  start : initial.base = L
  trace : ∀ n : Fin (d+2), Trace A S n.val (d+1-n.val) (c n.val)
  after : Fin (d+2) → ProductRegion X
  face : ∀ n : Fin (d+2), (after n).base = (trace n).high
  cuts : ∀ n : Fin (d+2), Trace.smoothLevel (A := A) (S := S) (trace n).high
  first : (trace 0).low = initial.top
  next : ∀ n : Fin (d+1), (trace n.succ).low = (after n.castSucc).top
  last : (after (Fin.last (d+1))).top = U
  regular : ∀ R, R = initial ∨ R ∈ range after →
    R.regular A ∧ IsCompact R.base ∧ ∀ z, R.map z ∈ S ↔ z.1.val ∈ S
  past : ℕ → Set X
  begin_eq : past 0 = range initial.map
  meet : ∀ n : Fin (d+2), past n.val ∩ (trace n).region = (trace n).low
  join : ∀ n : Fin (d+2), (past n.val ∪ (trace n).region) ∩ range (after n).map = (trace n).high
  step : ∀ n : Fin (d+2), past (n.val+1) = past n.val ∪ (trace n).region ∪ range (after n).map
  full : ∀ n ≥ d+2, past n = univ

/-- Smooth product-sided input, with the two ordinary ends meeting the
vertical face along their boundaries in corner charts. -/
structure Sided (W : CornerManifold (d+1) X) (L U S : Set X) (c : ℕ → ℕ)
    extends Schedule (cornerAtlas W) L U S c where
  sideBase : Set X
  sideMap : ↥sideBase × I → X
  sideEmb : IsEmbedding sideMap
  base_eq : sideBase = L ∩ S
  fixed : ∀ x, sideMap (x,0) = x.val
  end_eq : range (fun x => sideMap (x,1)) = U ∩ S
  side_eq : range sideMap = S
  smooth : ∀ z, matchesAt (pair (restricted (cornerAtlas W) sideBase)
    (ambient Subtype.val)) (tests (cornerAtlas W)) sideMap z
  ends : Disjoint L U
  depth : ∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
    modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)

def Retracts (Y Z : Set X) : Prop :=
  Z ⊆ Y ∧ ∃ H, CoreData.Strong {x : ↥Y | x.val ∈ Z} H

namespace Trace
variable {A : Atlas X (d+1)} {S : Set X} (T : Trace A S k q m)

/-- The band is empty for a zero handle and for a full component. -/
structure Enlargement where
  band : Fin m → Rim k q × I → T.N.X
  emb : ∀ i, IsEmbedding (band i)
  smooth : ∀ i z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
    (charts T.N.smooth) (band i) z
  start : ∀ i x, band i (x,0) = T.foot i (rim x)
  meet : ∀ i p, band i p ∈ range (T.foot i) ↔ p.2 = 0
  apart : Pairwise fun i j => Disjoint (range (T.foot i) ∪ range (band i))
    (range (T.foot j) ∪ range (band j))
  inside : ∀ i, Disjoint (range (band i)) (boundary T.N.smooth)
  frontier_eq : ∀ i, frontier (range (T.foot i) ∪ range (band i)) =
    range (fun x => band i (x,1))

variable {T} (E : Enlargement T)
def Enlargement.footprint (i : Fin m) := range (T.foot i) ∪ range (E.band i)
def Enlargement.outside := (⋃ i, interior (E.footprint i))ᶜ
def Enlargement.block (i : Fin m) :=
  T.cyl '' {z | z.1 ∈ E.footprint i} ∪ range (T.disk i)
def Enlargement.base (i : Fin m) := (fun x => T.cyl (x,0)) '' E.footprint i
def Enlargement.wallSide (i : Fin m) := T.cyl '' {z | z.1 ∈ frontier (E.footprint i)}
def Enlargement.exterior := T.cyl '' {z | z.1 ∈ E.outside}
def bottomFoot (T : Trace A S k q m) (i : Fin m) := range (fun w => T.cyl (T.foot i w,0))

/-- Stretch the handle through the incoming cylinder, with the core
boundary on its bottom. The inner half is the original handle. -/
def Stretched (T : Trace A S k q m) (i : Fin m) (b : Handle k q → X) : Prop :=
  IsEmbedding b ∧
  (∀ x y : HandleData.Disk k, ∀ z, y.val = (2:ℝ) • x.val → b (x,z) = T.disk i (y,z)) ∧
  (∀ (x : HandleData.Disk k) (w : Wall k q) (t : I), x.val = (1 - t.val/2) • w.1.val →
    b (x,w.2) = T.cyl (T.foot i w,t)) ∧
  range b = T.cyl '' {z | z.1 ∈ range (T.foot i)} ∪ range (T.disk i)
end Trace

variable [CWStructure X]
def CellularSet (Y : Set X) : Prop := ∃ D : Subcomplex X, D.carrier = Y

/-- Each global simplex of the product lies affinely in a base prism.
Both the base and the marked vertical boundary have actual cell data. -/
structure Prism (Q : Tri X) (S : Set X) (R : ProductRegion X) where
  cw : CWStructure ↥R.base
  baseTri : @Tri ↥R.base _ cw
  marked : @Subcomplex ↥R.base _ cw
  mark : marked.carrier = {x | x.val ∈ S}
  baseCells : CellularSet R.base
  topCells : CellularSet R.top
  cells : CellularSet (range R.map)
  sideCells : CellularSet (R.vertical S)
  affine : ∀ s ∈ Q.K.faces,
    (∀ x : ↥(realization Q.K), x.val ∈ faceSet s → Q.h x ∈ range R.map) →
    ∃ t ∈ baseTri.K.faces, ∃ a : (Q.V → ℝ) →ᵃ[ℝ] ((baseTri.V → ℝ) × ℝ),
      ∀ z, (Q.h.symm (R.map z)).val ∈ faceSet s →
        (baseTri.h.symm z.1).val ∈ faceSet t ∧
        a (Q.h.symm (R.map z)).val = ((baseTri.h.symm z.1).val,z.2.val)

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
  common : ∀ i, E.block i ∩ range ext.map = E.wallSide i
  disjoint : Pairwise fun i j => Disjoint (E.block i) (E.block j)
  cover : T.region = range ext.map ∪ ⋃ i, E.block i
  retract : ∀ i, Retracts (E.block i) (range (T.disk i))
  wall : ∀ i, Retracts (E.base i ∪ E.wallSide i) (E.base i)
  foot : ∀ i, Retracts (E.base i) (T.bottomFoot i)
  collars : ∀ Y, Y = T.low ∨ Y = T.high →
    ∃ R : ProductRegion X, R.base = Y ∧ R.regular A ∧ Nonempty (Prism Q S R) ∧
      range R.map ⊆ T.region ∧ ∀ y ∈ Y, range R.map ∈ nhdsWithin y T.region

/-- Allow a new interval trivialization over a regular slab whose end
triangulations were constructed independently. -/
structure Slab (Q : Tri X) (S : Set X) (R : ProductRegion X) where
  prismMap : ProductRegion X
  bottom : prismMap.base = R.base
  top : prismMap.top = R.top
  image : range prismMap.map = range R.map
  side : prismMap.vertical S = S ∩ range R.map
  prisms : Prism Q S prismMap
  retract : Retracts (range R.map) (R.base ∪ (S ∩ range R.map))

def Adds (F : ℕ → Subcomplex X) (j : ℕ) (Y D : Set X) : Prop :=
  (F (j+1)).carrier = (F j).carrier ∪ Y ∧ (F j).carrier ∩ Y = D

def AddsProduct (F : ℕ → Subcomplex X) (j : ℕ) (S : Set X) (R : ProductRegion X) :=
  Adds F j (range R.map) (R.base ∪ R.vertical S)

structure Chronology (D : Schedule A L U S c) (Q : Tri X)
    (B : ∀ n, Layer Q (D.trace n)) where
  F : ℕ → Subcomplex X
  mono : Monotone fun j => (F j).carrier
  start : (F 0).carrier = L ∪ S
  first : AddsProduct F 0 S D.initial
  cut : ℕ → ℕ
  zero : cut 0 = 1
  step : ∀ n < d+2, cut (n+1) = cut n + 1 + c n + 1
  stop : ∀ n ≥ d+2, cut n = cut (d+2)
  finish : ∀ j ≥ cut (d+2), (F j).carrier = univ
  levels : ∀ n, (F (cut n)).carrier = D.past n ∪ S
  exterior : ∀ n : Fin (d+2), AddsProduct F (cut n.val) S (B n).ext
  block : ∀ (n : Fin (d+2)) (i : Fin (c n.val)), Adds F (cut n.val + 1 + i.val) ((B n).E.block i)
    ((B n).E.base i ∪ (B n).E.wallSide i)
  interval : ∀ n : Fin (d+2), AddsProduct F (cut n.val + 1 + c n.val) S (D.after n)

structure Grouped (D : Schedule A L U S c) where
  P : HandleHomology.Presentation X
  incoming : P.incoming = L ∪ S
  levels : ∀ n, P.F n = D.past n ∪ S
  counts : P.count = c
  dims : P.q = fun n => d+1-n
  stretched : ∀ n : Fin (d+2), ∀ i : Fin (c n.val),
    ∃ b, (D.trace n).Stretched i b ∧
      HEq (P.block n.val (Fin.cast (congrFun counts.symm n.val) i)) b

structure BlockTriangulation (D : Schedule A L U S c) where
  cw : CWStructure X
  finite : letI := cw; Finite (Σ n, Cell X n)
  Q : @Tri X _ cw
  smooth : SmoothTriangulation A Q.K Q.h
  marked : letI := cw; CellularSet L ∧ CellularSet U ∧ CellularSet S
  initial : letI := cw; Slab Q S D.initial
  layers : letI := cw; ∀ n, Layer Q (D.trace n)
  strips : letI := cw; ∀ n, Slab Q S (D.after n)
  stages : letI := cw; Chronology D Q layers
  grouped : Grouped D
  lift : ∀ (n : Fin (d+2)) (i : Fin (c n.val)),
    HandleData.Disk n.val → ↥((layers n).E.block i)
  continuous : ∀ n i, Continuous (lift n i)
  core_eq : ∀ (n : Fin (d+2)) i x,
    (lift n i x).val = grouped.P.block n.val
      (Fin.cast (congrFun grouped.counts.symm n.val) i)
      (LayerData.axis n.val (grouped.P.q n.val) x)
  boundary_eq : ∀ (n : Fin (d+2)) i (x : HandleData.Sphere n.val),
    (lift n i ⟨x.val,x.property.le⟩).val =
      (D.trace n).cyl ((D.trace n).foot i (x,⟨0,by simp⟩),0)

def orderedList (d : ℕ) (c : ℕ → ℕ) :=
  (List.range (d+2)).flatMap fun k => List.replicate (c k) (k,d+1-k)

def dual (d : ℕ) (c : ℕ → ℕ) (k : ℕ) := if k ≤ d+1 then c (d+1-k) else 0


namespace Trace
variable (T : Trace A S k q m)

def keptSet := (⋃ i, T.foot i '' {z | ‖z.2.val‖ < 1})ᶜ

def cylPlots : Plots (T.N.X × I) :=
  pair (charts T.N.smooth) (ambient Subtype.val)

/-- The new level, including both parametrized halves of every seam. -/
structure Replacement where
  M : Body.{0} d
  compact : CompactSpace M.X
  upper : M.X → X
  emb : IsEmbedding upper
  image : range upper = T.high
  smooth : ∀ x, matchesAt (charts M.smooth) (tests A) upper x
  side : upper ⁻¹' S = boundary M.smooth
  keep : ↥T.keptSet → M.X
  insert : Fin m → Wall q k → M.X
  kept : IsEmbedding keep
  inserted : ∀ i, IsEmbedding (insert i)
  apart : Pairwise fun i j => Disjoint (range (insert i)) (range (insert j))
  keepSmooth : ∀ x, matchesAt (fun s f t => charts T.N.smooth s (Subtype.val ∘ f) t)
    (charts M.smooth) keep x
  insertSmooth : ∀ i x, matchesAt (wallPlots q k) (charts M.smooth) (insert i) x
  meet : ∀ x i y, keep x = insert i y ↔ ∃ z : Rim k q,
    x.val = T.foot i (rim z) ∧ y = rim z.swap
  quotientMap : IsQuotientMap (Sum.elim keep (Function.uncurry insert))
  oldEnd : ∀ x, upper (keep x) = T.cyl (x.val,1)
  newEnd : ∀ i y, upper (insert i y) = T.disk i (SurgeryData.free y)
  width : ℝ
  pos : 0 < width
  seam : Fin m → Rim k q × Ioo (-width) width → M.X
  product : ∀ i, openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
    (charts M.smooth) (seam i)
  center : ∀ i p, p.2.val = 0 → seam i p = insert i (rim p.1.swap)
  sides : ∀ i p, (seam i p ∈ range keep ↔ 0 ≤ p.2.val) ∧
    (seam i p ∈ range (insert i) ↔ p.2.val ≤ 0)

def signedWall (i : Fin m) (z : Wall k q) : Prop :=
  ∃ (U : Set (Wall k q)) (r : ℝ), IsOpen U ∧ z ∈ U ∧ 0 < r ∧
    U ⊆ {p | ‖p.2.val‖ < 1} ∧
    ∃ (j : Band U r → X) (l : U × Ico (0 : ℝ) r → T.N.X × I)
      (h : U × Ico (0 : ℝ) r → Handle k q),
      openProduct (bandPlots U r) (tests A) j ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        T.cylPlots l ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        (handlePlots k q) h ∧
      (∀ p, p.2.val = 0 → l p = (T.foot i p.1.val,1) ∧ h p = wall p.1.val) ∧
      ∀ p t, p.2.val = t.val → j (p.1,t) = T.cyl (l p) ∧
        ∀ s, s.val = -t.val → j (p.1,s) = T.disk i (h p)

/-- Straighten the smooth graph by subtracting its boundary height.
The resulting coordinates are signed seam time and inward distance.
Only the comparison from the original three quadrants is topological. -/
structure RimChart (H : T.Replacement) (i : Fin m) where
  radius : ℝ
  support : ℝ
  pos : 0 < support
  small : support < radius
  domain : Set Plane
  half : domain ⊆ {p | 0 ≤ p.2}
  openHalf : ∃ O : Set Plane, IsOpen O ∧ domain = O ∩ {p | 0 ≤ p.2}
  change : (angle radius) ≃ₜ domain
  chart : Rim k q × domain → X
  emb : IsEmbedding chart
  product : ∀ z, matchesAt (seamPlots k q domain) (tests A) chart z
  neighborhood : ∀ z, range chart ∈ nhdsWithin (chart z) T.region
  edge : ∀ z, chart z ∈ T.high ↔ z.2.val.2 = 0
  collar : ∃ a : ℝ, 0 < a ∧ Ioo (-H.width) H.width ×ˢ Ico 0 a ⊆ domain
  signed : ∀ z t (h : (t.val, (0:ℝ)) ∈ domain),
    chart (z,⟨(t.val,0),h⟩) = H.upper (H.seam i (z,t))
  left : Rim k q × leftHalf radius → T.N.X × I
  right : Rim k q × quadrant radius → Handle k q
  leftProduct : openProduct (seamPlots k q _) T.cylPlots left
  rightProduct : openProduct (seamPlots k q _) (handlePlots k q) right
  leftFace : ∀ p, (left p).2 = 1 ↔ p.2.val.1 = 0
  rightWall : ∀ p, right p ∈ range wall ↔ p.2.val.1 = 0
  rightFree : ∀ p, right p ∈ freeFace k q ↔ p.2.val.2 = 0
  center : ∀ p, p.2.val = (0,0) → right p = wall (rim p.1)
  oldChart : ∀ p, T.cyl (left p) =
    chart (p.1, change ⟨p.2.val, p.2.property.1, Or.inl p.2.property.2⟩)
  blockChart : ∀ p, T.disk i (right p) =
    chart (p.1, change ⟨p.2.val, p.2.property.1, Or.inr p.2.property.2.2⟩)

def RimChart.zone {T : Trace A S k q m} {H : T.Replacement} {i} (R : T.RimChart H i) :=
  R.chart '' {p | (R.change.symm p.2).val ∈ square R.support}

end Trace

/-- Closed one-sided collar in a specified portion of the cobordism. -/
def IsEnd (A : Atlas X (d+1)) (S Y V : Set X) (R : ProductRegion X) : Prop :=
  R.base = Y ∧ R.regular A ∧ range R.map ⊆ V ∧
  (∀ y ∈ Y, range R.map ∈ nhdsWithin y V) ∧
  ∀ z, R.map z ∈ S ↔ z.1.val ∈ S

structure AttachmentCharts (T : Trace A S k q m) where
  dim : k + q = d+1
  H : T.Replacement
  rimChart : ∀ i, T.RimChart H i
  original : ∀ z, T.cyl z ∉ ⋃ i, (rimChart i).zone →
    (∀ i w, z ≠ (T.foot i w,1)) → matchesAt T.cylPlots (tests A) T.cyl z
  added : ∀ i p, T.disk i p ∉ (rimChart i).zone → p ∉ range wall →
    matchesAt (handlePlots k q) (tests A) (T.disk i) p
  glue : ∀ i z, T.cyl (T.foot i z,1) ∉ (rimChart i).zone → T.signedWall i z
  /-- Open support neighborhoods only. The closed enlarged blocks and
  their frontier equations are constructed in the triangulation. -/
  tube : Fin m → Set T.N.X
  room : ∀ i, IsOpen (tube i) ∧ range (T.foot i) ⊆ tube i
  collared : ∀ i, ∃ f : Rim k q × Ico (0:ℝ) 1 → T.N.X,
    IsEmbedding f ∧
    (∀ z, matchesAt (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
      (charts T.N.smooth) f z) ∧
    (∀ z, z.2.val = 0 → f z = T.foot i (rim z.1)) ∧
    (∀ z, f z ∈ range (T.foot i) ↔ z.2.val = 0) ∧
    tube i = range (T.foot i) ∪ range f
  apart : Pairwise fun i j => Disjoint (closure (tube i)) (closure (tube j))
  inside : ∀ i, Disjoint (closure (tube i)) (boundary T.N.smooth)
  localize : ∀ i z, T.cyl z ∈ closure (rimChart i).zone → z.1 ∈ tube i
  separate : ∀ i j, i ≠ j → Disjoint (rimChart i).zone (range (T.disk j))
  start : ProductRegion X
  finish : ProductRegion X
  bottom : IsEnd A S T.low T.region start
  top : IsEnd A S T.high T.region finish
  exterior : ∃ a : ℝ, 0 < a ∧ a < 1/2 ∧
    ∀ x ∉ ⋃ i, tube i, ∀ t : I,
      (∃ y : ↥start.base, y.val = T.cyl (x,0) ∧
        ∀ u : I, u.val = a*t.val → start.map (y,t) = T.cyl (x,u)) ∧
      (∃ y : ↥finish.base, y.val = T.cyl (x,1) ∧
        ∀ u : I, u.val = 1-a*t.val → finish.map (y,t) = T.cyl (x,u))

def Rounded (T : Trace A S k q m) : Prop := Nonempty (AttachmentCharts T)

/-- A single signed collar across a cut. Its two halves are in the
adjacent pieces. The induced smooth structures use the ambient atlas. -/
def JointCut (A : Atlas X (d+1)) (S Y B C : Set X) : Prop :=
  ∃ j : ↥Y × Ioo (-1:ℝ) 1 → X,
    openProduct (pair (restricted A Y) (ambient Subtype.val)) (tests A) j ∧
    (∀ z, z.2.val = 0 → j z = z.1.val) ∧
    ∀ z, (j z ∈ B ↔ z.2.val ≤ 0) ∧ (j z ∈ C ↔ 0 ≤ z.2.val) ∧
      (j z ∈ S ↔ z.1.val ∈ S)

def CollaredAtlas (A : Atlas X (d+1)) (L U S : Set X) : Prop :=
  CompactSpace X ∧ Disjoint L U ∧
  (∃ W : CornerManifold (d+1) X, (∀ n (s : Set (Euclidean n)) f x, tests A s f x ↔ tests (cornerAtlas W) s f x) ∧
    ∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
      modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)) ∧
  (∀ Y, Y = L ∨ Y = U → Trace.smoothLevel (A := A) (S := S) Y ∧
    ∃ R, IsEnd A S Y univ R) ∧
  ∃ R, IsEnd A (L ∪ U) S univ R

abbrev Levels (A : Atlas X (d+1)) (S : Set X) (c : ℕ → ℕ) :=
  ∀ n : Fin (d+2), Trace A S n.val (d+1-n.val) (c n.val)

def Before (B : ProductRegion X) (P : Fin (d+2) → ProductRegion X)
    (n : Fin (d+2)) : ProductRegion X :=
  Fin.cases B (fun i => P i.castSucc) n

def SmoothPieces (B : ProductRegion X) (T : Levels A S c)
    (P : Fin (d+2) → ProductRegion X) : Prop :=
  (∀ n, Rounded (T n)) ∧
  (∀ R, R = B ∨ R ∈ range P → R.regular A ∧ IsCompact R.base ∧
    ∀ z, R.map z ∈ S ↔ z.1.val ∈ S) ∧
  ∀ n, JointCut A S (T n).low (range (Before B P n).map) (T n).region ∧
    JointCut A S (T n).high (T n).region (range (P n).map)

def SmoothSchedule (D : Schedule A L U S c) : Prop :=
  CollaredAtlas A L U S ∧ SmoothPieces D.initial D.trace D.after

/-- On the whole smaller vertical collar every piece follows the
same marked lines. Times in each piece are rescaled to its subinterval. -/
def RunsOn {Y : Type} (j : Y × I → X) (a b : I)
    {Z : Type} (f : Z × I → X) (V : Set X) : Prop :=
  a < b ∧ ∃ time : I → I, StrictMono time ∧ range time = Icc a b ∧
    time 0 = a ∧ time 1 = b ∧
    (∀ t, matchesAt (ambient Subtype.val) (ambient Subtype.val) time t) ∧
    ∀ y, (∀ t, j (y,t) ∈ V ↔ t ∈ Icc a b) ∧
      ∃ z, ∀ t, f (z,t) = j (y,time t)

def MarkedProduct (A : Atlas X (d+1)) (L U S : Set X) {B₀ : Set X}
    (f : ↥B₀ × I → X) (B : ProductRegion X) (T : Levels A S c)
    (P : Fin (d+2) → ProductRegion X) : Prop :=
  ∃ j : (↥B₀ × I) × I → X, IsEmbedding j ∧
    (∀ z, matchesAt (pair (pair (restricted A B₀) (ambient Subtype.val))
      (ambient Subtype.val)) (tests A) j z) ∧
    (∀ x ∈ S, range j ∈ 𝓝 x) ∧
    (∀ x t, j ((x,0),t) = f (x,t)) ∧
    (∀ z, (j z ∈ S ↔ z.1.2 = 0) ∧ (j z ∈ L ↔ z.2 = 0) ∧ (j z ∈ U ↔ z.2 = 1)) ∧
    ∃ a b : Fin (d+2) → I,
      RunsOn j 0 (a 0) B.map (range B.map) ∧
      (∀ n, RunsOn j (a n) (b n) (T n).cyl (T n).region ∧
        ∀ i, Disjoint (range j) (range ((T n).disk i))) ∧
      (∀ n : Fin (d+1), RunsOn j (b n.castSucc) (a n.succ)
        (P n.castSucc).map (range (P n.castSucc).map)) ∧
      RunsOn j (b (Fin.last (d+1))) 1 (P (Fin.last (d+1))).map
        (range (P (Fin.last (d+1))).map)

variable {W : CornerManifold (d+1) X}

def SmoothSided (p : Sided W L U S c) : Prop :=
  SmoothSchedule p.toSchedule ∧
    MarkedProduct (cornerAtlas W) L U S p.sideMap p.initial p.trace p.after

/-- Partial union before the nth attachment. -/
def throughStrips (B : ProductRegion X) (T : Levels A S c)
    (P : Fin (d+2) → ProductRegion X) (n : ℕ) : Set X :=
  range B.map ∪ ⋃ i : Fin (d+2), ⋃ (_ : i.val < n), (T i).region ∪ range (P i).map

/-- Consecutive marked pieces in the given ambient manifold, with no
filtration supplied. The product strips include the two end strips. -/
structure Consecutive (W : CornerManifold (d+1) X) (L U S : Set X) (c : ℕ → ℕ) where
  bound : ∀ n, d+1 < n → c n = 0
  initial : ProductRegion X
  start : initial.base = L
  trace : Levels (cornerAtlas W) S c
  after : Fin (d+2) → ProductRegion X
  low : ∀ n, (trace n).low = (Before initial after n).top
  high : ∀ n, (after n).base = (trace n).high
  last : (after (Fin.last (d+1))).top = U
  meet : ∀ n : Fin (d+2), throughStrips initial trace after n.val ∩ (trace n).region = (trace n).low
  join : ∀ n : Fin (d+2), (throughStrips initial trace after n.val ∪ (trace n).region) ∩
    range (after n).map = (trace n).high
  cover : throughStrips initial trace after (d+2) = univ
  collared : CollaredAtlas (cornerAtlas W) L U S
  depth : ∀ a ∈ W.atlas, ∀ x ∈ a.2.source,
    modelDepth (a.2 x) = (if x ∈ L ∪ U then 1 else 0) + (if x ∈ S then 1 else 0)
  smooth : SmoothPieces initial trace after
  sideMap : ↥(L ∩ S) × I → X
  sideEmb : IsEmbedding sideMap
  fixed : ∀ x, sideMap (x,0) = x.val
  end_eq : range (fun x => sideMap (x,1)) = U ∩ S
  side_eq : range sideMap = S
  marked : MarkedProduct (cornerAtlas W) L U S sideMap initial trace after

def consecutiveSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] {d} {W : CornerManifold (d+1) X}
    {L U S c} (g : Consecutive W L U S c),
    ∃ p : Sided W L U S c, SmoothSided p ∧ p.initial = g.initial ∧
      p.trace = g.trace ∧ p.after = g.after ∧ HEq p.sideMap g.sideMap ∧
      p.past = throughStrips g.initial g.trace g.after

/-- Collar comparison of parametrized disks, relative to their common
boundary. In particular the maps represent the same relative class. -/
def DiskComparison (V : Set X) (f g : HandleData.Disk k → X) : Prop :=
  ∃ h : I × HandleData.Disk k → X, Continuous h ∧ range h ⊆ V ∧
    (∀ t, IsEmbedding fun x => h (t,x)) ∧
    (∀ x, h (0,x) = f x ∧ h (1,x) = g x) ∧
    ∀ t x, ‖x.val‖ = 1 → h (t,x) = f x

def AxisMatch {l : ℕ} (T : Trace A S k q m) (R : Trace A S q k l)
    (i : Fin m) (j : Fin l) : Prop :=
  ∃ b, T.Stretched i b ∧ DiskComparison T.region
    (fun x => b (LayerData.axis k q x))
    (fun x => R.disk j (LayerData.axis k q x).swap)

/-- Compare at the same two regular cuts. The reverse foot starts on
the actual inserted wall. The old wall is transported to the lower cut
by its cylinder, including the rim. -/
def FacesReversed {l : ℕ} (T : Trace A S k q m) (R : Trace A S q k l) : Prop :=
  R.region = T.region ∧ R.low = T.high ∧ R.high = T.low ∧
  (∀ (x : ↥T.keptSet) (y : ↥R.keptSet),
    T.cyl (x.val,1) = R.cyl (y.val,0) ↔ R.cyl (y.val,1) = T.cyl (x.val,0)) ∧
  (∀ x : ↥T.keptSet, ∃ y : ↥R.keptSet, T.cyl (x.val,1) = R.cyl (y.val,0)) ∧
  (∀ y : ↥R.keptSet, ∃ x : ↥T.keptSet, R.cyl (y.val,1) = T.cyl (x.val,0)) ∧
  ∃ e : Fin m ≃ Fin l, ∀ i,
    (∀ z, R.cyl (R.foot (e i) z,0) = T.disk i (SurgeryData.free z)) ∧
    (∀ z, T.cyl (T.foot i z,0) = R.disk (e i) (SurgeryData.free z)) ∧
    AxisMatch T R i (e i) ∧ AxisMatch R T (e i) i

def StripReversed (B C : ProductRegion X) : Prop :=
  C.base = B.top ∧ C.top = B.base ∧ range C.map = range B.map ∧
  ∀ x, ∃ y, ∀ t, C.map (y,t) = B.map (x,unitInterval.symm t)

/-- HEq only transports the complementary natural-number dimensions
and the multiplicity across Fin.rev. -/
def DualMarks (p : Sided W L U S c) (r : Sided W U L S (dual d c)) : Prop :=
  StripReversed (p.after (Fin.last (d+1))) r.initial ∧
  ∀ n : Fin (d+2),
    StripReversed (Before p.initial p.after n) (r.after n.rev) ∧
    ∃ R : Trace (cornerAtlas W) S (d+1-n.val) n.val (c n.val),
      HEq (r.trace n.rev) R ∧ FacesReversed (p.trace n) R

namespace Labels
open HandleOrder

/-- Graphs on the two outer cuts of a batch. At a join, carry the
later feet backwards and the earlier free faces forwards through the
common exterior. Keep the original disk in the ambient manifold. -/
structure Mark (X : Type) (M N : Closed.{0} d) (k q : ℕ) where
  foot : Wall k q → M.X → Prop
  free : Wall q k → N.X → Prop
  disk : Handle k q → X

def marks {M N : Closed.{0} d} {C : Cobordism M N} {n f}
    (b : Batch k q C n f) (j : C.W.X → X) : List (Mark X M N k q) :=
  match b with
  | .single (a := a) T =>
    [⟨fun w x => a.a w = x, fun w y => T.step.endMap.insert w = y,
      j ∘ T.step.glue.block⟩]
  | .join (f := u) (g := v) cut l r _ =>
    (marks l (j ∘ cut.i)).map (fun a =>
      ⟨a.foot, fun z y => ∃ x, a.free z x ∧ v x y, a.disk⟩) ++
    (marks r (j ∘ cut.j)).map (fun a =>
      ⟨fun z x => ∃ y, u x y ∧ a.foot z y, a.free, a.disk⟩)

def moves {Y : Type} [TopologicalSpace Y] (V : Set X) (f g : Y → X) : Prop :=
  ∃ h : I × Y → X, Continuous h ∧ range h ⊆ V ∧
    (∀ t, IsEmbedding fun y => h (t,y)) ∧ ∀ y, h (0,y) = f y ∧ h (1,y) = g y

/-- The two cut identifications are shared by all handles of this
index. A change of collars can move the cuts and the disk images. -/
def batch {M N : Closed.{0} d} {C : Cobordism M N} {f}
    (b : Batch k q C m f) (j : C.W.X → X) (V : Set X)
    (T : HandleBlockGeometry.Trace A ∅ k q m) : Prop :=
  ∃ (lo : M.X → X) (hi : N.X → X),
    moves V (j ∘ C.incoming.map) lo ∧ moves V (j ∘ C.outgoing.map) hi ∧
    range lo = T.low ∧ range hi = T.high ∧
    (∀ x, matchesAt (charts M.smooth) (tests A) lo x) ∧
    (∀ y, matchesAt (charts N.smooth) (tests A) hi y) ∧
    (∀ x y, f x y ↔ ∃ z, z ∉ ⋃ i, range (T.foot i) ∧
      lo x = T.cyl (z,0) ∧ hi y = T.cyl (z,1)) ∧
    ∃ a : Fin m → Mark X M N k q, List.ofFn a = marks b j ∧
      ∀ i, moves V (a i).disk (T.disk i) ∧
        (∀ w x, (a i).foot w x ↔ lo x = T.cyl (T.foot i w,0)) ∧
        (∀ w y, (a i).free w y ↔ hi y = T.disk i (SurgeryData.free w))

def ordered (D : Schedule A L U ∅ c) (V : Set X)
    {M N : Closed.{0} d} {C : Cobordism M N} {xs}
    (o : Ordered C xs) (j : C.W.X → X) : Prop :=
  match o with
  | .product _ _ => True
  | .group (k := k) (q := q) (n := n) b =>
    ∃ (i : Fin (d+2)) (T : HandleBlockGeometry.Trace A ∅ k q n),
      i.val = k ∧ HEq (D.trace i) T ∧ batch b j V T
  | .join cut l r _ => ordered D V l (j ∘ cut.i) ∧ ordered D V r (j ∘ cut.j)

end Labels

open HandleOrder in
def closedSpec : Prop :=
  ∀ {d} {M N : Closed.{0} d} {C : Cobordism M N} {J : Collared C} {xs}
    (p : Relative J xs),
    ∃ (c : ℕ → ℕ) (D : Schedule (patches C.W.smooth.smoothStructure.val)
      (range C.incoming.map) (range C.outgoing.map) ∅ c),
      SmoothSchedule D ∧ orderedList d c = xs ∧
      strip J.left p.a ⊆ range D.initial.map ∧
      strip J.right p.b ⊆ range (D.after (Fin.last (d+1))).map ∧
      Labels.ordered D (range p.embed) p.layers p.embed ∧
      Nonempty (BlockTriangulation D)

def sidedSpec : Prop :=
  ∀ {X : Type} [TopologicalSpace X] [CompactSpace X] {d}
    {W : CornerManifold (d+1) X} {L U S c} (p : Sided W L U S c), SmoothSided p →
    Nonempty (BlockTriangulation p.toSchedule) ∧
    ∃ r : Sided W U L S (dual d c),
      SmoothSided r ∧ DualMarks p r ∧
      (∀ x, ∃ y, ∀ t, r.sideMap (y,t) = p.sideMap (x,unitInterval.symm t)) ∧
      Nonempty (BlockTriangulation r.toSchedule)

end IndexGeometry.TOP08.HandleBlockGeometry
