import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.NormalBundles

noncomputable section
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open JointTopology.Bundles
open scoped Classical
open P202Specs.Topology P202Specs.SingularChains CategoryTheory
open scoped Manifold ContDiff
namespace IndexGeometry.TOP08.NormalMapSpec
open NormalSpec PDSpec
set_option maxHeartbeats 1200000
variable {n d : ℕ} {X : TopCat.{0}}

abbrev space (M : Manifold) := TopCat.of M.carrier
abbrev bd (M : Manifold) : Set (space M) := M.model.boundary M

/-- Local homology test. The coordinates are barycentric weights 1 through n
in order, centered at the barycentre. A projection inverse to the chosen
tangent frame gives positive coordinates for that frame. -/
def Fundamental (M : Manifold) (o : GEO12.Orientation M) (u : M → V d)
    (hn : M.dim = n) (z : H (X := space M) (bd M) n) : Prop :=
  ∀ x : M, x ∉ bd M →
    ∃ (b : Frame M x) (P : V d →ₗ[ℝ] V n) (r : ℝ) (s : Simplex (space M) n)
      (c : cycles (X := space M) (bd M) n) (k : ℤ),
      0 < r ∧ (k : ℝ) = o.sign x b ∧
      (∀ i, P (derivative M u x (b i)) = Pi.single (Fin.cast hn i) 1) ∧
      x ∈ Set.range (simplexEquiv (space M) n s) ∧
      (∀ t i, P (u (simplexEquiv (space M) n s t) - u x) i =
        r * (t.weights i.succ - 1 / ((n : ℝ) + 1))) ∧
      cls c = z ∧
      ∃ a e : cycles (X := space M) ({x}ᶜ) n,
        a.val = c.val ∧ e.val = Finsupp.single s k ∧ cls a = cls e

/-- No degree restriction here, so the same representatives apply to
fixed-target Thom collapse. On an empty base the rank function has no
values, so use rank zero and count the whole normal rank in extra.
A prescribed rank r uses the cofinal stages extra ≥ r, with j = extra - r.
There are no fibers or points of the source to change in this reindexing. -/
structure Representative (n : ℕ) {X : TopCat.{0}} (A : Oriented X) where
  M : Manifold
  dim : M.dim = n
  compact : CompactSpace M
  o : GEO12.Orientation M
  f : C(M,X)
  b : Identification M o A f
  size : ∀ x : X, b.ambient = n + (A.bundle.rank x + b.extra)
  evenRank : ∀ x : X, Even (A.bundle.rank x + b.extra)
  emptyStage : IsEmpty X → b.ambient = n + b.extra ∧ Even b.extra
  z : H (X := space M) (bd M) n
  fundamental : Fundamental M o b.emb dim z

structure PairMap {X : TopCat.{0}} (B : Set X) (n : ℕ) (z : H B n) where
  ξ : Oriented X
  rep : Representative n ξ
  degree : pairDegreeOne (X := space rep.M) (Y := X) (A := bd rep.M) (B := B)
    (TopCat.ofHom rep.f) rep.z z

abbrev ClosedMap (X : TopCat.{0}) (n : ℕ) (z : Absolute X n) :=
  PairMap (X := X) ∅ n z

def block (A : Oriented X) (j : ℕ) (x : X) :
    (A.bundle.Fiber x × V j) ≃ₗ[ℝ] (stabilized A j).Fiber x :=
  let B := PlaneBundle.trivial ℝ X j
  (PlaneBundle.Assembly.fiberEquiv (A.bundle.rank.prodMk B.rank)
    (fun i => (A.bundle.jointLeft B i).sum (A.bundle.jointRight B i)) x).toLinearEquiv

/-- Each point of an embedded manifold with faces has a full smooth local
parametrization cut out by exactly the incident coordinate half spaces. -/
abbrev Ambient (d : ℕ) := ℝ × V d

def Patch (S : Set (Ambient d)) (p : Ambient d) (m depth : ℕ)
    (D : Submodule ℝ (Ambient d)) : Prop :=
  depth ≤ m ∧ ∃ (g : V m → Ambient d) (U : Set (V m)) (O : Set (Ambient d)),
    IsOpen U ∧ 0 ∈ U ∧ IsOpen O ∧ p ∈ O ∧ g 0 = p ∧ ContDiffOn ℝ ∞ g U ∧
    Topology.IsEmbedding (U.domRestrict g) ∧ Function.Injective (fderiv ℝ g 0) ∧
    D = LinearMap.range (fderiv ℝ g 0).toLinearMap ∧
    S ∩ O = g '' {v ∈ U | ∀ i : Fin m, i.val < depth → 0 ≤ v i}

def dot (a b : Ambient d) : ℝ := a.1 * b.1 + Frames.pairing a.2 b.2

/-- Work in a transport trivialization of the target along the interval
(4.A3). Height comes first, so the outward-first orientation is negative
at zero and positive at one. The inverse comparison orients W uniquely
by tangent-first splitting with the oriented stabilized bundle. -/
structure Trace (n : ℕ) {X : TopCat.{0}} (A : Oriented X) where
  d : ℕ
  j : ℕ
  size : ∀ x : X, d = n + (A.bundle.rank x + j)
  evenRank : ∀ x : X, Even (A.bundle.rank x + j)
  emptyStage : IsEmpty X → d = n + j ∧ Even j
  W : Set (Ambient d)
  compact : IsCompact W
  slab : ∀ w : W, w.val.1 ∈ Set.Icc (0 : ℝ) 1
  side : Set W
  closedSide : IsClosed side
  tangent : W → Submodule ℝ (Ambient d)
  smooth : ∀ w : W, Patch W w.val (n+1)
    ((if w.val.1 = 0 ∨ w.val.1 = 1 then 1 else 0) +
      (by classical exact if w ∈ side then 1 else 0)) (tangent w)
  label : C(W,X)
  lift : ∀ w : W, (stabilized A j).Fiber (label w) →ₗ[ℝ] Ambient d
  injective : ∀ w, Function.Injective (lift w)
  normal : ∀ w v, v ∈ LinearMap.range (lift w) ↔ ∀ a ∈ tangent w, dot a v = 0
  continuous : Continuous (fun p : ((stabilized A j).pullback label).Total =>
    let B := (stabilized A j).pullback label
    lift (B.proj p) (B.vector p))

variable {A B : Oriented X}

/-- Equality of inverse normal maps on the entire product collar, after
adding the same ordered coordinates to the embedding and the comparison. -/
structure Collar (T : Trace n A) (R : Representative n B) (t : ℝ) where
  transport : StableIso A B
  pad : ℕ
  evenPad : Even pad
  sourceStage : transport.left = T.j
  endStage : R.b.extra + pad = transport.right
  spatial : R.b.ambient + pad = T.d
  width : ℝ
  small : 0 < width ∧ width < 1/2
  full : ∀ w : T.W, |w.val.1 - t| < width →
    ∃ x, w.val.2 = resize spatial (Fin.append (R.b.emb x) (0 : V pad))
  product : ∀ h ∈ Set.Icc (0 : ℝ) 1, |h - t| < width → ∀ x : R.M,
    ∃ w : T.W, w.val = (h,resize spatial (Fin.append (R.b.emb x) (0 : V pad))) ∧
      T.label w = R.f x ∧ (w ∈ T.side ↔ x ∈ bd R.M) ∧
      ∀ (v : B.bundle.Fiber (R.f x)) (a : V R.b.extra) (c : V pad),
        ∃ u : (stabilized A T.j).Fiber (T.label w),
          HEq u (transport.iso.inv.linear (R.f x)
            (block B transport.right (R.f x) (v,resize endStage (Fin.append a c)))) ∧
          T.lift w u = (0,resize spatial (Fin.append
            ((R.b.iso x).symm (block B R.b.extra (R.f x) (v,a))).val c))

structure Bordism (R : Representative n A) (S : Representative n B) where
  T : Trace n A
  bottom : Collar T R 0
  top : Collar T S 1

def IdentityTransport (e : StableIso A A) : Prop :=
  e.left = e.right ∧ ∀ x v, HEq (e.iso.hom.linear x v) v

/-- The fixed-bundle theory keeps both end identifications fixed. -/
structure FixedBordism (R S : Representative n A) extends Bordism R S where
  initial : IdentityTransport bottom.transport
  terminal : IdentityTransport top.transport

/-- A finite gluing retains the common parametrized seam with both of its
collar transports. Reversal reads the same pieces with reversed height.
The empty word is the product cylinder. -/
inductive Gluing {Y : Type 1} (piece : Y → Y → Type) : Y → Y → Type _
  | product (a) : Gluing piece a a
  | single {a b} : piece a b → Gluing piece a b
  | reverse {a b} : Gluing piece a b → Gluing piece b a
  | glue {a b c} : Gluing piece a b → Gluing piece b c → Gluing piece a c

def bordismSetoid {Y : Type 1} (piece : Y → Y → Type) : Setoid Y where
  r a b := Nonempty (Gluing piece a b)
  iseqv := ⟨fun a => ⟨.product a⟩, fun ⟨w⟩ => ⟨.reverse w⟩,
    fun ⟨w⟩ ⟨v⟩ => ⟨.glue w v⟩⟩

abbrev FixedClosed (n : ℕ) {X : TopCat.{0}} (A : Oriented X) :=
  {R : Representative n A // bd R.M = ∅}

def FixedClasses (n : ℕ) {X : TopCat.{0}} (A : Oriented X) :=
  Quotient (bordismSetoid fun R S : FixedClosed n A =>
    {w : FixedBordism R.val S.val // w.T.side = ∅})

variable {D : Set X} {z : H D n}

structure PairBordism (R S : PairMap D n z) extends Bordism R.rep S.rep where
  boundary : ∀ w ∈ T.side, T.label w ∈ D

def PairClasses {X : TopCat.{0}} (D : Set X) (n : ℕ) (z : H D n) :=
  Quotient (bordismSetoid (@PairBordism n X D z))

open P202.Cellular in
def NormalClasses (X : TopCat.{0}) [CWStructure X] [ConnectedSpace X]
    (n : ℕ) (z : Absolute X n) (_ : finiteComplex.{0,0} X n z) :=
  PairClasses (X := X) ∅ n z

abbrev cylinder (P : Manifold) := TopCat.of (P.carrier × Time)
abbrev ends (P : Manifold) : Set (cylinder P) := {p | p.2 = 0 ∨ p.2 = 1}

variable {P : Manifold} {y : H (X := cylinder P) (ends P) (n+1)}

/-- Smooth inverse markings in the embedded source. A smooth embedding
onto the corresponding boundary component supplies both smooth directions. -/
structure MarkedMap (P : Manifold) (n : ℕ)
    (y : H (X := cylinder P) (ends P) (n+1))
    extends PairMap (X := cylinder P) (ends P) (n+1) y where
  mark : {i : Time // i = 0 ∨ i = 1} → P → rep.M
  smooth : ∀ i, GEO12.Embedding P rep.M (mark i)
  inverse : ∀ i, ∀ p, rep.f (mark i p) = (p,i.val)
  onto : ∀ x, x ∈ bd rep.M ↔ ∃ i, ∃ p, mark i p = x

/-- The vertical face is precisely the two marked product cylinders.
Its comparison is the restriction of the continuous lift, including
at the four corners. No preferred outgoing framing is imposed. -/
structure MarkedBordism (R S : MarkedMap P n y) extends
    PairBordism R.toPairMap S.toPairMap where
  track : Time → ℝ × P.carrier → Ambient T.d
  smooth : ∀ i : Time, i = 0 ∨ i = 1 →
    ContMDiffOn ((𝓘(ℝ,ℝ)).prod P.model) 𝓘(ℝ,Ambient T.d) ∞ (track i)
      (Set.Icc 0 1 ×ˢ Set.univ)
  immersion : ∀ i : Time, i = 0 ∨ i = 1 → ∀ t : Time, ∀ p : P,
    Function.Injective (mfderivWithin ((𝓘(ℝ,ℝ)).prod P.model) 𝓘(ℝ,Ambient T.d)
      (track i) (Set.Icc 0 1 ×ˢ Set.univ) (t.val,p))
  relative : ∀ i : Time, i = 0 ∨ i = 1 → ∀ t : Time, ∀ p : P,
    ∃ w ∈ T.side, w.val = track i (t.val,p) ∧ w.val.1 = t.val ∧ T.label w = (p,i)
  entire : ∀ w ∈ T.side, ∃ i : Time, (i = 0 ∨ i = 1) ∧
    ∃ t : Time, ∃ p, w.val = track i (t.val,p)

def RelativeClasses (P : Manifold) (n : ℕ) (_ : P.dim = n) (_ : GEO12.Closed P)
    [ConnectedSpace P] (y : H (X := cylinder P) (ends P) (n+1))
    (_ : orientedPair.{0,0} (X := cylinder P) (ends P) (n+1) y) :=
  Quotient (bordismSetoid fun R S : MarkedMap P n y => MarkedBordism R S)

/-- Relative to prescribed product data, the whole germ of the comparison
is fixed, in common stabilized spatial coordinates. -/
def StationarySide {R S : Representative n A} (w : FixedBordism R S) : Prop :=
  ∃ U : Set w.T.W, IsOpen U ∧ w.T.side ⊆ U ∧
    ∀ p ∈ U, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ q ∈ U,
      q.val = (t,p.val.2) ∧ (p ∈ w.T.side ↔ q ∈ w.T.side) ∧
      w.T.label q = w.T.label p ∧
      ∀ v, ∃ u, HEq u v ∧ w.T.lift q u = w.T.lift p v ∧ (w.T.lift p v).1 = 0

def FixedRelativeClasses (n : ℕ) {X : TopCat.{0}} (A : Oriented X) :=
  Quotient (bordismSetoid fun R S : Representative n A =>
    {w : FixedBordism R S // StationarySide w})

open P202.Cellular in
def FinitePairClasses (X : TopCat.{0}) [CWStructure X] (D : Subcomplex X)
    (n : ℕ) (z : H (X := X) D.carrier n) (_ : finitePair.{0,0} D n z) :=
  PairClasses (X := X) D.carrier n z

/- A height atlas for a single compact bordism. Spatial coordinates
are zero extended, so that a common even stabilization can be read
without changing the underlying subset. The bundle over X times the
height interval is given in local trivializations in the height
direction. At a change from a trace to a product the transition is
exactly that end's Collar.transport, with the ordered tail unchanged.
The product region between two traces uses the actual end bundle and
normal identification, so neither transition is forgotten. -/
structure Models (Y : Type 1) (n : ℕ) (X : TopCat.{0}) where
  bundle : Y → Oriented X
  rep : ∀ a, Representative n (bundle a)
  piece : Y → Y → Type
  geometry : ∀ {a b}, piece a b → Bordism (rep a) (rep b)

variable {Y : Type 1} (G : Models Y n X)

inductive Slice : Type 1
  | cylinder (a : Y)
  | sectionAt {a b : Y} (w : G.piece a b) (h : ℝ)

def extend (v : V d) : ℕ → ℝ := fun i => if hi : i < d then v ⟨i,hi⟩ else 0

abbrev Location (X : TopCat.{0}) := (ℕ → ℝ) × X

def points : Slice G → Set (Location X)
  | .cylinder a => Set.range fun x : (G.rep a).M =>
      (extend ((G.rep a).b.emb x), (G.rep a).f x)
  | .sectionAt w h => {p | ∃ u : (G.geometry w).T.W,
      u.val.1 = h ∧ (extend u.val.2, (G.geometry w).T.label u) = p}

def dimension : Slice G → ℕ
  | .cylinder a => (G.rep a).b.ambient
  | .sectionAt w _ => (G.geometry w).T.d

def chart {a b : Y} (w : G.piece a b) (h : ℝ) : Slice G :=
  if h ≤ 0 then .cylinder a else if 1 ≤ h then .cylinder b else .sectionAt w h

/-- The height coordinate in each trace chart is h + σ(s-t).
Reflection acts on the height coordinate of the normal vectors too.
At 0 and 1 this model changes to the end product via the specified
stable comparison on the whole collar. -/
def LocalModel (f : ℝ → Slice G) (t : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧
    ((∃ a, ∀ s, |s-t| < δ → f s = .cylinder a) ∨
     ∃ (a b : Y) (w : G.piece a b) (h σ : ℝ), (σ = 1 ∨ σ = -1) ∧
       ∀ s, |s-t| < δ → f s = chart G w (h + σ*(s-t)))

def graph (f : ℝ → Slice G) (L : ℝ) : Set (ℝ × Location X) :=
  {p | p.1 ∈ Set.Icc 0 L ∧ p.2 ∈ points G (f p.1)}

/-- The embedded space is the graph, with label and height given by
projection. Its smooth and stable normal charts are specified locally,
including at every interior height. Rescale [0,length] to I. -/
structure Realization (a b : Y) where
  length : ℝ
  positive : 0 < length
  slices : ℝ → Slice G
  left : ∀ t, t ≤ 0 → slices t = .cylinder a
  right : ∀ t, length ≤ t → slices t = .cylinder b
  atlas : ∀ t, LocalModel G slices t
  stage : ∃ D : ℕ, ∀ t, ∃ k : ℕ, D = dimension G (slices t) + 2*k
  compact : IsCompact (graph G slices length)

def fixedModels (n : ℕ) {X : TopCat.{0}} (A : Oriented X) :
    Models (FixedClosed n A) n X where
  bundle _ := A
  rep a := a.val
  piece a b := {w : FixedBordism a.val b.val // w.T.side = ∅}
  geometry w := w.val.toBordism

def stationaryModels (n : ℕ) {X : TopCat.{0}} (A : Oriented X) :
    Models (Representative n A) n X where
  bundle _ := A
  rep a := a
  piece a b := {w : FixedBordism a b // StationarySide w}
  geometry w := w.val.toBordism

def pairModels {X : TopCat.{0}} (D : Set X) (n : ℕ) (z : H D n) :
    Models (PairMap D n z) n X where
  bundle a := a.ξ
  rep a := a.rep
  piece := PairBordism
  geometry w := w.toBordism

def markedModels (P : Manifold) (n : ℕ) (y : H (X := cylinder P) (ends P) (n+1)) :
    Models (MarkedMap P n y) (n+1) (cylinder P) where
  bundle a := a.ξ
  rep a := a.rep
  piece := MarkedBordism
  geometry w := w.toBordism

def realizationType : Prop :=
  ∀ {Y : Type 1} {n : ℕ} {X : TopCat.{0}} (G : Models Y n X) (a b : Y),
    (bordismSetoid G.piece).r a b → Nonempty (Realization G a b)

/-- Read a vector with the remaining stabilization coordinates attached.
Only a finite prefix is needed at any chosen common stage. -/
def withTail (v : V d) (r : ℕ → ℝ) (i : ℕ) :=
  if h : i < d then v ⟨i,h⟩ else r (i-d)

/-- Compare both trace lifts with the same parametrized end, including
arbitrary vectors in the extra common coordinates. -/
def Matches {A B : Oriented X} {T : Trace n A} {R : Representative n B}
    {t : ℝ} (C : Collar T R t) (h : ℝ) (x : R.M)
    (v : B.bundle.Fiber (R.f x)) (a : V R.b.extra) (r : ℕ → ℝ)
    (output : ℕ → ℝ) : Prop :=
  ∃ w : T.W, w.val.1 = h ∧ extend w.val.2 = extend (R.b.emb x) ∧
    T.label w = R.f x ∧ (w ∈ T.side ↔ x ∈ bd R.M) ∧
    ∃ u : (stabilized A T.j).Fiber (T.label w),
      HEq u (C.transport.iso.inv.linear (R.f x)
        (block B C.transport.right (R.f x)
          (v, resize C.endStage (Fin.append a (fun i : Fin C.pad => r i.val))))) ∧
      (T.lift w u).1 = 0 ∧
      withTail (T.lift w u).2 (fun i => r (C.pad+i)) = output

def seamType : Prop :=
  ∀ {n : ℕ} {X : TopCat.{0}} {A B E : Oriented X} {T : Trace n A} {U : Trace n E}
    {R : Representative n B} {t s : ℝ} (C : Collar T R t) (K : Collar U R s)
    (h k : ℝ), h ∈ Set.Icc (0:ℝ) 1 → |h-t| < C.width →
    k ∈ Set.Icc (0:ℝ) 1 → |k-s| < K.width →
    ∀ (x : R.M) (v : B.bundle.Fiber (R.f x)) (a : V R.b.extra) (r : ℕ → ℝ),
      let output := withTail ((R.b.iso x).symm (block B R.b.extra (R.f x) (v,a))).val r
      Matches C h x v a r output ∧ Matches K k x v a r output

def FromEquality (G : Models Y n X) : Prop :=
  ∀ a b : Y, Quotient.mk (bordismSetoid G.piece) a = Quotient.mk (bordismSetoid G.piece) b →
    Nonempty (Realization G a b)

def classesType : Prop :=
  (∀ (n : ℕ) {X : TopCat.{0}} (A : Oriented X), FromEquality (fixedModels n A) ∧
    FromEquality (stationaryModels n A)) ∧
  (∀ {X : TopCat.{0}} (D : Set X) (n : ℕ) (z : H D n), FromEquality (pairModels D n z)) ∧
  (∀ (P : Manifold) (n : ℕ) (y : H (X := cylinder P) (ends P) (n+1)),
    FromEquality (markedModels P n y))

/-- The same empty trace works for the closed and the stationary theories.
At rank r its spatial dimension is n + (r+j), with even total normal rank. -/
def emptyBordismType : Prop :=
  ∀ {n : ℕ} {X : TopCat.{0}} [IsEmpty X] {A : Oriented X}
    (R S : Representative n A) (r : ℕ),
    ∃ w : FixedBordism R S, w.T.side = ∅ ∧ StationarySide w ∧
      ∃ j : ℕ, w.T.j = r + j ∧ w.T.d = n + (r + j) ∧ Even (r + j)

def FundamentalType := BundleSpec.signature (@Fundamental)
def FundamentalValue := @Fundamental

def RepresentativeType := BundleSpec.signature (@Representative)
def RepresentativeValue := @Representative

def PairMapType := BundleSpec.signature (@PairMap)
def PairMapValue := @PairMap

def ClosedMapType := BundleSpec.signature (@ClosedMap)
def ClosedMapValue := @ClosedMap

def PatchType := BundleSpec.signature (@Patch)
def PatchValue := @Patch

def TraceType := BundleSpec.signature (@Trace)
def TraceValue := @Trace

def CollarType := BundleSpec.signature (@Collar)
def CollarValue := @Collar

def BordismType := BundleSpec.signature (@Bordism)
def BordismValue := @Bordism

def IdentityTransportType := BundleSpec.signature (@IdentityTransport)
def IdentityTransportValue := @IdentityTransport

def FixedBordismType := BundleSpec.signature (@FixedBordism)
def FixedBordismValue := @FixedBordism

def GluingType := BundleSpec.signature (@Gluing)
def GluingValue := @Gluing

def bordismSetoidType := BundleSpec.signature (@bordismSetoid)
abbrev bordismSetoidValue := @bordismSetoid

def FixedClassesType := BundleSpec.signature (@FixedClasses)
def FixedClassesValue := @FixedClasses

def PairBordismType := BundleSpec.signature (@PairBordism)
def PairBordismValue := @PairBordism

def PairClassesType := BundleSpec.signature (@PairClasses)
def PairClassesValue := @PairClasses

def NormalClassesType := BundleSpec.signature (@NormalClasses)
def NormalClassesValue := @NormalClasses

def MarkedMapType := BundleSpec.signature (@MarkedMap)
def MarkedMapValue := @MarkedMap

def MarkedBordismType := BundleSpec.signature (@MarkedBordism)
def MarkedBordismValue := @MarkedBordism

def RelativeClassesType := BundleSpec.signature (@RelativeClasses)
def RelativeClassesValue := @RelativeClasses

def StationarySideType := BundleSpec.signature (@StationarySide)
def StationarySideValue := @StationarySide

def FixedRelativeClassesType := BundleSpec.signature (@FixedRelativeClasses)
def FixedRelativeClassesValue := @FixedRelativeClasses

def FinitePairClassesType := BundleSpec.signature (@FinitePairClasses)
def FinitePairClassesValue := @FinitePairClasses

end IndexGeometry.TOP08.NormalMapSpec
