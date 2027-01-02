import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PD
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.VectorPaths
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Geometry.Manifold.Diffeomorph

noncomputable section
open JointTopology unitInterval
open scoped ContinuousMap
namespace IndexGeometry.TOP08.SeamSpec
open VectorSpec

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [LocallyCompactSpace Y]

def pull (e : C(X,Y)) : C(C(Y,Z), C(X,Z)) :=
  ⟨fun f => f.comp e, continuous_id.compCM continuous_const⟩

def track (b : C(Y,Z)) : C(C(X,Y),C(X,Z)) :=
  ⟨fun f => b.comp f, continuous_const.compCM continuous_id⟩

def route (e : X ≃ₕ Y) {g : C(X,Y)} (h : Path e.toFun g)
    {a b : C(Y,Z)} (q : Path a b) : Path (a.comp e.toFun) (b.comp g) :=
  (q.map (pull (Z := Z) e.toFun).continuous).trans (h.map (track b).continuous)

def descent : Prop :=
  ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [LocallyCompactSpace X] [LocallyCompactSpace Y] (e : X ≃ₕ Y)
    {g : C(X,Y)} (h : Path e.toFun g) (a b : C(Y,Z))
    (p : Path (a.comp e.toFun) (b.comp g)),
    ∃ q : Path a b, p.Homotopic (route e h q)

/-- Common stabilized source bundle on the identified seam. The two
injections contain the specified comparisons in tautological coordinates.
After traversing the target transition and the marking track, the
terminal adjustment stays in the fixed outgoing plane. -/
def matching : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [LocallyCompactSpace Y]
    (e : X ≃ₕ Y) {g : C(X,Y)} (h : Path e.toFun g)
    (W : VBundle ℝ X) (a b : C(Y,G W)) (l r : Family W Unit),
    (∀ x, LinearMap.range (l.j () x) = (a (e x)).space) →
    (∀ x, LinearMap.range (r.j () x) = (b (g x)).space) →
    ∃ (q : Path a b) (u v : Family W I),
      (∀ x, u.j 0 x = l.j () x) ∧
      (∀ t x, LinearMap.range (u.j t x) = (route e h q t x).space) ∧
      (∀ x, v.j 0 x = u.j 1 x) ∧
      (∀ t x, LinearMap.range (v.j t x) = (b (g x)).space) ∧
      ∀ x, v.j 1 x = r.j () x
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open CategoryTheory P202Specs.SingularChains PDSpec

/-- The outer boundary images represent the prescribed boundary class.
A correction supported on the ends allows different cycle representatives. -/
def degree : Prop :=
  ∀ {X : TopCat.{0}} {A : Set X} {Y : Type} [TopologicalSpace Y] {n : ℕ},
    let T := TopCat.of (Y × I)
    let B : Set T := {p | p.2 = 0 ∨ p.2 = 1}
    ∀ (f : X ⟶ T), Set.MapsTo f A B →
    ∀ (c : cycles A (n+1)) (d : cycles B (n+1)),
      (∃ w : Chains ℤ T (n+1), LocalSpec.Singular.π T B (n+1) w = 0 ∧
        let z : Chains ℤ T (n+1) := ((chainMap ℤ ℤ f).f (n+1)).hom c.val
        P202Specs.SingularChains.boundary ℤ ℤ T n (z - d.val - w) = 0) →
      pairDegreeOne (A := A) (B := B) f (cls c) (cls d)
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open VectorSpec

def collar : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [LocallyCompactSpace Y]
    (e : X ≃ₕ Y) {g : C(X,Y)} (h : Path e.toFun g)
    (W : VBundle ℝ X) (a b : C(Y,G W)) (l r : Family W Unit),
    (∀ x, LinearMap.range (l.j () x) = (a (e x)).space) →
    (∀ x, LinearMap.range (r.j () x) = (b (g x)).space) →
    ∃ (q : Path a b) (u : Family W I),
      (∀ x, u.j 0 x = l.j () x) ∧ (∀ x, u.j 1 x = r.j () x) ∧
      ∀ t x, LinearMap.range (u.j t x) =
        (((route e h q).trans (Path.refl (b.comp g))) t x).space
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def delay {f g : C(X,Y)} (h : Path f g) : Path f g :=
  ((Path.refl f).trans h).trans (Path.refl g)

def projection (X : Type) [TopologicalSpace X] : C(I × X,X) := ⟨Prod.snd,continuous_snd⟩

def sweep [LocallyCompactSpace X] {f g : C(X,Y)} (h : Path f g) : C(I × X,Y) :=
  (delay h).toContinuousMap.uncurry

/-- In the trivialization by the second target bundle, the transition at
the first end and the comparison over the inserted collar simultaneously
recover both specified isomorphisms. The marking waits during transport
and during the final adjustment. -/
def transition : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (e : X ≃ₕ Y) {g : C(X,Y)} (h : Path e.toFun g)
    (W : VBundle ℝ X) (A B : VBundle ℝ Y)
    (l : W.Iso (A.pullback e.toFun)) (r : W.Iso (B.pullback g)),
    ∃ (d : A.Iso B) (u : (W.pullback (projection X)).Iso (B.pullback (sweep h))),
      (∀ x (v : W.E x), (⟨sweep h (0,x),u.equiv (0,x) v⟩ : B.Total) =
        ⟨e x,d.equiv (e x) (l.equiv x v)⟩) ∧
      ∀ x (v : W.E x), (⟨sweep h (1,x),u.equiv (1,x) v⟩ : B.Total) =
        ⟨g x,r.equiv x v⟩
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open TOP05 TOP05.Transport TOP05.PlaneBundle

/-- Compare the frames on the common seam in the same model coordinates.
The identification m converts B-model coordinates to A-model coordinates.
This formulation also tests signs of the unique frame in rank zero. -/
def orientedTransition : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    (e : X ≃ₕ Y) {g : C(X,Y)} (h : Path e.toFun g)
    (W : VBundle ℝ X) (A B : VBundle ℝ Y)
    (l : W.Iso (A.pullback e.toFun)) (r : W.Iso (B.pullback g))
    (a : FrameOrientation A) (b : FrameOrientation B) (m : B.F ≃ₗ[ℝ] A.F),
    (∀ x (f : A.F ≃ₗ[ℝ] W.E x), Positive a (e x) (f.trans (l.equiv x)) ↔
      Positive b (g x) ((m.trans f).trans (r.equiv x))) →
    ∃ (d : A.Iso B) (u : (W.pullback (projection X)).Iso (B.pullback (sweep h))),
      (∀ x (v : W.E x), (⟨sweep h (0,x),u.equiv (0,x) v⟩ : B.Total) =
        ⟨e x,d.equiv (e x) (l.equiv x v)⟩) ∧
      (∀ x (v : W.E x), (⟨sweep h (1,x),u.equiv (1,x) v⟩ : B.Total) =
        ⟨g x,r.equiv x v⟩) ∧
      (∀ y (f : A.F ≃ₗ[ℝ] A.E y), Positive a y f ↔
        Positive b y ((m.trans f).trans (d.equiv y))) ∧
      ∀ t x (f : A.F ≃ₗ[ℝ] W.E x), Positive a (e x) (f.trans (l.equiv x)) ↔
        Positive b (sweep h (t,x)) ((m.trans f).trans (u.equiv (t,x)))
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open CategoryTheory P202Specs.SingularChains PDSpec

/-- Enlarge the relative subspace to include all pieces after the first.
After collapsing the corresponding target levels onto the last end,
the restriction to the first piece is the original degree-one map.
The restriction of orientation classes is stated in relative homology,
so it does not depend on a choice of matching chain representatives. -/
def degreeByRestriction : Prop :=
  ∀ {X W T : TopCat.{0}} {A : Set X} {D E : Set W} {B : Set T} {n : ℕ}
    (i : X ⟶ W) (f : X ⟶ T) (F G : W ⟶ T),
    Set.MapsTo i A D → E ⊆ D → Set.MapsTo G D B →
    i ≫ G = f →
    ∀ H : TopCat.Homotopy G F, (∀ t x, x ∈ E → H (t,x) ∈ B) →
    ∀ (a : cycles A (n+1)) (c : cycles E (n+1)) (d : PDSpec.H B (n+1)),
    pairDegreeOne (A := A) (B := B) f (cls a) d →
    (∃ u v : cycles D (n+1), u.val = c.val ∧
      v.val = ((chainMap ℤ ℤ i).f (n+1)).hom a.val ∧ cls u = cls v) →
    pairDegreeOne (A := E) (B := B) F (cls c) d
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open CategoryTheory P202Specs.SingularChains PDSpec

/-- A fundamental chain assembled as a sum has degree one as soon as
the first piece has degree one and all later summands lie above the cut. -/
def stackedDegree : Prop :=
  ∀ {X W : TopCat.{0}} {A : Set X} {E : Set W} {Y : Type} [TopologicalSpace Y] {n : ℕ},
    let T := TopCat.of (Y × I)
    let B : Set T := {p | p.2 = 0 ∨ p.2 = 1}
    ∀ (i : X ⟶ W) (f : X ⟶ T) (F : W ⟶ T) (δ : I), 0 < δ →
    Set.MapsTo F E B → (∀ x, F (i x) = ((f x).1,δ * (f x).2)) →
    ∀ (a : cycles A (n+1)) (c : cycles E (n+1)) (d : H B (n+1)),
    pairDegreeOne (A := A) (B := B) f (cls a) d →
    let z : Chains ℤ W (n+1) := ((chainMap ℤ ℤ i).f (n+1)).hom a.val
    LocalSpec.Singular.π W {w | δ ≤ (F w).2} (n+1)
      (c.val - z) = 0 →
    pairDegreeOne (A := E) (B := B) F (cls c) d
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open GEO12 TOP05.CollarSpec SmoothManifolds.CollarData Set
open scoped Manifold ContDiff

variable {A B M : Manifold}

def edge (a : Face M A) (x : M) : A := (a.incl x).val
def outer (a : Face M A) : Set A := Boundary A \ range (edge a)

def portion (x : I) : I := ⟨x.val / 3,by constructor <;> linarith [x.property.1,x.property.2]⟩
def middle (x : I) : I := ⟨(1+x.val) / 3,by constructor <;> linarith [x.property.1,x.property.2]⟩
def last (x : I) : I := ⟨(2+x.val) / 3,by constructor <;> linarith [x.property.1,x.property.2]⟩

def bandTime (t : I) : CollarTime :=
  ⟨t.val / 4,by constructor <;> linarith [t.property.1,t.property.2]⟩

/-- The smooth inclusions use the whole bicollar. The map shift compresses
the second piece continuously to make room for the homotopy. -/
structure Stack (a : Face M A) (b : Face M B) (c : Collar A) (d : Collar B) where
  W : Manifold
  compact : CompactSpace W
  dim : W.dim = A.dim
  i : C(A,W)
  j : C(B,W)
  left : Embedding A W i
  right : Embedding B W j
  cover : range i ∪ range j = univ
  seam : ∀ x y, i x = j y ↔ ∃ z, edge a z = x ∧ edge b z = y
  bd : Boundary W = i '' outer a ∪ j '' outer b
  patch : M × ℝ → W
  neg : ∀ x (t : CollarTime), patch (x,-t.val) = i (atTime c (a.incl x) t)
  pos : ∀ x (t : CollarTime), patch (x,t.val) = j (atTime d (b.incl x) t)
  smooth : ContMDiffOn (M.model.prod 𝓘(ℝ)) W.model ∞ patch (univ ×ˢ Ioo (-1) 1)
  opened : IsOpen (patch '' (univ ×ˢ Ioo (-1) 1))
  regular : ∀ p ∈ univ ×ˢ Ioo (-1) 1, Function.Bijective
    (mfderiv (M.model.prod 𝓘(ℝ)) W.model patch p)
  shift : C(B,B)
  shifted : Topology.IsEmbedding shift
  fixed : ∀ x ∉ (fun z : M × CollarTime => atTime d (b.incl z.1) z.2) ''
    {z | z.2.val < 1/2}, shift x = x
  fixedOuter : ∀ x ∈ outer b, shift x = x
  strip : C(I × M,B)
  stripEq : ∀ t x, strip (t,x) = atTime d (b.incl x) (bandTime t)
  initial : ∀ x, strip (0,x) = edge b x
  final : ∀ x, strip (1,x) = shift (edge b x)
  inserted : Topology.IsEmbedding strip
  partition : range strip ∪ range shift = univ
  joint : ∀ p y, strip p = shift y ↔ p.1 = 1 ∧ edge b p.2 = y

def glueMaps : Prop :=
  ∀ (A B M : Manifold) [CompactSpace A] [CompactSpace B], Closed M →
  ∀ (a : Face M A) (b : Face M B) (c : Collar A) (d : Collar B)
    {Y : Type} [TopologicalSpace Y] (f : C(A,Y × I)) (g : C(B,Y × I))
    (h : C(I × M,Y)),
    (∀ x, f (edge a x) = (h (0,x),1)) →
    (∀ x, g (edge b x) = (h (1,x),0)) →
    (∀ x ∈ outer a, (f x).2 = 0) → (∀ x ∈ outer b, (g x).2 = 1) →
    ∃ (s : Stack a b c d) (F : C(s.W,Y × I)),
      (∀ x, F (s.i x) = ((f x).1,portion (f x).2)) ∧
      (∀ x, F (s.j (s.shift x)) = ((g x).1,last (g x).2)) ∧
      (∀ t x, F (s.j (s.strip (t,x))) = (h (t,x),middle t)) ∧
      MapsTo F (Boundary s.W) {p | p.2 = 0 ∨ p.2 = 1}
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open GEO12 TOP05.CollarSpec CategoryTheory P202Specs.SingularChains PDSpec
open LocalSpec.Singular

abbrev top (M : Manifold) := TopCat.of M.carrier

def edgeMap {A M : Manifold} (a : Face M A) : top M ⟶ top A :=
  TopCat.ofHom ⟨edge a,a.embed.2.continuous⟩

def bdChain (X : TopCat.{0}) (n : ℕ) : Chains ℤ X (n+1) →ₗ[ℤ] Chains ℤ X n :=
  boundary ℤ ℤ X n

def send {X Y : TopCat.{0}} (f : X ⟶ Y) (n : ℕ) : Chains ℤ X n →ₗ[ℤ] Chains ℤ Y n :=
  ((chainMap ℤ ℤ f).f n).hom

/-- Relative chain gluing. The seam boundary representatives only need
to cancel in homology. The correction is supported on the common face.
The assembled cycle restricts to the original chains off the other side. -/
def assemble : Prop :=
  ∀ {A B M : Manifold} {a : Face M A} {b : Face M B} {c : Collar A} {d : Collar B}
    (s : Stack a b c d) {Y : Type} [TopologicalSpace Y] {n : ℕ},
    let T := TopCat.of (Y × I)
    let ends : Set T := {p | p.2 = 0 ∨ p.2 = 1}
    ∀ (f : C(A,Y × I)) (g : C(B,Y × I)) (h : C(I × M,Y)) (F : C(s.W,Y × I)),
    (∀ x, F (s.i x) = ((f x).1,portion (f x).2)) →
    (∀ x, F (s.j (s.shift x)) = ((g x).1,last (g x).2)) →
    (∀ t x, F (s.j (s.strip (t,x))) = (h (t,x),middle t)) →
    Set.MapsTo F (Boundary s.W) ends →
    ∀ (u : cycles (X := top A) (Boundary A) (n+1))
      (v : cycles (X := top B) (Boundary B) (n+1)) (z : H ends (n+1)),
    pairDegreeOne (X := top A) (Y := T) (A := Boundary A) (B := ends)
      (TopCat.ofHom f) (cls u) z →
    ∀ (p q : Chains ℤ (top M) n) (w : Chains ℤ (top M) (n+1)),
    π (top A) (outer a) n (bdChain (top A) n u.val - send (edgeMap a) n p) = 0 →
    π (top B) (outer b) n (bdChain (top B) n v.val - send (edgeMap b) n q) = 0 →
    bdChain (top M) n w = p + q →
    let i : top A ⟶ top s.W := TopCat.ofHom s.i
    let j : top B ⟶ top s.W := TopCat.ofHom s.j
    ∃ r : cycles (X := top s.W) (Boundary s.W) (n+1),
      r.val = send i (n+1) u.val + send j (n+1) v.val - send (edgeMap b ≫ j) (n+1) w ∧
      π (top s.W) (Set.range s.j) (n+1) (r.val - send i (n+1) u.val) = 0 ∧
      π (top s.W) (Set.range s.i) (n+1) (r.val - send j (n+1) v.val) = 0 ∧
      pairDegreeOne (X := top s.W) (Y := T) (A := Boundary s.W) (B := ends)
        (TopCat.ofHom F) (cls r) z
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open GEO12 TOP05.CollarSpec CategoryTheory P202Specs.SingularChains PDSpec
open LocalSpec.Singular

/-- Stack the maps and their relative chains. The seam homotopy can
include the stationary intervals used by the bundle comparison. -/
def stackCycles : Prop :=
  ∀ (A B M : Manifold) [CompactSpace A] [CompactSpace B], Closed M →
  ∀ (a : Face M A) (b : Face M B) (c : Collar A) (d : Collar B)
    {Y : Type} [TopologicalSpace Y] (f : C(A,Y × I)) (g : C(B,Y × I))
    (e : M ≃ₕ Y) (h : C(I × M,Y)),
    (∀ x, h (0,x) = e x) →
    (∀ x, f (edge a x) = (h (0,x),1)) →
    (∀ x, g (edge b x) = (h (1,x),0)) →
    (∀ x ∈ outer a, (f x).2 = 0) → (∀ x ∈ outer b, (g x).2 = 1) →
    ∀ {n : ℕ},
    let T := TopCat.of (Y × I)
    let ends : Set T := {p | p.2 = 0 ∨ p.2 = 1}
    ∀ (u : cycles (X := top A) (Boundary A) (n+2))
      (v : cycles (X := top B) (Boundary B) (n+2)) (z : H ends (n+2)),
    pairDegreeOne (X := top A) (Y := T) (A := Boundary A) (B := ends)
      (TopCat.ofHom f) (cls u) z →
    pairDegreeOne (X := top B) (Y := T) (A := Boundary B) (B := ends)
      (TopCat.ofHom g) (cls v) z →
    ∃ (s : Stack a b c d) (F : C(s.W,Y × I))
      (r : cycles (X := top s.W) (Boundary s.W) (n+2)) (w : Chains ℤ (top M) (n+2)),
      let i : top A ⟶ top s.W := TopCat.ofHom s.i
      let j : top B ⟶ top s.W := TopCat.ofHom s.j
      (∀ x, F (s.i x) = ((f x).1,portion (f x).2)) ∧
      (∀ x, F (s.j (s.shift x)) = ((g x).1,last (g x).2)) ∧
      (∀ t x, F (s.j (s.strip (t,x))) = (h (t,x),middle t)) ∧
      r.val = send i (n+2) u.val + send j (n+2) v.val - send (edgeMap b ≫ j) (n+2) w ∧
      π (top s.W) (Set.range s.j) (n+2) (r.val - send i (n+2) u.val) = 0 ∧
      π (top s.W) (Set.range s.i) (n+2) (r.val - send j (n+2) v.val) = 0 ∧
      pairDegreeOne (X := top s.W) (Y := T) (A := Boundary s.W) (B := ends)
        (TopCat.ofHom F) (cls r) z
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open GEO12 TOP05.CollarSpec CategoryTheory P202Specs.SingularChains PDSpec NormalMapSpec

/-- The local class of the assembled chain at every original interior
point is the pushforward of the original local class. -/
def LocalAgreement {A W : Manifold} (i : C(A,W)) {n : ℕ}
    (z : H (X := space A) (bd A) n) (r : cycles (X := space W) (bd W) n) : Prop :=
  ∀ x : A, x ∉ bd A → i x ∉ bd W ∧
    ∀ (u : cycles (X := space A) (bd A) n), cls u = z →
    ∀ p q : cycles (X := space A) ({x}ᶜ) n, p.val = u.val → cls p = cls q →
    ∃ l k : cycles (X := space W) ({i x}ᶜ) n,
      l.val = r.val ∧ k.val = send (TopCat.ofHom i) n q.val ∧ cls l = cls k

def stackPairs : Prop :=
  ∀ (P : Manifold) {n : ℕ} {z : H (X := cylinder P) (ends P) (n+2)}
    (U V : PairMap (X := cylinder P) (ends P) (n+2) z)
    (M : Manifold) [CompactSpace M], Closed M →
  ∀ (a : Face M U.rep.M) (b : Face M V.rep.M) (c : Collar U.rep.M) (d : Collar V.rep.M)
    (e : M ≃ₕ P) {g : C(M,P)} (h : Path e.toFun g),
    (∀ x, U.rep.f (edge a x) = (e x,1)) →
    (∀ x, V.rep.f (edge b x) = (g x,0)) →
    (∀ x ∈ outer a, (U.rep.f x).2 = 0) → (∀ x ∈ outer b, (V.rep.f x).2 = 1) →
    ∃ (s : Stack a b c d) (F : C(s.W,P × I))
      (r : cycles (X := space s.W) (bd s.W) (n+2)),
      (∀ x, F (s.i x) = ((U.rep.f x).1,portion (U.rep.f x).2)) ∧
      (∀ x, F (s.j (s.shift x)) = ((V.rep.f x).1,last (V.rep.f x).2)) ∧
      (∀ t x, F (s.j (s.strip (t,x))) = (sweep h (t,x),middle t)) ∧
      LocalAgreement s.i U.rep.z r ∧ LocalAgreement s.j V.rep.z r ∧
      pairDegreeOne (X := space s.W) (Y := cylinder P) (A := bd s.W) (B := ends P)
        (TopCat.ofHom F) (cls r) z
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open TOP05 GEO12 NormalSpec NormalMapSpec

/-- A single target model for the whole cylinder. The equivalence on
continuous families includes continuity of the inverse. -/
structure Reduction {Y : Type} [TopologicalSpace Y] (D : PlaneBundle ℝ (Y × I)) where
  model : VBundle ℝ Y
  equiv : ∀ p : Y × I, D.Fiber p ≃ₗ[ℝ] model.E p.1
  families : ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,Y × I)) (v : ∀ z, D.Fiber (p z)),
    Continuous (fun z => D.point (p z) (v z)) ↔
      Continuous (fun z => (⟨(p z).1,equiv (p z) (v z)⟩ : model.Total))

def reduceCylinder : Prop :=
  ∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (D : PlaneBundle ℝ (Y × I)), Nonempty (Reduction D)

/-- Coordinates on the actual normal spaces along a parametrized face,
with the topology induced by the ambient vector space. -/
structure NormalCoordinates {P : Manifold} {n : ℕ} {A : Oriented (cylinder P)}
    (R : Representative n A) {X : Type} [TopologicalSpace X] (i : C(X,R.M))
    (W : VBundle ℝ X) where
  equiv : ∀ x, W.E x ≃ₗ[ℝ] normal R.M R.b.emb (i x)
  families : ∀ {Z : Type} [TopologicalSpace Z] (x : C(Z,X)) (v : ∀ z, W.E (x z)),
    Continuous (fun z => (⟨x z,v z⟩ : W.Total)) ↔
      Continuous (fun z => (equiv (x z) (v z)).val)

def baseMap {P : Manifold} {n : ℕ} {A : Oriented (cylinder P)}
    (R : Representative n A) {X : Type} [TopologicalSpace X] (i : C(X,R.M)) : C(X,P) :=
  ⟨fun x => (R.f (i x)).1,(R.f.continuous.comp i.continuous).fst⟩

def restrictNormal : Prop :=
  ∀ {P : Manifold} {n : ℕ} {A : Oriented (cylinder P)} (R : Representative n A)
    (D : Reduction (Y := P) (stabilized A R.b.extra))
    {X : Type} [TopologicalSpace X] (i : C(X,R.M)) (W : VBundle ℝ X)
    (u : NormalCoordinates R i W),
    ∃ l : W.Iso (D.model.pullback (baseMap R i)), ∀ x v,
      l.equiv x v = D.equiv (R.f (i x)) (R.b.iso (i x) (u.equiv x v))
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open GEO12 NormalSpec NormalMapSpec

def normalModel : Prop :=
  ∀ {P : Manifold} [ConnectedSpace P] [CompactSpace P] {n : ℕ}
    {A : Oriented (cylinder P)} (R : Representative n A)
    {X : Type} [TopologicalSpace X] (i : C(X,R.M)),
    ∃ (D : Reduction (Y := P) (stabilized A R.b.extra))
      (u : NormalCoordinates R i (D.model.pullback (baseMap R i))),
      ∀ x v, D.equiv (R.f (i x)) (R.b.iso (i x) (u.equiv x v)) = v
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec
open scoped Manifold ContDiff

/-- Stable comparison in ordered normal and ambient blocks. For corresponding
tangent vectors in the glued manifold the two normal entries are exchanged
using precisely the given normal identifications in cylinder coordinates. -/
def stableComparison : Prop :=
  ∀ {P W : Manifold} [ConnectedSpace P] [CompactSpace P] [CompactSpace W]
    {n : ℕ} {A B : Oriented (cylinder P)} (R : Representative n A) (S : Representative n B)
    {X : Type} [TopologicalSpace X] (x : C(X,R.M)) (y : C(X,S.M))
    (i : C(R.M,W)) (j : C(S.M,W)), Embedding R.M W i → Embedding S.M W j →
    W.dim = n → i.comp x = j.comp y →
    ∃ (D : Reduction (Y := P) (stabilized A R.b.extra))
      (E : Reduction (Y := P) (stabilized B S.b.extra)),
      let N := D.model.pullback (baseMap R x)
      let Q := E.model.pullback (baseMap S y)
      ∃ L : (N.sum (VBundle.trivial ℝ X S.b.ambient)).Iso
          (Q.sum (VBundle.trivial ℝ X R.b.ambient)),
        ∀ z (a : Tangent R.M (x z)) (b : Tangent S.M (y z)),
          tangentMap R.M.model W.model i ⟨x z,a⟩ =
            tangentMap S.M.model W.model j ⟨y z,b⟩ →
          ∀ (v : normal R.M R.b.emb (x z)) (w : normal S.M S.b.emb (y z)),
            L.equiv z (D.equiv (R.f (x z)) (R.b.iso (x z) v),
              derivative S.M S.b.emb (y z) b + w.val) =
                (E.equiv (S.f (y z)) (S.b.iso (y z) w),
                  derivative R.M R.b.emb (x z) a + v.val)
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

abbrev paddedModel (A : VBundle ℝ Y) (d k : ℕ) :=
  (A.sum (VBundle.trivial ℝ Y d)).sum (VBundle.trivial ℝ Y k)

/-- Apply the comparison on the identified normal spaces, with one more
trivial block to make the two ambient stabilizations even. -/
def paddedTransition : Prop :=
  ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]
    {f g : C(X,Y)} (he : ∃ e : X ≃ₕ Y, f = e.toFun) (h : Path f g)
    (A B : VBundle ℝ Y) (d m k : ℕ)
    (L : ((A.pullback f).sum (VBundle.trivial ℝ X d)).Iso
      ((B.pullback g).sum (VBundle.trivial ℝ X m))),
    let N := paddedModel (A.pullback f) d k
    let D := paddedModel A d k
    let E := paddedModel B m k
    ∃ (a : D.Iso E) (u : (N.pullback (projection X)).Iso (E.pullback (sweep h))),
      (∀ x (v : N.E x), (⟨sweep h (0,x),u.equiv (0,x) v⟩ : E.Total) =
        ⟨f x,a.equiv (f x) v⟩) ∧
      ∀ x (v : N.E x), (⟨sweep h (1,x),u.equiv (1,x) v⟩ : E.Total) =
        ⟨g x,(L.equiv x v.1,v.2)⟩
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec
open scoped Manifold ContDiff

/-- Transport of the specified normal identifications in ambient coordinates.
The final n coordinates make both added blocks even dimensional. -/
def normalTransition : Prop :=
  ∀ {P W : Manifold} [ConnectedSpace P] [CompactSpace P] [CompactSpace W]
    {n : ℕ} {A B : Oriented (cylinder P)} (R : Representative n A) (S : Representative n B)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (x : C(X,R.M)) (y : C(X,S.M)) (i : C(R.M,W)) (j : C(S.M,W)),
    Embedding R.M W i → Embedding S.M W j → W.dim = n → i.comp x = j.comp y →
    (∃ e : X ≃ₕ P, baseMap R x = e.toFun) →
    ∀ h : Path (baseMap R x) (baseMap S y),
    Even (R.b.ambient + n) ∧ Even (S.b.ambient + n) ∧
    ∃ (D : Reduction (Y := P) (stabilized A R.b.extra))
      (E : Reduction (Y := P) (stabilized B S.b.extra)),
      let N := paddedModel (D.model.pullback (baseMap R x)) S.b.ambient n
      let U := paddedModel D.model S.b.ambient n
      let V' := paddedModel E.model R.b.ambient n
      ∃ (d : U.Iso V') (u : (N.pullback (projection X)).Iso (V'.pullback (sweep h))),
        (∀ z (v : N.E z), (⟨sweep h (0,z),u.equiv (0,z) v⟩ : V'.Total) =
          ⟨baseMap R x z,d.equiv (baseMap R x z) v⟩) ∧
        ∀ z (a : Tangent R.M (x z)) (b : Tangent S.M (y z)),
          tangentMap R.M.model W.model i ⟨x z,a⟩ =
            tangentMap S.M.model W.model j ⟨y z,b⟩ →
          ∀ (v : normal R.M R.b.emb (x z)) (w : normal S.M S.b.emb (y z)) (c : V n),
            (⟨sweep h (1,z),u.equiv (1,z) ((D.equiv (R.f (x z)) (R.b.iso (x z) v),
              derivative S.M S.b.emb (y z) b + w.val),c)⟩ : V'.Total) =
                ⟨baseMap S y z,((E.equiv (S.f (y z)) (S.b.iso (y z) w),
                  derivative R.M R.b.emb (x z) a + v.val),c)⟩
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec TOP05.CollarSpec
open SmoothManifolds.CollarData
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {P M Y : Manifold} {n : ℕ} {A B : Oriented (cylinder P)}

/-- The adjustment is supported inside a half collar and fixes the actual
end maps and normal identifications, including on the seam. The old embedding,
stage and orientation are used throughout. -/
def untouched (k : CollarSpec.Collar Y) (x : Y) : Prop :=
  x ∈ Boundary Y ∨ x ∉ (fun p : Boundary Y × CollarTime => atTime k p.1 p.2) ''
    {p | p.2.val < 1/2}

structure Adjustment (R : Representative n A) (k : CollarSpec.Collar R.M) where
  H : C(I × R.M,P × I)
  start : ∀ x, H (0,x) = R.f x
  fixed : ∀ t x, untouched k x → H (t,x) = R.f x
  product : ∀ (q : Boundary R.M) (t : CollarTime), t.val < 1/4 →
    (H (1,atTime k q t)).1 = (R.f q.val).1 ∧
    ((R.f q.val).2 = 0 → (H (1,atTime k q t)).2.val = t.val) ∧
    ((R.f q.val).2 = 1 → (H (1,atTime k q t)).2.val = 1 - t.val)
  iso : ∀ t x, normal R.M R.b.emb x ≃ₗ[ℝ] (stabilized A R.b.extra).Fiber (H (t,x))
  agrees : ∀ t x, t = 0 ∨ untouched k x → ∀ v,
    (stabilized A R.b.extra).point (H (t,x)) (iso t x v) =
      (stabilized A R.b.extra).point (R.f x) (R.b.iso x v)
  families : ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,I × R.M))
    (v : ∀ z, normal R.M R.b.emb (p z).2),
    Continuous (fun z => (v z).val) ↔ Continuous (fun z =>
      (stabilized A R.b.extra).point (H (p z)) (iso (p z).1 (p z).2 (v z)))
  size : ∀ p : cylinder P,
    R.b.ambient = R.M.dim + ((A.bundle.part (A.bundle.rank p)).rank + R.b.extra)
  oriented : ∀ t x (b : Frame R.M x),
    R.o.sign x b * chartSign A (H (t,x)) =
      polarity (ordered (size (H (t,x))) (derivative R.M R.b.emb x) b
        (((blockFrame A R.b.extra (H (t,x))).map (iso t x).symm).reindex finSumFinEquiv)).det

def adjust : Prop :=
  ∀ {P : Manifold} [ConnectedSpace P] [CompactSpace P] {n : ℕ}
    {A : Oriented (cylinder P)} (R : Representative n A) (k : CollarSpec.Collar R.M),
      Nonempty (Adjustment R k)

def onFace (a : Face M Y) : C(M,Y) := ⟨edge a,a.embed.2.continuous⟩

/-- The map agrees with the prescribed markings in the full product chart.
In the new cylinder coordinate the inward collar time is divided by three. -/
def EndChart (a : Face M Y) (k : CollarSpec.Collar Y) (f : Y → P × I) (height : ℝ → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ q : Boundary Y, q.val ∈ outer a →
    ∀ t : CollarTime, t.val < ε →
      (f (atTime k q t)).1 = (f q.val).1 ∧ (f (atTime k q t)).2.val = height t.val

/-- A relative degree-one representative on the specified smooth source. -/
structure Result {W : Manifold}
    (hw : W.dim = n) (F : C(W,P × I)) (o : GEO12.Orientation W)
    (r : PDSpec.cycles (X := space W) (bd W) n) (target : PDSpec.H (X := cylinder P) (ends P) n) where
  ξ : Oriented (cylinder P)
  J : Identification W o ξ F
  size : ∀ p : cylinder P, J.ambient = n + (ξ.bundle.rank p + J.extra)
  evenRank : ∀ p : cylinder P, Even (ξ.bundle.rank p + J.extra)
  fundamental : Fundamental W o J.emb hw (PDSpec.cls r)
  degree : PDSpec.pairDegreeOne (X := space W) (Y := cylinder P) (A := bd W) (B := ends P)
    (TopCat.ofHom F) (PDSpec.cls r) target

def Result.toPair [ConnectedSpace P] {W : Manifold} (compact : CompactSpace W)
    {hw : W.dim = n} {F : C(W,P × I)} {o : GEO12.Orientation W}
    {r : PDSpec.cycles (X := space W) (bd W) n} {z : PDSpec.H (X := cylinder P) (ends P) n}
    (G : Result hw F o r z) : PairMap (X := cylinder P) (ends P) n z :=
  ⟨G.ξ,⟨W,hw,compact,o,F,G.J,G.size,G.evenRank,
    fun e => (e.false (Classical.arbitrary P,0)).elim,PDSpec.cls r,G.fundamental⟩,G.degree⟩
end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec TOP05.CollarSpec
open TOP05.PlaneBundle
open TOP05.Transport (Positive)
open SmoothManifolds.CollarData PDSpec
open scoped Manifold
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4800
variable {P M W Y : Manifold} {n : ℕ} {A B : Oriented (cylinder P)}
  {R : Representative n A} {S : Representative n B}
  {a : Face M R.M} {b : Face M S.M}
  {c : CollarSpec.Collar R.M} {d : CollarSpec.Collar S.M}

def preserves (R : Representative n A) (i : C(R.M,W)) (o : GEO12.Orientation W)
    (hw : W.dim = n) : Prop :=
  ∀ x (u : Frame R.M x) (v : Frame W (i x)),
    (∀ j, mfderiv R.M.model W.model i x (u j) = v (Fin.cast (R.dim.trans hw.symm) j)) →
      R.o.sign x u = o.sign (i x) v

def adjustedFace (U : Adjustment R c) (a : Face M R.M) : C(M,P) :=
  ContinuousMap.fst.comp ((U.H.curry 1).comp (onFace a))

/-- Append a standard block in the prescribed order. -/
def appendBasis {E : Type} [AddCommGroup E] [Module ℝ E] {r : ℕ}
    (b : Module.Basis (Fin r) ℝ E) (d : ℕ) :=
  (b.prod (Pi.basisFun ℝ (Fin d))).reindex finSumFinEquiv

/-- Test the orientation of a padded cylinder model directly on the
original chart frames with two standard coordinate blocks appended. -/
def PaddedSign (A : Oriented (cylinder P)) (k d n : ℕ)
    (D : Reduction (Y := P) (stabilized A k)) {r : ℕ}
    (b : Module.Basis (Fin r) ℝ (paddedModel D.model d n).F)
    (o : FrameOrientation (paddedModel D.model d n)) : Prop :=
  ∀ p : cylinder P, ∃ e : r = (A.bundle.part (A.bundle.rank p)).rank + k + d + n,
    let ref := ((blockFrame A k p).map (D.equiv p)).reindex finSumFinEquiv
    Positive o p.1 (b.equiv (appendBasis (appendBasis ref d) n) (finCongr e)) ↔
      chartSign A p = 1

/-- Coordinates for the output target bundle in the second cylinder model
with an even auxiliary ambient space added at the end. -/
structure ProductModel (K : VBundle ℝ P) {r : ℕ} (b : Module.Basis (Fin r) ℝ K.F)
    (o : FrameOrientation K) (m : ℕ) (ξ : Oriented (cylinder P)) (k : ℕ) where
  stage : ℕ
  same : k = stage
  coord : ∀ p : cylinder P, (stabilized ξ stage).Fiber p ≃ₗ[ℝ] K.E p.1 × V m
  continuous : ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,P × I))
    (v : ∀ z, (stabilized ξ stage).Fiber (p z)),
    Continuous (fun z => (stabilized ξ stage).point (p z) (v z)) ↔
      Continuous (fun z => (⟨(p z).1,coord (p z) (v z)⟩ : (K.sum (VBundle.trivial ℝ P m)).Total))
  size : ∀ p : cylinder P, (ξ.bundle.part (ξ.bundle.rank p)).rank + stage = r + m
  oriented : ∀ p : cylinder P, ∀ g : K.F ≃ₗ[ℝ] K.E p.1,
    let frame := (appendBasis b m).map ((g.prodCongr (LinearEquiv.refl ℝ _)).trans (coord p).symm)
    Positive o p.1 g ↔ polarity
      ((((blockFrame ξ stage p).reindex finSumFinEquiv).reindex (finCongr (size p))).toMatrix
        frame).det = chartSign ξ p

section Output
variable {F : C(W,P × I)} {o : GEO12.Orientation W} {ξ : Oriented (cylinder P)}
    {K : VBundle ℝ P} {r m : ℕ} {base : Module.Basis (Fin r) ℝ K.F} {ori : FrameOrientation K}
    (J : Identification W o ξ F) (D : ProductModel K base ori m ξ J.extra)

def valueAt (p : W) (v : normal W J.emb p) : (K.sum (VBundle.trivial ℝ P m)).Total :=
  ⟨(F p).1,D.coord (F p) (D.same ▸ J.iso p v)⟩

def evaluates {k : ℕ} (sz : k = J.ambient) (p : W) (v : V k)
    (w : (K.sum (VBundle.trivial ℝ P m)).Total) : Prop :=
  ∃ u : normal W J.emb p, u.val = resize sz v ∧ valueAt J D p u = w

/-- The restricted comparison is constant in collar time, in continuous
normal coordinates that are the identity on the marked end. -/
def ConstantOnCollar (e : Face M Y) (k : CollarSpec.Collar Y) (i : C(Y,W)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧
    let U := {p : Boundary Y × CollarTime // p.1.val ∈ outer e ∧ p.2.val < ε}
    let x := fun p : U => i p.val.1.val
    let y := fun p : U => i (atTime k p.val.1 p.val.2)
    let N := normal W J.emb
    ∃ L : ∀ p : U, N (x p) ≃ₗ[ℝ] N (y p),
      (∀ p, p.val.2 = timeZero → ∀ v, (L p v).val = v.val) ∧
      (∀ p v, valueAt J D (y p) (L p v) = valueAt J D (x p) v) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,U)) (v : ∀ z, N (x (p z))),
        Continuous (fun z => (v z).val) ↔ Continuous (fun z => (L (p z) (v z)).val)
end Output

/-- In the auxiliary normal bundle the right collar is traversed by a
continuous transport. No derivative of the compressed inclusion is used. -/
def Across {Z : Manifold} {a : Face M Y} {b : Face M Z}
    {c : CollarSpec.Collar Y} {d : CollarSpec.Collar Z} (s : Stack a b c d)
    {m : ℕ} (u : s.W → V m) (move : ∀ y, normal s.W u (s.j y) → V m) : Prop :=
  ∃ H : C(I × Z,Z),
    (∀ y, H (0,y) = y) ∧ (∀ y, H (1,s.shift y) = y) ∧
    (∀ t x, H (1,s.strip (t,x)) = edge b x) ∧
    (∀ t y, s.shift y = y → H (t,y) = y) ∧
    ∃ L : ∀ p : I × Z, normal s.W u (s.j p.2) ≃ₗ[ℝ] normal s.W u (s.j (H p)),
      (∀ y v, (L (0,y) v).val = v.val) ∧
      (∀ y v, (L (1,y) v).val = move y v) ∧
      (∀ t y, s.shift y = y → ∀ v, (L (t,y) v).val = v.val) ∧
      ∀ {Z' : Type} [TopologicalSpace Z'] (p : C(Z',I × Z))
        (v : ∀ z, normal s.W u (s.j (p z).2)),
        Continuous (fun z => (v z).val) ↔ Continuous (fun z => (L (p z) (v z)).val)

def blocks {m l k : ℕ} (v : V m) (w : V l) (x : V k) (z : V n) :=
  Fin.append v (Fin.append w (Fin.append x z))

/-- Evaluate the adjusted comparisons in cylinder coordinates. -/
def normalValue (U : Adjustment R c) (L : Reduction (Y := P) (stabilized A R.b.extra))
    (x : R.M) (v : normal R.M R.b.emb x) :=
  L.equiv (U.H (1,x)) (U.iso 1 x v)

variable [CompactSpace M]

/-- Stable gluing in one oriented product model. Both endpoint equations
refer to the specified comparisons. The three evaluation identities
describe the single normal identification on the whole glued manifold,
including both joints of the inserted homotopy. -/
structure Matched (U : Adjustment R c) (V' : Adjustment S d) (s : Stack a b c d)
    (h : Path (adjustedFace U a) (adjustedFace V' b)) {F : C(s.W,P × I)}
    {o : GEO12.Orientation s.W} {ξ : Oriented (cylinder P)} (J : Identification s.W o ξ F) where
  leftEven : Even (S.b.ambient + n)
  rightEven : Even (R.b.ambient + n)
  L : Reduction (Y := P) (stabilized A R.b.extra)
  K : Reduction (Y := P) (stabilized B S.b.extra)
  l : ℕ
  k : ℕ
  bl : Module.Basis (Fin l) ℝ (paddedModel L.model S.b.ambient n).F
  bk : Module.Basis (Fin k) ℝ (paddedModel K.model R.b.ambient n).F
  ol : FrameOrientation (paddedModel L.model S.b.ambient n)
  ok : FrameOrientation (paddedModel K.model R.b.ambient n)
  signL : PaddedSign A R.b.extra S.b.ambient n L bl ol
  signK : PaddedSign B S.b.extra R.b.ambient n K bk ok
  ranks : k = l
  change : (paddedModel L.model S.b.ambient n).Iso (paddedModel K.model R.b.ambient n)
  band : ((paddedModel (L.model.pullback (adjustedFace U a)) S.b.ambient n).pullback
    (projection M.carrier)).Iso ((paddedModel K.model R.b.ambient n).pullback (sweep h))
  positive : ∀ p f, Positive ol p f ↔ Positive ok p
    ((((bk.equiv bl (finCongr ranks)).trans f).trans (change.equiv p)))
  bandPositive : ∀ t x f, Positive ol (adjustedFace U a x) f ↔ Positive ok (sweep h (t,x))
    ((((bk.equiv bl (finCongr ranks)).trans f).trans (band.equiv (t,x))))
  first : ∀ x (v : (paddedModel L.model S.b.ambient n).E (adjustedFace U a x)),
    (⟨sweep h (0,x),band.equiv (0,x) v⟩ : (paddedModel K.model R.b.ambient n).Total) =
      ⟨adjustedFace U a x,change.equiv (adjustedFace U a x) v⟩
  last : ∀ x (r : Tangent R.M (edge a x)) (q : Tangent S.M (edge b x)),
    tangentMap R.M.model s.W.model s.i ⟨edge a x,r⟩ =
      tangentMap S.M.model s.W.model s.j ⟨edge b x,q⟩ →
    ∀ (v : normal R.M R.b.emb (edge a x)) (w : normal S.M S.b.emb (edge b x)) (z : V n),
      (⟨sweep h (1,x),band.equiv (1,x) ((normalValue U L _ v,
        derivative S.M S.b.emb _ q + w.val),z)⟩ : (paddedModel K.model R.b.ambient n).Total) =
          ⟨adjustedFace V' b x,((normalValue V' K _ w,derivative R.M R.b.emb _ r + v.val),z)⟩
  m : ℕ
  even : Even m
  u : s.W → V m
  regular : Embedded s.W u
  move : ∀ y, normal s.W u (s.j y) → V m
  across : Across s u move
  D : ProductModel (paddedModel K.model R.b.ambient n) bk ok m ξ J.extra
  dim : m + (R.b.ambient + (S.b.ambient + n)) = J.ambient
  embedding : ∀ p, J.emb p = resize dim (Fin.append (u p) (0 : V (R.b.ambient + (S.b.ambient + n))))
  left : ∀ x (j : normal s.W u (s.i x)) (r : Tangent R.M x)
      (v : normal R.M R.b.emb x) (q : V S.b.ambient) (z : V n),
    evaluates J D dim (s.i x) (blocks j.val (derivative R.M R.b.emb x r + v.val) q z)
      ⟨(U.H (1,x)).1,(change.equiv (U.H (1,x)).1 ((normalValue U L x v,q),z),
        derivative s.W u (s.i x) (-(mfderiv R.M.model s.W.model s.i x r)) + j.val)⟩
  right : ∀ y (j : normal s.W u (s.j (s.shift y))) (r : V R.b.ambient)
      (q : Tangent S.M y) (w : normal S.M S.b.emb y) (z : V n),
    evaluates J D dim (s.j (s.shift y)) (blocks j.val r (derivative S.M S.b.emb y q + w.val) z)
      ⟨(V'.H (1,y)).1,(((normalValue V' K y w,r),z),
        derivative s.W u (s.j y) (mfderiv S.M.model s.W.model s.j y q) + move (s.shift y) j)⟩
  middle : ∀ t x (j : normal s.W u (s.j (s.strip (t,x))))
      (r : Tangent R.M (edge a x)) (q : Tangent S.M (edge b x))
      (v : normal R.M R.b.emb (edge a x)) (w : normal S.M S.b.emb (edge b x))
      (z : V n) (r' : Tangent S.M (edge b x)),
    tangentMap R.M.model s.W.model s.i ⟨edge a x,r⟩ =
      tangentMap S.M.model s.W.model s.j ⟨edge b x,r'⟩ →
    let α := Real.cos (Real.pi*t.val/2)
    let β := Real.sin (Real.pi*t.val/2)
    evaluates J D dim (s.j (s.strip (t,x)))
      (blocks j.val (derivative R.M R.b.emb (edge a x) r + v.val)
        (derivative S.M S.b.emb (edge b x) q + w.val) z)
      ⟨sweep h (t,x),(band.equiv (t,x) ((normalValue U L _ v,
          derivative S.M S.b.emb (edge b x) (α • q + β • r') + w.val),z),
        derivative s.W u (s.j (edge b x))
          (mfderiv S.M.model s.W.model s.j (edge b x) (β • q - α • r')) +
          move (s.strip (t,x)) j)⟩
  incoming : ConstantOnCollar J D a c s.i
  outgoing : ConstantOnCollar J D b d s.j

end IndexGeometry.TOP08.SeamSpec

namespace IndexGeometry.TOP08.SeamSpec
open TOP05 GEO12 NormalSpec NormalMapSpec BordismSpec TOP05.CollarSpec
open SmoothManifolds.CollarData PDSpec
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- In either cylinder, on the seam as well as on the outer face, the
adjusted normal comparison is the original end comparison in product
coordinates. The coordinates start at the identity. -/
def productComparison : Prop :=
  ∀ {P : Manifold} {n : ℕ} {A : Oriented (cylinder P)}
    (R : Representative n A) (c : CollarSpec.Collar R.M)
    (U : Adjustment R c) (D : Reduction (Y := P) (stabilized A R.b.extra)),
    let Q := {p : Boundary R.M × CollarTime // p.2.val < 1/4}
    let x := fun p : Q => p.val.1.val
    let y := fun p : Q => atTime c p.val.1 p.val.2
    let N := normal R.M R.b.emb
    ∃ L : ∀ p : Q, N (x p) ≃ₗ[ℝ] N (y p),
      (∀ p, p.val.2 = timeZero → ∀ v, (L p v).val = v.val) ∧
      (∀ p v, (⟨(U.H (1,y p)).1,normalValue U D (y p) (L p v)⟩ : D.model.Total) =
        ⟨(R.f (x p)).1,D.equiv (R.f (x p)) (R.b.iso (x p) v)⟩) ∧
      ∀ {Z : Type} [TopologicalSpace Z] (p : C(Z,Q)) (v : ∀ z, N (x (p z))),
        Continuous (fun z => (v z).val) ↔ Continuous (fun z => (L (p z) (v z)).val)

/-- A normal stack with the two given outer markings. Its cylinder
representative is obtained by Result.toPair using the stack compactness. -/
def Stacked {P M : Manifold} [CompactSpace M] {n : ℕ}
    {z : H (X := cylinder P) (ends P) (n+2)}
    (X Y : PairMap (X := cylinder P) (ends P) (n+2) z)
    (a : Face M X.rep.M) (b : Face M Y.rep.M)
    (c : CollarSpec.Collar X.rep.M) (d : CollarSpec.Collar Y.rep.M)
    {f g : C(M,P)} (h : Path f g) : Prop :=
    ∃ (U : Adjustment X.rep c) (V' : Adjustment Y.rep d) (s : Stack a b c d)
      (F : C(s.W,P × I)) (r : cycles (X := space s.W) (bd s.W) (n+2))
      (o : GEO12.Orientation s.W) (G : Result (s.dim.trans X.rep.dim) F o r z),
      (∀ x, F (s.i x) = ((U.H (1,x)).1,portion (U.H (1,x)).2)) ∧
      (∀ y, F (s.j (s.shift y)) = ((V'.H (1,y)).1,last (V'.H (1,y)).2)) ∧
      (∀ t x, F (s.j (s.strip (t,x))) = (sweep h (t,x),middle t)) ∧
      (∀ x ∈ outer a, F (s.i x) = ((X.rep.f x).1,0)) ∧
      (∀ y ∈ outer b, F (s.j y) = ((Y.rep.f y).1,1)) ∧
      EndChart a c (F ∘ s.i) (fun t => t/3) ∧ EndChart b d (F ∘ s.j) (fun t => 1-t/3) ∧
      LocalAgreement s.i X.rep.z r ∧ LocalAgreement s.j Y.rep.z r ∧
      preserves X.rep s.i o (s.dim.trans X.rep.dim) ∧
      preserves Y.rep s.j o (s.dim.trans X.rep.dim) ∧
      ∃ h' : Path (adjustedFace U a) (adjustedFace V' b),
        (∀ t, h' t = h t) ∧ Nonempty (Matched U V' s h' G.J)

/-- The two parametrizations of M incorporate the seam diffeomorphism.
Only the underlying homotopy equivalence of the first simple marking is
needed. The target class may be any common relative class. -/
def stackNormals : Prop :=
  ∀ {P M : Manifold} [ConnectedSpace P] [CompactSpace P] [CompactSpace M],
    Closed M → ∀ {n : ℕ} {z : H (X := cylinder P) (ends P) (n+2)}
      (X Y : PairMap (X := cylinder P) (ends P) (n+2) z)
      (a : Face M X.rep.M) (b : Face M Y.rep.M)
      (c : CollarSpec.Collar X.rep.M) (d : CollarSpec.Collar Y.rep.M)
      (e : M ≃ₕ P) {g : C(M,P)} (h : Path e.toFun g),
    (∀ x, X.rep.f (edge a x) = (e x,1)) →
    (∀ x, Y.rep.f (edge b x) = (g x,0)) →
    (∀ x ∈ outer a, (X.rep.f x).2 = 0) → (∀ x ∈ outer b, (Y.rep.f x).2 = 1) →
    Stacked X Y a b c d h

/-- Diffeomorphic seam faces with separately supplied parametrizations.
The track is given as an arbitrary continuous homotopy on the first end. -/
def stackIdentified : Prop :=
  ∀ {P M N : Manifold} [ConnectedSpace P] [CompactSpace P] [CompactSpace M],
    Closed M → ∀ {n : ℕ} {z : H (X := cylinder P) (ends P) (n+2)}
      (X Y : PairMap (X := cylinder P) (ends P) (n+2) z)
      (a : Face M X.rep.M) (b : Face N Y.rep.M)
      (c : CollarSpec.Collar X.rep.M) (d : CollarSpec.Collar Y.rep.M)
      (φ : M ≃ₘ⟮M.model,N.model⟯ N) (e : M ≃ₕ P) (H : C(I × M,P)),
    (∀ x, H (0,x) = e x) →
    (∀ x, X.rep.f (edge a x) = (e x,1)) →
    (∀ x, Y.rep.f (edge b (φ x)) = (H (1,x),0)) →
    (∀ x ∈ outer a, (X.rep.f x).2 = 0) → (∀ x ∈ outer b, (Y.rep.f x).2 = 1) →
    ∃ (b' : Face M Y.rep.M) (h : Path e.toFun (H.curry 1)),
      (∀ x, edge b' x = edge b (φ x)) ∧ outer b' = outer b ∧
      (∀ t x, h t x = H (t,x)) ∧ Stacked X Y a b' c d h
end IndexGeometry.TOP08.SeamSpec
