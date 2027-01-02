import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideMorse
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

noncomputable section
namespace IndexGeometry.TOP08.TestSphere
open JointTopology HandleData MorseData SideMorse Crossing Set Filter Topology
universe u
variable {d k j r n m : ℕ} {C : Region.{u} d} {H K : Height C} {a b c : ℝ}

abbrev Sheet (C : Region.{u} d) (k j : ℕ) := Wall k j → C.W.X
abbrev Rel (C : Region.{u} d) := C.W.X → C.W.X → Prop

def Through {X : Type*} (g : Rel C) (f h : X → C.W.X) : Prop :=
  ∀ x, g (f x) (h x)

/-- Record the full parametrized footprints at the bottom and the free faces
at the top. In a join the unchanged faces pass through the opposite exterior. -/
inductive Layer (H : Height C) (k j : ℕ) : ℝ → ℝ → ℕ → Rel C →
    Set (Sheet C k j) → Set (Sheet C j k) → Prop
  | empty (a : ℝ) : Layer H k j a a 0 (fun x y => x ∈ level H.h a ∧ x = y) ∅ ∅
  | one {a b : ℝ} (P : Piece H a b k j) : Layer H k j a b 1 P.graph {P.foot} {P.free}
  | join {a b c : ℝ} {n m : ℕ} {g h A B D E}
      (L : Layer H k j a b n g A B) (R : Layer H k j b c m h D E)
      (apart : ∀ y ∈ level H.h b, (∃ x, g x y) ∨ ∃ z, h y z) :
      Layer H k j a c (n+m) (fun x z => ∃ y, g x y ∧ h y z)
        (A ∪ {f | ∃ e ∈ D, Through g f e})
        (E ∪ {f | ∃ e ∈ B, Through h e f})

def count (xs : List SideMorse.Group) (i : ℕ) :=
  ((xs.filter fun x => x.1 == i).map Prod.snd).sum

def Sorted (xs : List SideMorse.Group) := xs.Pairwise (fun i j => i.1 < j.1)

def Ordered (H : Height C) (xs : List SideMorse.Group) :=
  Presents H xs ∧ Sorted xs

/-- The lowest two layers. The second layer may be empty, including
when the first layer ends at time one. -/
structure Window (H : Height C) (k j : ℕ) where
  b : ℝ
  c : ℝ
  n : ℕ
  m : ℕ
  lower : Rel C
  upper : Rel C
  feet : Set (Sheet C k (j+1))
  faces : Set (Sheet C (j+1) k)
  nextFeet : Set (Sheet C (k+1) j)
  nextFaces : Set (Sheet C j (k+1))
  tail : List SideMorse.Group
  low : Layer H k (j+1) 0 b n lower feet faces
  high : Layer H (k+1) j b c m upper nextFeet nextFaces
  later : Runs H c 1 tail
  order : Sorted tail
  large : ∀ x ∈ tail, k+1 < x.1

def Marked (H : Height C) (t : ℝ) (f : Sheet C k j) :=
  IsEmbedding f ∧ range f ⊆ level H.h t ∧
    ∀ z, matchesAt (wallPlots k j) (charts C.W.smooth) f z

def axis (f : Sheet C k j) (x : HandleData.Sphere k) := f (x,Crossing.disk 0)

def Cross (F : Sheet C (j+1) k) (T : Sheet C (k+1) j) : Prop :=
  ∃ e : Coordinates k, Chart e ∧
    (∀ t, axis T t ∈ range (axis F) ↔ t = e.symm 0) ∧
    ∃ X : V k → V k,
      (∀ᶠ u in 𝓝 (0 : V k), ∃ p, F p = axis T (e.symm u) ∧ X u = p.2.val) ∧
      Function.Surjective (fderiv ℝ X 0)

/-- In a chart containing the entire spanning disk, the first normal
coordinate points inward and the others frame the disk. Only the germ
of the thickening is relevant. An ambient isotopy can be absorbed into
the choice of chart by pulling it back. -/
def Standard (H : Height C) (t : ℝ) (T : Sheet C (k+1) (r+1)) : Prop :=
  ∃ (φ : V (k+1) × V r → level H.h t) (L : V (r+1) ≃L[ℝ] (ℝ × V r)),
    openProduct (ambient id) (plotsOn C _) φ ∧
    ∀ᶠ v in 𝓝 (0 : V (r+1)), ∀ x : HandleData.Sphere (k+1),
      T (x,Crossing.disk v) = (φ ((1-(L v).1) • x.val,(L v).2)).val

structure Test (W : Window H k (r+1)) (F : Sheet C (r+2) k) where
  early : Sheet C (k+1) (r+1)
  late : Sheet C (k+1) (r+1)
  marked : Marked H W.b early
  carried : Through W.upper early late
  framed : Marked H W.c late
  chosen : F ∈ W.faces
  once : Cross F early
  misses : ∀ G ∈ W.faces, G ≠ F → Disjoint (range (axis G)) (range (axis early))
  trivial : Standard H W.c late

def IncomingIso (C : Region.{u} d) : Prop :=
  ∃ i : C(C.A.X,C.W.X), (⇑i) = C.lo ∧
    ∀ x, Function.Bijective (FundamentalGroup.map i x)

def ConnectedEnds (C : Region.{u} d) := ConnectedSpace C.W.X ∧ ConnectedSpace C.A.X

/-- Read the tree outwards from the old component. At each step the
second foot is outside every ball still to be absorbed. -/
def Tree (W : Window H 0 d) : Prop :=
  ∃ (balls : Fin W.n → Sheet C (d+1) 0) (edges : Fin W.n → Sheet C 1 d),
    range balls = W.faces ∧ Function.Injective balls ∧
    range edges ⊆ W.nextFeet ∧ Function.Injective edges ∧
    ∀ i, ∃ s t, axis (edges i) s ∈ range (balls i) ∧
      ∀ l, i ≤ l → axis (edges i) t ∉ range (balls l)

/-- Cancellation on the given manifold, retaining both complementary
presentations and a side-relative outgoing transport for every framing. -/
def Erases (H K : Height C) (a c : ℝ) : Prop :=
  Fixed H K a c ∧ regular C K.h a c ∧ slab K.h a c = slab H.h a c ∧
  level K.h a = level H.h a ∧ level K.h c = level H.h c ∧
  (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧ (∀ ys, Runs H c 1 ys → Runs K c 1 ys) ∧
  ∃ g : level H.h c ≃ₜ level H.h a, Carries C _ _ g ∧
    (∀ x, (g x).val = K.flow.move x.val a) ∧
    ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
      ∀ (s t : unitInterval), s.val = a → t.val = c →
        ∀ x, x.val = C.side (p,t) → (g x).val = C.side (p,s)

/-- After permuting the two batches put a root edge first and its ball
last. The old foot lies outside all zero balls. -/
def RootStep (W : Window H 0 d) : Prop :=
  ∃ (J : Height C) (a c : ℝ) (P : Piece J a W.b 0 (d+1)) (Q : Piece J W.b c 1 d),
    P.free ∈ W.faces ∧ Q.foot ∈ W.nextFeet ∧
    (∃ s, (∀ p, p.1 = s → Q.foot p ∈ range P.inner) ∧
      ∀ p, p.1 ≠ s → Q.foot p ∈ range P.outer ∧ ∀ F ∈ W.faces, Q.foot p ∉ range F) ∧
    (∃ g A B, Layer J 0 (d+1) 0 a (W.n-1) g A B) ∧
    (∃ g A B, Layer J 1 d c W.c (W.m-1) g A B) ∧ Runs J W.c 1 W.tail ∧
    ∃ K, Erases J K a c

def zeroType : Prop :=
  ∀ {d : ℕ} {C : Region.{u} d} {H : Height C} {xs}, 6 ≤ d+1 →
    ConnectedEnds C → Ordered H xs →
    (∀ W : Window H 0 d, Tree W ∧ (0 < W.n → RootStep W)) ∧
    ∃ K : Height C, ∃ ys, Ordered K ys ∧ count ys 0 = 0 ∧
      count ys 1 + count xs 0 = count xs 1 ∧ ∀ i, 2 ≤ i → count ys i = count xs i

/-- Shrink the upper footprints by an isotopy on the intermediate level,
retaining their parametrized cores. -/
def Thinned (W : Window H k j) (U : Window K k j) :=
  U.b = W.b ∧ U.c = W.c ∧ U.n = W.n ∧ U.m = W.m ∧ U.tail = W.tail ∧
  U.faces = W.faces ∧ U.feet = W.feet ∧ level K.h U.b = level H.h W.b ∧
  ∃ I : Isotopy H W.b, ∃ e : W.nextFeet ≃ U.nextFeet, ∀ f,
    axis (e f).val = axis f.val ∧ range (e f).val ⊆ range f.val ∧
    ∀ p, ∃ x : level H.h W.b, x.val = f.val p ∧ (I.move (x,1)).val = (e f).val p

def longitudeType : Prop :=
  ∀ {d r : ℕ} {C : Region.{u} d} {H : Height C} (W : Window H 1 (r+1)),
    6 ≤ d+1 → ConnectedEnds C → IncomingIso C →
    ∀ F ∈ W.faces, ∃ K : Height C, ∃ U : Window K 1 (r+1),
      Thinned W U ∧ Nonempty (Test U F)

/-- Compare parametrized levels, with their marked side germs. -/
def Identifies (H K : Height C) (a b : ℝ) (e : level H.h a ≃ₜ level K.h b) :=
  Carries C _ _ e ∧
  ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
    ∀ (s t : unitInterval), s.val = a → t.val = b →
      ∀ x, x.val = C.side (p,s) → (e x).val = C.side (p,t)

def Sends {X : Type*} (e : level H.h a ≃ₜ level K.h b) (f g : X → C.W.X) :=
  ∀ p, ∃ x, x.val = f p ∧ (e x).val = g p

variable {W : Window H k (r+1)} {F : Sheet C (r+2) k}

/-- The two cuts may need to move to make room even when c was one. -/
def Inserted (T : Test W F) : Prop :=
  ∃ (J : Height C) (b c t u : ℝ)
    (P : Piece J c t (k+1) (r+1)) (Q : Piece J t u (k+2) r),
    (∃ g A B, Layer J k (r+2) 0 b W.n g A B) ∧
    (∃ g A B, Layer J (k+1) (r+1) b c W.m g A B) ∧ Runs J u 1 W.tail ∧
    (∃ φ : V d → level J.h c, openProduct (ambient id) (plotsOn C _) φ ∧
      range P.foot ⊆ range (Subtype.val ∘ φ) ∧
      ∀ p, Q.foot p ∈ range P.free ∨ ∃ x, P.graph (φ x).val (Q.foot p)) ∧
    Once P Q ∧ (∃ K, Erases J K c u) ∧
    ∃ e : level H.h W.c ≃ₜ level J.h c,
      Identifies H J W.c c e ∧ Sends e T.late P.foot

def Exposed (T : Test W F) : Prop :=
  ∃ (J : Height C) (a b c : ℝ) (P : Piece J a b k (r+2)) (Q : Piece J b c (k+1) (r+1))
    (xs ys : List SideMorse.Group), Runs J 0 a xs ∧ Runs J c 1 ys ∧
    (∀ i, count xs i = if i = k then W.n - 1 else 0) ∧
    (∀ i, count ys i = count W.tail i + (if i = k+1 then W.m else 0) +
      (if i = k+2 then 1 else 0)) ∧
    Once P Q ∧ (∃ K, Erases J K a c) ∧
    ∃ e : level H.h W.b ≃ₜ level J.h b,
      Identifies H J W.b b e ∧ Sends e F P.free ∧ Sends e T.early Q.foot

def removalType : Prop :=
  ∀ {d k r : ℕ} {C : Region.{u} d} {H : Height C} {W : Window H k (r+1)}
    {F : Sheet C (r+2) k} (T : Test W F), 6 ≤ d+1 → 1 ≤ k → k ≤ d+1-4 →
    Inserted T ∧ Exposed T ∧
    ∃ K : Height C, ∃ ys, Ordered K ys ∧ ∀ i,
      count ys i = count W.tail i + (if i = k then W.n - 1 else 0) +
        (if i = k+1 then W.m else 0) + (if i = k+2 then 1 else 0)

end IndexGeometry.TOP08.TestSphere
