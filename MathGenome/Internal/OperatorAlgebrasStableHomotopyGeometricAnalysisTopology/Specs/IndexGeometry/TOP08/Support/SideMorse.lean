import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleOrder
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SingleCrossing

noncomputable section
namespace IndexGeometry.TOP08.SideMorse
open JointTopology HandleData MorseData Set Filter Topology
open SmoothManifolds
universe u

abbrev Radius := Ioo (0:ℝ) 1

/-- Delete just the marked side. Its completion adds S × I at radius zero
in the given chart. Compactness away from every thin strip and escape from
compact sets make this a compact manifold with product corners. -/
structure Region (d : ℕ) where
  W : Body.{u} (d+1)
  S : Closed.{u} (d-1)
  dim : Nonempty S.X → 0 < d
  side : (S.X × Radius) × unitInterval → W.X
  chart : openProduct (pair (pair (charts S.smooth) (ambient Subtype.val))
    (ambient Subtype.val)) (charts W.smooth) side
  compact : ∀ r : Radius, IsCompact (side '' {p | p.1.2.val < r.val})ᶜ
  escape : ∀ K : Set W.X, IsCompact K → ∃ r : Radius,
    ∀ p, p.1.2.val < r.val → side p ∉ K
  A : Body.{u} d
  B : Body.{u} d
  leftClosed : boundary A.smooth = ∅
  rightClosed : boundary B.smooth = ∅
  lo : A.X → W.X
  hi : B.X → W.X
  left : Collar A.smooth W lo
  right : Collar B.smooth W hi
  apart : Disjoint (range lo) (range hi)
  ends : range lo ∪ range hi = boundary W.smooth
  bottom : S.X × Radius → A.X
  top : S.X × Radius → B.X
  corners : ∃ r : Radius, ∀ p : S.X × Radius, p.2.val < r.val →
    (∀ (s : Ico (0:ℝ) left.width) (t : unitInterval), s.val < r.val → t.val = s.val →
      left.j (bottom p,s) = side (p,t)) ∧
    (∀ (s : Ico (0:ℝ) right.width) (t : unitInterval), s.val < r.val → t.val = 1-s.val →
      right.j (top p,s) = side (p,t))

variable {d : ℕ} (C : Region.{u} d)

private theorem reflectPlot {n : ℕ} {s : Set (ModelData.Euclidean n)}
    (g : s → unitInterval) (x : s) :
    ambient Subtype.val s g x ↔ ambient Subtype.val s (unitInterval.symm ∘ g) x := by
  constructor
  · rintro ⟨U,o,m,f,h,e⟩
    refine ⟨U,o,m,fun y => 1 - f y,contDiffOn_const.sub h,?_⟩
    filter_upwards [e] with y hy
    exact congrArg (fun z : ℝ => 1 - z) hy
  · rintro ⟨U,o,m,f,h,e⟩
    refine ⟨U,o,m,fun y => 1 - f y,contDiffOn_const.sub h,?_⟩
    filter_upwards [e] with y hy
    change f y.val = 1 - (g y).val at hy
    change 1 - f y.val = (g y).val
    rw [hy, sub_sub_cancel]

def Region.reverse : Region.{u} d where
  W := C.W
  S := C.S
  dim := C.dim
  side p := C.side (p.1,unitInterval.symm p.2)
  chart := by
    let e := (Homeomorph.refl (C.S.X × Radius)).prodCongr unitInterval.symmHomeomorph
    refine ⟨C.chart.1.comp e.isOpenEmbedding, ?_⟩
    intro z n s g x hx
    exact (and_congr_right fun _ => reflectPlot (Prod.snd ∘ g) x).trans
      (C.chart.2 (e z) n s (e ∘ g) x (congrArg e hx))
  compact := by
    intro r
    convert C.compact r using 1
    congr 1
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(p.1,unitInterval.symm p.2),hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨(p.1,unitInterval.symm p.2),hp,by simp⟩
  escape K h := by
    obtain ⟨r,hr⟩ := C.escape K h
    exact ⟨r,fun p => hr (p.1,unitInterval.symm p.2)⟩
  A := C.B
  B := C.A
  leftClosed := C.rightClosed
  rightClosed := C.leftClosed
  lo := C.hi
  hi := C.lo
  left := C.right
  right := C.left
  apart := C.apart.symm
  ends := (union_comm _ _).trans C.ends
  bottom := C.top
  top := C.bottom
  corners := by
    obtain ⟨r,h⟩ := C.corners
    refine ⟨r,fun p hp => ⟨fun s t hs ht => (h p hp).2 s _ hs ?_,
      fun s t hs ht => (h p hp).1 s _ hs ?_⟩⟩ <;>
      rw [unitInterval.coe_symm_eq,ht] <;> simp

abbrev plotsOn (U : Set C.W.X) : Plots U :=
  fun s g x => charts C.W.smooth s (Subtype.val ∘ g) x

def regular (h : C.W.X → ℝ) (a b : ℝ) : Prop :=
  ∀ x ∈ slab h a b, ¬ IsCritical C.W.smooth h x

/-- Smooth transport to the indicated absolute time on each regular slab.
Differentiation in the second argument gives the unit-height field. -/
structure Flow (h : C.W.X → ℝ) where
  move : C.W.X → ℝ → C.W.X
  stay : ∀ x, move x (h x) = x
  travel : ∀ a b, 0 ≤ a → b ≤ 1 → regular C h a b →
    (∀ x ∈ slab h a b, ∀ t ∈ Icc a b, h (move x t) = t ∧
      ∀ s ∈ Icc a b, move (move x t) s = move x s) ∧
    ∀ t ∈ Icc a b,
      let j := fun p : level h t × Icc a b => move p.1.val p.2.val
      IsEmbedding j ∧ range j = slab h a b ∧
      ∀ z, matchesAt (pair (plotsOn C (level h t)) (ambient Subtype.val))
        (charts C.W.smooth) j z

structure Height where
  h : C.W.X → ℝ
  morse : IsMorse C.W.smooth h
  bounds : ∀ x, h x ∈ Icc (0:ℝ) 1
  bottom : level h 0 = range C.lo
  top : level h 1 = range C.hi
  finite : {x | IsCritical C.W.smooth h x}.Finite
  distinct : InjOn h {x | IsCritical C.W.smooth h x}
  interior : ∀ x, IsCritical C.W.smooth h x → x ∉ boundary C.W.smooth
  flow : Flow C h
  width : Radius
  ends : ∀ t : unitInterval, t.val < width.val →
    (∀ x (s : Ico (0:ℝ) C.left.width), s.val = t.val →
      h (C.left.j (x,s)) = s.val ∧ flow.move (C.lo x) s.val = C.left.j (x,s)) ∧
    (∀ x (s : Ico (0:ℝ) C.right.width), s.val = t.val →
      h (C.right.j (x,s)) = 1-s.val ∧ flow.move (C.hi x) (1-s.val) = C.right.j (x,s))
  side : ∀ p : C.S.X × Radius, p.2.val < width.val → ∀ t : unitInterval,
    h (C.side (p,t)) = t.val ∧ ¬ IsCritical C.W.smooth h (C.side (p,t)) ∧
    ∀ s : unitInterval, flow.move (C.side (p,t)) s.val = C.side (p,s)

open QuadraticData
variable {C} (H : Height C)

/-- A marked quadratic handle with a product exterior. Both feet are
parametrized in the actual levels. Time is rescaled from [-1,1]. -/
structure Piece (a b : ℝ) (k q : ℕ) where
  dim : k + q = d+1
  interval : 0 ≤ a ∧ a < b ∧ b ≤ 1
  size : ℝ
  pos : 0 < size
  inner : block k q size → C.W.X
  emb : IsEmbedding inner
  smooth : ∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) inner z
  time : ∀ z, H.h (inner z) = a + (b-a)*((f z.val + 1)/2)
  foot : Wall k q → C.W.X
  free : Wall q k → C.W.X
  low : ∀ p, ∃ z, z.val = QuadraticData.bottom size p ∧ inner z = foot p
  high : ∀ p, ∃ z, z.val = (QuadraticData.bottom size p).swap ∧ inner z = free p
  left : IsEmbedding foot ∧ range foot ⊆ level H.h a ∧
    ∀ z, matchesAt (wallPlots k q) (charts C.W.smooth) foot z
  right : IsEmbedding free ∧ range free ⊆ level H.h b ∧
    ∀ z, matchesAt (wallPlots q k) (charts C.W.smooth) free z
  critical : ∃ z, z.val = 0 ∧ HasIndex C.W.smooth H.h (inner z) k ∧
    ∀ x ∈ slab H.h a b, IsCritical C.W.smooth H.h x ↔ x = inner z
  outer : ↥(level H.h a \ foot '' {p | ‖p.2.val‖ < 1}) × Icc a b → C.W.X
  exterior : IsEmbedding outer ∧ ∀ z, matchesAt (pair (plotsOn C _) (ambient Subtype.val))
    (charts C.W.smooth) outer z
  start : ∀ p, p.2.val = a → outer p = p.1.val
  height : ∀ p, H.h (outer p) = p.2.val
  cover : range inner ∪ range outer = slab H.h a b
  meet : ∀ z p, inner z = outer p ↔ ∃ u : Rim k q,
    z.val = recover (dirs u,2*(p.2.val-a)/(b-a)-1,size) ∧ p.1.val = foot (rim u)
  fixed : ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
    ∀ t : unitInterval, t.val ∈ Icc a b →
      C.side (p,t) ∉ range inner ∧ ∃ z, outer z = C.side (p,t) ∧
        ∀ s : unitInterval, s.val = a → z.1.val = C.side (p,s)

variable {H} {a b c : ℝ} {k q : ℕ}

def Piece.graph (P : Piece H a b k q) (x y : C.W.X) : Prop :=
  x ∉ range P.foot ∧ y ∉ range P.free ∧
    ∃ z, z.1.val = x ∧ z.2.val = b ∧ P.outer z = y

/-- Through the unchanged open exteriors, all the feet in a batch
pull back disjointly to its first level, rims included. -/
inductive Batch (H : Height C) (k : ℕ) :
    ℝ → ℝ → ℕ → (C.W.X → C.W.X → Prop) → Prop
  | single {a b : ℝ} {q : ℕ} (P : Piece H a b k q) : Batch H k a b 1 P.graph
  | join {a b c : ℝ} {n m g j} (L : Batch H k a b n g) (R : Batch H k b c m j)
      (apart : ∀ y ∈ level H.h b, (∃ x, g x y) ∨ ∃ z, j y z) :
      Batch H k a c (n+m) (fun x z => ∃ y, g x y ∧ j y z)

abbrev Group := ℕ × ℕ

inductive Runs (H : Height C) : ℝ → ℝ → List Group → Prop
  | nil (a : ℝ) : Runs H a a []
  | cons {a b c : ℝ} {k n : ℕ} {g xs} (L : Batch H k a b n g) (R : Runs H b c xs) :
      Runs H a c ((k,n) :: xs)

def Presents (H : Height C) (xs : List Group) : Prop :=
  Runs H 0 1 xs ∨ (xs = [] ∧ regular C H.h 0 1)

def orderedType : Prop :=
  ∀ {d : ℕ} (C : Region.{u} d), ∃ (H : Height C) (xs : List Group),
    Presents H xs ∧ xs.Pairwise (fun i j => i.1 < j.1)

def swapOrMerge (x y : Group) : List Group :=
  if x.1 = y.1 then [(x.1,x.2+y.2)] else [y,x]

/-- The move is supported inside a slab away from a smaller side collar.
The flow is compared on short time intervals around unchanged points. -/
def Fixed (H K : Height C) (a b : ℝ) : Prop :=
  ∃ U : Set C.W.X, IsOpen U ∧ {x | H.h x ∉ Ioo a b} ⊆ U ∧
    (∃ r : Radius, ∀ p, p.1.2.val < r.val → C.side p ∈ U) ∧
    EqOn K.h H.h U ∧ ∀ x ∈ U, ∀ᶠ t in 𝓝 (H.h x), K.flow.move x t = H.flow.move x t

def exchangeType : Prop :=
  ∀ {d : ℕ} {C : Region.{u} d} (H : Height C) (a b c : ℝ)
    (x y : Group) (g j : C.W.X → C.W.X → Prop),
    Batch H x.1 a b x.2 g → Batch H y.1 b c y.2 j → y.1 ≤ x.1 →
    ∃ K : Height C, Fixed H K a c ∧ Runs K a c (swapOrMerge x y) ∧
      (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧
      (∀ ys, Runs H c 1 ys → Runs K c 1 ys)

open Crossing
/-- The normal coordinate of the second core in the first free face.
This includes the empty normal space for a birth followed by a joining tube. -/
def Once (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q) : Prop :=
  ∃ e : Coordinates k, Chart e ∧
    (∀ t, (∃ v, P.free (v,Crossing.disk 0) = Q.foot (t,Crossing.disk 0)) ↔ t = e.symm 0) ∧
    ∃ X : V k → V k,
      (∀ᶠ u in 𝓝 (0 : V k), ∃ p, P.free p = Q.foot (e.symm u,Crossing.disk 0) ∧
        X u = p.2.val) ∧ Function.Surjective (fderiv ℝ X 0)

/-- The new regular flow identifies the full top with the bottom and
carries later framed embeddings by composition. -/
def cancelType : Prop :=
  ∀ {d k q : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    (P : Piece H a b k (q+1)) (Q : Piece H b c (k+1) q),
    Once P Q → ∃ K : Height C, Fixed H K a c ∧ regular C K.h a c ∧
      slab K.h a c = slab H.h a c ∧ level K.h a = level H.h a ∧ level K.h c = level H.h c


def dual (d : ℕ) (x : Group) : Group := (d+1-x.1,x.2)

def DualPieces (H : Height C) (K : Height C.reverse) : Prop :=
  ∀ {a b : ℝ} {k q : ℕ} (P : Piece H a b k q),
    ∃ Q : Piece K (1-b) (1-a) q k, Q.foot = P.free ∧ Q.free = P.foot ∧
      (∀ x y, Q.graph x y ↔ P.graph y x) ∧
      ∀ z, ∃ w, w.val = z.val.swap ∧ Q.inner w = P.inner z

def reversalType : Prop :=
  ∀ {d : ℕ} {C : Region.{u} d} (H : Height C),
    ∃ K : Height C.reverse, (∀ x, K.h x = 1 - H.h x) ∧ DualPieces H K ∧
      ∀ xs, Presents H xs → Presents K (xs.reverse.map (dual d))

/-- Exchange without changing either parametrized attaching map in
the common exterior. The upper framing is recorded on the final level. -/
def commuteType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    (P : Piece H a b k q) (Q : Piece H b c i j),
    Disjoint (range P.free) (range Q.foot) →
    ∃ (K : Height C) (t : ℝ) (R : Piece K a t i j) (T : Piece K t c k q),
      Fixed H K a c ∧ (∀ p, P.graph (R.foot p) (Q.foot p)) ∧
      (∀ p, R.graph (P.foot p) (T.foot p)) ∧
      (∀ p, Q.graph (P.free p) (T.free p)) ∧
      (∀ p, T.graph (R.free p) (Q.free p)) ∧
      (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧
      (∀ ys, Runs H c 1 ys → Runs K c 1 ys)

structure Isotopy (H : Height C) (b : ℝ) where
  move : level H.h b × unitInterval → level H.h b
  start : ∀ x, move (x,0) = x
  smooth : let j := fun p => (move p,p.2)
           let plots : Plots (level H.h b × unitInterval) := pair (plotsOn C (level H.h b)) (ambient Subtype.val)
           Function.Bijective j ∧ IsEmbedding j ∧ ∀ z, matchesAt plots plots j z
  fixed : ∃ r : Radius, ∀ p, p.1.2.val < r.val → ∀ x : level H.h b,
    x.val = C.side p → ∀ t, move (x,t) = x

def avoidType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    (P : Piece H a b k q) (Q : Piece H b c i j), i ≤ k →
    ∃ F : Isotopy H b, ∀ p, (F.move (⟨Q.foot p,Q.left.2.1 (mem_range_self _)⟩,1)).val
      ∉ range P.free

def Framed (C : Region.{u} d) (L : Set C.W.X) {i j : ℕ}
    (e : Wall i j → L) : Prop :=
  IsEmbedding e ∧ ∀ z, matchesAt (wallPlots i j) (plotsOn C L) e z

def Carries (C : Region.{u} d) (L M : Set C.W.X) (g : L ≃ₜ M) : Prop :=
  (∀ z, matchesAt (plotsOn C L) (plotsOn C M) g z) ∧
  ∀ {i j : ℕ} (e : Wall i j → L), Framed C L e → Framed C M (g ∘ e)

def transportType : Prop :=
  ∀ {d : ℕ} {C : Region.{u} d} (H : Height C) {a b : ℝ},
    0 ≤ a → a ≤ b → b ≤ 1 → regular C H.h a b →
    ∃ g : level H.h b ≃ₜ level H.h a, Carries C _ _ g ∧
      (∀ x, (g x).val = H.flow.move x.val a) ∧
      ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
        ∀ (s t : unitInterval), s.val = a → t.val = b →
          ∀ x, x.val = C.side (p,t) → (g x).val = C.side (p,s)
end IndexGeometry.TOP08.SideMorse
