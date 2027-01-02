import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTraceFit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SideCommute

noncomputable section
namespace IndexGeometry.TOP08.SideMorse.Exchange
open JointTopology HandleData MorseData QuadraticData Set Filter Topology
universe u
variable {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}

variable (P : Piece H a b k q)

abbrev Base := ↥(level H.h a \ P.foot '' {p | ‖p.2.val‖ < 1})
include P in
def last : Icc a b := ⟨b,P.interval.2.1.le,le_rfl⟩

def finish (x : Base P) := P.outer (x,last P)

structure Track (i j : ℕ) where
  base : Wall i j → Base P
  emb : IsEmbedding base
  smooth : ∀ z, matchesAt (wallPlots i j) (plotsOn C _) base z
  outside : ∀ p, (base p).val ∉ range P.foot

variable {P}

namespace Track
variable (L : Track P i j)

def run := P.outer ∘ Prod.map L.base (id : Icc a b → Icc a b)
def low := Subtype.val ∘ L.base
def high := finish P ∘ L.base

end Track
def Along {X : Type*} (P : Piece H a b k q) (F : C.W.X → X) : Prop :=
  ∀ (x : Base P) (s t : Icc a b), F (P.outer (x,s)) = F (P.outer (x,t))

open scoped ContDiff
/-- A change of the time variable supported strictly between the two cuts.
It acts by translation on a neighborhood of the specified time. -/
structure Clock (a c x y : ℝ) where
  map : ℝ → ℝ
  smooth : ContDiff ℝ ∞ map
  pos : ∀ t, 0 < deriv map t
  fixed : ∀ t ∉ Ioo a c, map =ᶠ[𝓝 t] id
  shift : ∀ᶠ t in 𝓝 x, map t = t + (y-x)

/-- Barycentric parameters for the two local clocks and the original time. -/
def Admissible (w : ℝ × ℝ) : Prop := 0 ≤ w.1 ∧ 0 ≤ w.2 ∧ w.1 + w.2 ≤ 1

namespace Clock
variable {x y z v : ℝ} (F : Clock a c x y) (G : Clock a c z v)

def mix (w : ℝ × ℝ) (t : ℝ) :=
  (1 - w.1 - w.2)*t + w.1*F.map t + w.2*G.map t

end Clock
/-- Use the complementary cut so the length of each critical interval is
unchanged. The two clocks translate the old midpoints to the new ones. -/
def cut (a b c : ℝ) := a+c-b

structure Schedule (P : Piece H a b k q) (Q : Piece H b c i j) where
  later : Clock a c ((a+b)/2) ((cut a b c+c)/2)
  earlier : Clock a c ((b+c)/2) ((a+cut a b c)/2)
  weight : C.W.X → ℝ × ℝ
  middle : ∃ f g : C.W.X → ℝ, IsSmoothReal C.W.smooth f ∧ IsSmoothReal C.W.smooth g ∧
    EqOn weight (fun x => (f x,g x)) (level H.h b) ∧
    (∀ p, ∀ᶠ y in 𝓝 (P.free p), (f y,g y) = ((1,0) : ℝ × ℝ)) ∧
    (∀ p, ∀ᶠ y in 𝓝 (Q.foot p), (f y,g y) = ((0,1) : ℝ × ℝ))
  valid : ∀ x ∈ slab H.h a c, Admissible (weight x)
  first : ∀ z, weight (P.inner z) = (1,0)
  second : ∀ z, weight (Q.inner z) = (0,1)
  side : ∃ r : Radius, ∀ p : C.S.X × Radius, p.2.val < r.val →
    ∀ t : unitInterval, t.val ∈ Icc a c → weight (C.side (p,t)) = (0,0)


variable {Q : Piece H b c i j}
namespace Schedule
variable (S : Schedule P Q)
def read (x : C.W.X) := S.later.mix S.earlier (S.weight x) (H.h x)

/-- A uniform open time set on which all barycentric choices are inactive. -/
def inactive : Set ℝ := interior {t | ∀ w, S.later.mix S.earlier w t = t}

end Schedule
/-- Agreement at an end only on the exterior cylinder, including the rim. -/
def Follows (B : Piece H a b k q) (endTime : Icc a b) : Prop :=
  ∀ᶠ s in 𝓝 endTime.val, ∀ (t : Icc a b), t.val = s → ∀ p,
    B.outer (p,t) = H.flow.move (B.outer (p,endTime)) s

def firstTime (B : Piece H a b k q) : Icc a b := ⟨a,le_rfl,B.interval.2.1.le⟩

def relativeTime (a b t : ℝ) := 2*(t-a)/(b-a)-1
def absoluteTime (a b s : ℝ) := a+(b-a)*((s+1)/2)

open JointTopology.TraceMorse.Shell
/-- At the critical point only a stationary substitution is allowed. -/
def resize (z : Plane k q) (t : ℝ) :=
  if t = f z then z else shiftTo z t

/-- Both product descriptions use reference transport near this end.
The model remembers the precise radial coordinate, also on its axes. -/
def Straight (P : Piece H a b k q) (t : Icc a b) : Prop :=
  Follows P t ∧ ∀ᶠ s in 𝓝 t.val, ∀ z, H.h (P.inner z) = s →
    ∃ w, w.val = resize z.val (relativeTime a b t.val) ∧
      H.h (P.inner w) = t.val ∧ P.inner z = H.flow.move (P.inner w) s

/-- Both parametrizations use the given regular transport from the
specified end on every slice in this interval. -/
def StraightOn (P : Piece H a b k q) (t : Icc a b) (I : Set ℝ) :=
  (∀ s : Icc a b, s.val ∈ I → ∀ p, P.outer (p,s) = H.flow.move (P.outer (p,t)) s.val) ∧
  ∀ z, H.h (P.inner z) ∈ I → ∃ w, w.val = resize z.val (relativeTime a b t.val) ∧
    H.h (P.inner w) = t.val ∧ P.inner z = H.flow.move (P.inner w) (H.h (P.inner z))

/-- In the old time coordinate the exchanged cut meets each block
strictly inside the half adjacent to its untouched end. -/
structure Prepared (P : Piece H a b k q) (Q : Piece H b c i j) (S : Schedule P Q) : Prop where
  left : Along P S.weight
  right : Along Q S.weight
  lower : Straight P (last P)
  upper : Straight Q (firstTime Q)
  bottom : ∃ t ∈ Ioo a ((a+b)/2), S.later.map t = cut a b c ∧
    StraightOn P (firstTime P) (Icc a t)
  top : ∃ t ∈ Ioo ((b+c)/2) c, S.earlier.map t = cut a b c ∧
    StraightOn Q (last Q) (Icc t c)


def prepareType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    (P : Piece H a b k q) (Q : Piece H b c i j),
    Disjoint (range P.free) (range Q.foot) →
    ∃ (P' : Piece H a b k q) (Q' : Piece H b c i j) (S : Schedule P' Q'),
      P'.foot = P.foot ∧ P'.free = P.free ∧ P'.graph = P.graph ∧
      Q'.foot = Q.foot ∧ Q'.free = Q.free ∧ Q'.graph = Q.graph ∧
      Prepared P' Q' S

def Prepared.morseType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} {S : Schedule P Q},
    Prepared P Q S → IsMorse C.W.smooth S.read

def Schedule.boundsType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} (S : Schedule P Q),
    ∀ x, S.read x ∈ Icc (0:ℝ) 1

def Schedule.criticalType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} (S : Schedule P Q),
    Along P S.weight → Along Q S.weight → ∀ x,
      IsCritical C.W.smooth S.read x ↔ IsCritical C.W.smooth H.h x

def Schedule.distinctType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} (S : Schedule P Q),
    Along P S.weight → Along Q S.weight →
      InjOn S.read {x | IsCritical C.W.smooth S.read x}

def Schedule.outsideLevelType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} (S : Schedule P Q),
    ∀ t ∉ Ioo a c, level S.read t = level H.h t

def Schedule.inactiveOutsideType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} (S : Schedule P Q),
    ∀ t ∉ Ioo a c, t ∈ S.inactive

def Schedule.inactiveReadType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} (S : Schedule P Q),
    ∀ {x}, H.h x ∈ S.inactive → S.read x = H.h x

def Schedule.stripType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} (S : Schedule P Q),
    ∃ r : Radius, ∀ p, p.1.2.val < r.val → S.read (C.side p) = p.2.val

def Schedule.retainType : Prop :=
  ∀ {d k q i j : ℕ} {C : Region.{u} d} {H : Height C} {a b c : ℝ}
    {P : Piece H a b k q} {Q : Piece H b c i j} (S : Schedule P Q),
    ∀ {K : Height C}, K.h = S.read →
      (∀ xs, Runs H 0 a xs → Runs K 0 a xs) ∧ (∀ ys, Runs H c 1 ys → Runs K c 1 ys)

end IndexGeometry.TOP08.SideMorse.Exchange
