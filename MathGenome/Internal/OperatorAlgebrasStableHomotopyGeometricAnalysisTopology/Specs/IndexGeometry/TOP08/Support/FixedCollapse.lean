import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result4_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Collapse

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202Specs.Topology P202Specs.SingularChains P202.Cellular CategoryTheory
open scoped OnePoint Classical
namespace IndexGeometry.TOP08.FixedCollapseSpec
open NormalSpec NormalMapSpec PDSpec
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
variable {n d j : ℕ} {X : TopCat.{0}} {A B : Oriented X}

abbrev Sphere (d : ℕ) := OnePoint (V d)
abbrev Target (A : Oriented X) (j : ℕ) := OnePoint (stabilized A j).Total
abbrev MapAt (A : Oriented X) (d j : ℕ) := C(Sphere d, Target A j)

structure Stage (n : ℕ) {X : TopCat.{0}} (A : Oriented X) where
  d : ℕ
  j : ℕ
  size : ∀ x : X, d = n + (A.bundle.rank x + j)
  evenRank : ∀ x : X, Even (A.bundle.rank x + j)
  emptyStage : IsEmpty X → d = n + j ∧ Even j
  map : MapAt A d j
  based : map ∞ = ∞

def attach (A : Oriented X) (j p : ℕ) (v : (stabilized A j).Total) (a : V p) :
    (stabilized A (j+p)).Total :=
  let D := stabilized A j
  let x := D.proj v
  let w := (block A j x).symm (D.vector v)
  (stabilized A (j+p)).point x (block A (j+p) x (w.1, Fin.append w.2 a))

def Suspends (s t : Stage n A) (p : ℕ) : Prop :=
  Even p ∧ ∃ h : s.d + p = t.d, ∃ k : s.j + p = t.j,
    ∀ y : V s.d, ∀ a : V p,
      t.map ↑(resize h (Fin.append y a)) =
        OnePoint.map (fun v => k ▸ attach A s.j p v a) (s.map ↑y)

def Step (s t : Stage n A) : Prop :=
  (∃ p, Suspends s t p) ∨
  ∃ h : s.d = t.d, ∃ k : s.j = t.j,
    (show MapAt A t.d t.j from h ▸ k ▸ s.map).HomotopicRel t.map {∞}

def stableSetoid (n : ℕ) (A : Oriented X) : Setoid (Stage n A) where
  r := Relation.EqvGen Step
  iseqv := ⟨.refl, fun h => .symm _ _ h, fun h g => .trans _ _ _ h g⟩

abbrev Stable (n : ℕ) (A : Oriented X) := Quotient (stableSetoid n A)
def stable (s : Stage n A) : Stable n A := Quotient.mk _ s

abbrev Domain (R : Representative n A) := ((stabilized A R.b.extra).pullback R.f).Total

def tube (R : Representative n A) (c : ℝ) (z : Domain R) : V R.b.ambient :=
  let D := (stabilized A R.b.extra).pullback R.f
  let x := D.proj z
  let w := ((R.b.iso x).symm (D.vector z)).val
  R.b.emb x + (1 + c * ‖w‖)⁻¹ • w

def raw (R : Representative n A) (c : ℝ) : Sphere R.b.ambient → Target A R.b.extra :=
  OnePoint.map (Thom.pullbackTotal (stabilized A R.b.extra) R.f) ∘
    CollapseSpec.collapse (tube R c)

def Represents (R : Representative n A) (s : Stage n A) : Prop :=
  ∃ c : ℝ, 0 < c ∧ Topology.IsOpenEmbedding (tube R c) ∧
    ∃ h : R.b.ambient = s.d, ∃ k : R.b.extra = s.j,
      (show Sphere s.d → Target A s.j from h ▸ k ▸ raw R c) = s.map

def constructionType : Prop :=
  ∀ {X : TopCat.{0}} [T2Space X] [CompactSpace X] {A : Oriented X} {n : ℕ}
    (R : FixedClosed n A), (∃ s, Represents R.val s) ∧
      ∀ s t, Represents R.val s → Represents R.val t → stable s = stable t

def Collared (s t : Stage n A) : Prop :=
  ∃ h : s.d = t.d, ∃ k : s.j = t.j, ∃ H : C(Time × Sphere t.d, Target A t.j),
    (∀ u, H (u,∞) = ∞) ∧ ∃ ε : ℝ, 0 < ε ∧
      (∀ u : Time, u.val < ε → ∀ y,
        H (u,y) = (show MapAt A t.d t.j from h ▸ k ▸ s.map) y) ∧
      (∀ u : Time, 1 - ε < u.val → ∀ y, H (u,y) = t.map y)

def bordismType : Prop :=
  ∀ {X : TopCat.{0}} [T2Space X] [CompactSpace X] {A : Oriented X} {n : ℕ}
    (R S : FixedClosed n A) (w : FixedBordism R.val S.val), w.T.side = ∅ →
    ∀ s t, Represents R.val s → Represents S.val t →
      ∃ a b, Suspends s a w.bottom.pad ∧ Suspends t b w.top.pad ∧ Collared a b

def descentType : Prop :=
  ∀ {X : TopCat.{0}} [T2Space X] [CompactSpace X] (n : ℕ) (A : Oriented X),
    ∃ F : FixedClasses n A → Stable n A, ∀ R : FixedClosed n A,
      ∀ s, Represents R.val s → F (Quotient.mk _ R) = stable s

def Transported (e : StableIso A B) (s : Stage n B) (t : Stage n A) : Prop :=
  s.j = e.right ∧ t.j = e.left ∧ ∃ h : s.d = t.d,
    ∀ y : V s.d, ∀ x : X, ∀ v : (stabilized B e.right).Fiber x,
      HEq (s.map ↑y) (↑((stabilized B e.right).point x v) : Target B e.right) ↔
      HEq (t.map ↑(resize h y))
        (↑((stabilized A e.left).point x (e.iso.inv.linear x v)) : Target A e.left)

def varyingType : Prop :=
  ∀ {X : TopCat.{0}} [T2Space X] [CompactSpace X] {A B : Oriented X} {n : ℕ}
    (R : FixedClosed n A) (S : FixedClosed n B) (w : Bordism R.val S.val),
    w.T.side = ∅ → ∀ s t, Represents R.val s → Represents S.val t →
      ∃ a b u v, Suspends s a w.bottom.pad ∧ Suspends t b w.top.pad ∧
        Transported w.bottom.transport a u ∧ Transported w.top.transport b v ∧ Collared u v

abbrev SCat (d : ℕ) := TopCat.of (Sphere d)
abbrev TotalCat (A : Oriented X) (j : ℕ) := TopCat.of (stabilized A j).Total
abbrev TCat (A : Oriented X) (j : ℕ) := TopCat.of (Target A j)
def center (d : ℕ) (t : Convexity.StdSimplex ℝ (Fin (d+1))) : V d :=
  fun i => t.weights i.succ - 1 / ((d : ℝ) + 1)

def PositiveSphere (c : cycles (X := SCat d) {∞} d) : Prop :=
  ∃ (a b : cycles (X := SCat d) ({OnePoint.some (0 : V d)}ᶜ) d)
    (s : Simplex (SCat d) d),
    (∀ t, simplexEquiv (SCat d) d s t = OnePoint.some (center d t)) ∧
    a.val = c.val ∧ b.val = Finsupp.single s 1 ∧ cls (X := SCat d) a = cls (X := SCat d) b

def away (A : Oriented X) (j : ℕ) : Set (TotalCat A j) :=
  (Set.range (fun x => (stabilized A j).point x 0))ᶜ

def outside (A : Oriented X) (j : ℕ) : Set (TCat A j) :=
  (Set.range (fun x => (↑((stabilized A j).point x 0) : Target A j)))ᶜ

open P202Specs.CupProduct in
def ThomCocycle (A : Oriented X) (j k : ℕ) (a : Cochain ℤ (TotalCat A j) k) : Prop :=
  delta ℤ (TotalCat A j) k a = 0 ∧
  (∀ s, inside (X := TotalCat A j) (away A j) s → a (Finsupp.single s 1) = 0) ∧
  ∀ x : X, ∃ h : (A.bundle.part (A.bundle.rank x)).rank + j = k,
    let b := (blockFrame A j x).reindex (finSumFinEquiv.trans (finCongr h))
    ∃ s : Simplex (TotalCat A j) k,
      (∀ t, simplexEquiv _ _ s t = (stabilized A j).point x
        (∑ i, center k t i • b i)) ∧
      (a (Finsupp.single s 1) : ℝ) = chartSign A x

def incl (A : Oriented X) (j : ℕ) : TotalCat A j ⟶ TCat A j :=
  TopCat.ofHom ⟨_, OnePoint.continuous_coe⟩

def push {Y Z : TopCat.{0}} (f : Y ⟶ Z) (k : ℕ) := ((chainMap ℤ ℤ f).f k).hom

/-- Read the image relative to the complement of the zero section, excise
infinity, cap on the front, and project back to the base. -/
def Formula (R : Representative n A) (s : Stage n A) (k : ℕ)
    (h : s.d = k+n) (c : cycles (X := SCat s.d) {∞} s.d)
    (a : P202Specs.CupProduct.Cochain ℤ (TotalCat A s.j) k) : Prop :=
  ∃ (u v : cycles (X := TCat A s.j) (outside A s.j) s.d)
    (w : cycles (X := TotalCat A s.j) (away A s.j) s.d)
    (b : cycles (X := space R.M) (bd R.M) n) (l m : cycles (X := X) ∅ n)
    (π : TotalCat A s.j ⟶ X),
    u.val = push (TopCat.ofHom s.map) s.d c.val ∧
    v.val = push (incl A s.j) s.d w.val ∧ cls u = cls v ∧
    (∀ z, π z = (stabilized A s.j).proj z) ∧
    l.val = push π n (integerCap k n a (h ▸ w.val)) ∧
    cls b = R.z ∧ m.val = push (TopCat.ofHom R.f) n b.val ∧ cls l = cls m

def imageType : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X], Finite (Σ k, Cell X k) →
    ∀ {A : Oriented X} {n : ℕ} (R : FixedClosed n A) (s : Stage n A),
      Represents R.val s →
      ∃ k : ℕ, Even k ∧ (∀ x, A.bundle.rank x + s.j = k) ∧
        ∃ h : s.d = k+n, (∃ c, PositiveSphere (d := s.d) c) ∧
          (∃ a, ThomCocycle A s.j k a) ∧
          ∀ c a, PositiveSphere c → ThomCocycle A s.j k a → Formula R.val s k h c a

def cylinderType : Prop := Transport.orientedType.{0}

end IndexGeometry.TOP08.FixedCollapseSpec
