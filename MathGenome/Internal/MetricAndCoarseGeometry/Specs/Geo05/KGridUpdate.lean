import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChartGrid
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Local CAT(0) regions and simultaneous midpoint replacement on an endpoint grid. -/

set_option autoImplicit false

open Set
open scoped BigOperators

namespace Geo05.GridUpdateSpec

universe u
variable {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}

open ChartGridSpec (Grid right IsSegmentMidpoint)

/-- The allowed tuples with their terminal vertex fixed. -/
def Fixed (G : Grid o δ n) (y : X) (p : Fin (n + 1) → X) : Prop :=
  G.Perturbation p ∧ p (Fin.last n) = y

/-- Simultaneous midpoint replacement, using only the old tuple's neighbors. -/
def IsUpdate (p q : Fin (n + 1) → X) : Prop :=
  q 0 = p 0 ∧ q (Fin.last n) = p (Fin.last n) ∧
    ∀ (i : Fin n) (hi : i.val + 1 < n),
      IsSegmentMidpoint (p i.castSucc) (p (right i hi)) (q i.succ)

/-- Length of a polygonal edge, measured by the ambient distance. -/
def edgeLength (p : Fin (n + 1) → X) (i : Fin n) : ℝ :=
  dist (p i.castSucc) (p i.succ)

/-- Length of the polygon with vertices given by the tuple. -/
def polygonalLength (p : Fin (n + 1) → X) : ℝ :=
  ∑ i : Fin n, edgeLength p i

def fixedType := ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ},
  Grid o δ n → X → (Fin (n + 1) → X) → Prop
def updateType := ∀ {X : Type u} [MetricSpace X] {n : ℕ},
  (Fin (n + 1) → X) → (Fin (n + 1) → X) → Prop
def edgeLengthType := ∀ {X : Type u} [MetricSpace X] {n : ℕ}, (Fin (n + 1) → X) → Fin n → ℝ
def polygonalLengthType := ∀ {X : Type u} [MetricSpace X] {n : ℕ}, (Fin (n + 1) → X) → ℝ

/-- One convex CAT(0) region contains the closed perturbation balls for an entire block. -/
def blockRegion : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) (i : Fin (n + 1)),
    ∃ C : Set X, SegmentSpec.GeodesicConvex C ∧ ComparisonSpec.cat 0 C ∧
      ∀ j : Fin (n + 1), i.val ≤ j.val → j.val ≤ i.val + 3 →
        ∀ z : X, dist z (G.vertices j) ≤ δ → z ∈ C

/-- Any perturbed points from two vertices in a common block have a unique ambient join. -/
def blockJoin : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) (i j k : Fin (n + 1)),
    i.val ≤ j.val → j.val ≤ i.val + 3 → i.val ≤ k.val → k.val ≤ i.val + 3 →
    ∀ {a b : X}, dist a (G.vertices j) ≤ δ → dist b (G.vertices k) ≤ δ →
      Nonempty (Unique (SegmentSpec.GeodesicSegment a b))

def fixedNonempty : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) (y : X), dist y (G.vertices (Fin.last n)) ≤ δ →
      ∃ p : Fin (n + 1) → X, Fixed G y p

def existsUniqueUpdate : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {p : Fin (n + 1) → X}, G.Perturbation p →
      ∃! q : Fin (n + 1) → X, IsUpdate p q

def updateFixed : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {y : X} {p q : Fin (n + 1) → X},
    Fixed G y p → IsUpdate p q → Fixed G y q

/-- The coordinate estimate also applies to tuples with different terminal vertices. -/
def coordinateDist : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {p p' q q' : Fin (n + 1) → X},
    G.Perturbation p → G.Perturbation p' → IsUpdate p q → IsUpdate p' q' →
      ∀ (i : Fin n) (hi : i.val + 1 < n),
        dist (q i.succ) (q' i.succ) ≤
          (dist (p i.castSucc) (p' i.castSucc) + dist (p (right i hi)) (p' (right i hi))) / 2

def firstEdge : Prop :=
  ∀ {X : Type u} [MetricSpace X] {n : ℕ} (hn : 2 ≤ n) {p q : Fin (n + 1) → X},
    IsUpdate p q → edgeLength q ⟨0, by omega⟩ ≤
      (edgeLength p ⟨0, by omega⟩ + edgeLength p ⟨1, by omega⟩) / 2

def lastEdge : Prop :=
  ∀ {X : Type u} [MetricSpace X] {n : ℕ} (hn : 2 ≤ n) {p q : Fin (n + 1) → X},
    IsUpdate p q → edgeLength q ⟨n - 1, by omega⟩ ≤
      (edgeLength p ⟨n - 2, by omega⟩ + edgeLength p ⟨n - 1, by omega⟩) / 2

def interiorEdge : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {p q : Fin (n + 1) → X}, G.Perturbation p → IsUpdate p q →
      ∀ (i : Fin n) (h₀ : 0 < i.val) (h₁ : i.val + 1 < n),
        edgeLength q i ≤
          (edgeLength p ⟨i.val - 1, by omega⟩ + edgeLength p ⟨i.val + 1, h₁⟩) / 2

def lengthNonincrease : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {p q : Fin (n + 1) → X}, G.Perturbation p → IsUpdate p q →
      polygonalLength q ≤ polygonalLength p

end Geo05.GridUpdateSpec
