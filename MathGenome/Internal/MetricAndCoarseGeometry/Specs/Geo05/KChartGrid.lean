import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KComparison

/-! The finite subdivision and midpoint equations in the endpoint chart construction. -/

open Set unitInterval

namespace Geo05.ChartGridSpec

universe u
variable {X : Type u} [MetricSpace X]

/-- The right neighbor in the triple starting at edge index `i`.
The other two vertices are `i.castSucc` and `i.succ`. -/
def right {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) : Fin (n + 1) :=
  ⟨i.val + 2, by omega⟩

/-- The halfway parameter of a normalized segment. -/
noncomputable def halfway : I := ⟨1 / 2, by constructor <;> norm_num⟩

/-- A point halfway along a joining geodesic segment. -/
def IsSegmentMidpoint (a b m : X) : Prop :=
  ∃ s : SegmentSpec.GeodesicSegment a b, s.val halfway = m

/-- The endpoint chart's subdivision data and its local comparison regions. -/
structure Grid (o : X) (δ : ℝ) (n : ℕ) where
  vertices : Fin (n + 1) → X
  radius_pos : 0 < δ
  order_ge_two : 2 ≤ n
  start : vertices 0 = o
  edge_lt : ∀ i : Fin n, dist (vertices i.castSucc) (vertices i.succ) < δ
  midpoint : ∀ (i : Fin n) (hi : i.val + 1 < n),
    IsSegmentMidpoint (vertices i.castSucc) (vertices (right i hi)) (vertices i.succ)
  region : ∀ i : Fin (n + 1), ∃ C : Set X,
    Metric.ball (vertices i) (6 * δ) ⊆ C ∧ SegmentSpec.GeodesicConvex C ∧
      ComparisonSpec.cat 0 C

variable {o : X} {δ : ℝ} {n : ℕ}

/-- A perturbed tuple keeps its start and stays in the closed coordinate balls. -/
def Grid.Perturbation (G : Grid o δ n) (p : Fin (n + 1) → X) : Prop :=
  p 0 = o ∧ ∀ i, dist (p i) (G.vertices i) ≤ δ

/-- A perturbed tuple with prescribed endpoint and geodesic midpoint at every interior vertex. -/
def Grid.MidpointEquations (G : Grid o δ n) (y : X) (p : Fin (n + 1) → X) : Prop :=
  G.Perturbation p ∧ p (Fin.last n) = y ∧
    ∀ (i : Fin n) (hi : i.val + 1 < n),
      IsSegmentMidpoint (p i.castSucc) (p (right i hi)) (p i.succ)

def rightType := ∀ {n : ℕ} (i : Fin n), i.val + 1 < n → Fin (n + 1)

def halfwayType : Type := I

def isSegmentMidpointType := ∀ {X : Type u} [MetricSpace X], X → X → X → Prop

def gridType := ∀ {X : Type u} [MetricSpace X], X → ℝ → ℕ → Type u

abbrev gridValue (o : X) (δ : ℝ) (n : ℕ) := Grid o δ n

def perturbationType :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ},
    Grid o δ n → (Fin (n + 1) → X) → Prop

def midpointEquationsType :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ},
    Grid o δ n → X → (Fin (n + 1) → X) → Prop

/-- Joining segments between points of a convex ambient-metric CAT(0) region
exist and are unique in the ambient space. -/
def uniqueSegmentInRegion : Prop :=
  ∀ {X : Type u} [MetricSpace X] {C : Set X} {a b : X},
    SegmentSpec.GeodesicConvex C → ComparisonSpec.cat 0 C → a ∈ C → b ∈ C →
      Nonempty (Unique (SegmentSpec.GeodesicSegment a b))

def perturbedNeighborsJoin : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {p : Fin (n + 1) → X}, G.Perturbation p →
    ∀ (i : Fin n) (hi : i.val + 1 < n),
      Nonempty (Unique (SegmentSpec.GeodesicSegment (p i.castSucc) (p (right i hi))))

def perturbedNeighborsMidpoint : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : X} {δ : ℝ} {n : ℕ}
    (G : Grid o δ n) {p : Fin (n + 1) → X}, G.Perturbation p →
    ∀ (i : Fin n) (hi : i.val + 1 < n),
      ∃! m : X, IsSegmentMidpoint (p i.castSucc) (p (right i hi)) m

end Geo05.ChartGridSpec
