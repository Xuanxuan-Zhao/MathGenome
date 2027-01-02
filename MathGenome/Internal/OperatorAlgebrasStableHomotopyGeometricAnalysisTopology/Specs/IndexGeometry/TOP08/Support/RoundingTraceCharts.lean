import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result2_3

open scoped Topology
open Set Topology JointTopology.HandleData SmoothManifolds.ModelData SmoothManifolds.BoundaryData
namespace IndexGeometry.TOP08.TraceCharts
open Geometry Surgery

def atPoint {X : Type} [TopologicalSpace X] (n : ℕ) (P : Plots X) (B : Set X)
    (a : X) : Prop :=
  ∃ e : ModelChart (n+1) .halfSpace X,
    ((∀ x ∈ e.source, x ∈ B ↔ (e x).val ∈ modelFace (n+1) .halfSpace) ∧
      ∀ {d : ℕ} (s : Set (Euclidean d)) (f : s → X) (x : s), f x ∈ e.source →
        (P s f x ↔ ContinuousAt f x ∧ ambient id s (fun y => (e (f y)).val) x)) ∧
    a ∈ e.source

def coverType : Prop :=
  ∀ {M : Space} {p q : ℕ} (A : Datum M p q) (G : Germs A),
  (∀ z, 0 < z.2.val → G.radial z ∉ range A.a) →
  (∀ z, G.radial z ∈ M.model.interior M) →
  IsClosedEmbedding (cylinder A) → IsClosedEmbedding (block A) →
  IsClosedEmbedding (outgoingMap A) →
  (∀ x y, cylinder A x = block A y ↔
    ∃ z : Foot p q, x = (A.a z,1) ∧ y = (edge z.1,z.2)) →
  IsClosed (exterior A) →
  (∀ r : ℝ, 0 < r → r < G.width →
    ∃ j : RingFace p q × {u : Plane // |u.1| < r ∧ |u.2| < r ∧ (0 ≤ u.2 ∨ u.1 ≤ 0)} → Trace A,
      IsOpenEmbedding j ∧ ∀ x, corner A G x.1 x.2.val (j x)) →
  (∀ z u b c, corner A G z u b → corner A G z u c → b = c) →
  (∀ z w (u v : Plane) b, (|u.1| < G.width ∧ |u.2| < G.width) →
    (|v.1| < G.width ∧ |v.2| < G.width) →
    corner A G z u b → corner A G w v b → z = w ∧ u = v) →
  (∀ z (u : Plane) b, (|u.1| < G.width ∧ |u.2| < G.width) → corner A G z u b →
    (b ∈ range (outgoingMap A) ↔ u.1 - u.2 = |u.1 + u.2|)) →
  (∀ z, matchesAt (ambient (fun w : Foot p q => (w.1.val,w.2.val)))
    (charts M.presentation) A.a z) →
  (∀ {d : ℕ} (s : Set (Euclidean d)) (f : s → M × unitInterval) (x : s),
    ((f x).2 = 1 → (f x).1 ∉ range A.a) →
    tracePlots A G s (cylinder A ∘ f) x →
    pair (charts M.presentation) (ambient Subtype.val) s f x ∨
    ∃ top, sector (charts G.B.presentation) (1/2) (min G.product.width 1)
      (sideCorner A G top) s (cylinder A ∘ f) x) →
  ∀ a : Trace A, atPoint M.dim (tracePlots A G)
    (range (incoming A) ∪ range (outgoingMap A) ∪
      cylinder A '' {z | z.1 ∈ M.model.boundary M}) a

end IndexGeometry.TOP08.TraceCharts
