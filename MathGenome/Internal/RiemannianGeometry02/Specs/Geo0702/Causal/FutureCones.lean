import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Conventions

set_option autoImplicit false

namespace Specs.Geo0702.Causal.FutureCones

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
  _root_.SmoothManifolds.MapData
open _root_.P202.MetricData (RiemannianMetric tangentNorm tangentStructure)
open Specs.Geo0702.Causal.Conventions
open Set

universe u

/-- D02.03. The closed future cones satisfy the reverse Cauchy–Schwarz
inequality and admit local time coordinates with a uniform positive slope
relative to any auxiliary Riemannian metric. The future timelike components
admit a global smooth section. -/
def FutureConesType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S},
  ∀ (o : TimeOrientation g),
    (∀ p : M,
      0 ∈ o.closedFuture p ∧ Convex ℝ (o.closedFuture p) ∧
      ∀ x y : TangentSpace S p, x ∈ o.closedFuture p → y ∈ o.closedFuture p →
        (Real.sqrt (-g.toPseudoMetric.form p x x) *
          Real.sqrt (-g.toPseudoMetric.form p y y) ≤ -g.toPseudoMetric.form p x y) ∧
        (x ≠ 0 → y ≠ 0 →
          (-g.toPseudoMetric.form p x y =
            Real.sqrt (-g.toPseudoMetric.form p x x) *
              Real.sqrt (-g.toPseudoMetric.form p y y) ↔
            ∃ r : ℝ, 0 < r ∧ y = r • x))) ∧
    (letI := (tangentStructure S).topology
     ∃ X : (p : M) → TangentSpace S p,
       IsSmoothMap S (tangentStructure S).manifold (fun p => (⟨p, X p⟩ : TotalSpace S)) ∧
       ∀ p, X p ∈ o.future p) ∧
    (∀ (h : RiemannianMetric S) (p : M),
      ∃ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val),
        p ∈ e.source ∧ IsCompact (closure e.source) ∧
        ∃ b > (0 : ℝ), ∀ q (hq : q ∈ e.source) (v : TangentSpace S q),
          v ∈ o.closedFuture q →
            b * tangentNorm h q v ≤
              (tangentStructure S).fiberCoordinates.equiv e he q hq v
                ⟨0, lt_of_lt_of_le (by decide : 0 < 2) g.dimension⟩)

end Specs.Geo0702.Causal.FutureCones
