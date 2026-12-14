import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GradientLevel
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RealProductExists
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.FlowIsometry

set_option autoImplicit false

namespace Specs.Geo0701.LevelIsometry

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.MapClassData
  SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData
  P202.CompletenessData P202.ScalarData P202.CompleteExponentialData
open Specs.Geo0701.ParallelFlow

universe u

/-- The parallel gradient identifies its actual zero level times the real line
with the ambient manifold, preserving both the metric tensor and length distance. -/
def level_isometryType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (b : GlobalSmooth S),
    IsLeviCivita g C → LengthMetricComplete g → 2 ≤ n →
    (∃ p, b.val p = 0) →
    (∀ p, tangentNorm g p ((gradient g b).val p) = 1) →
    (∀ Y : Field S, C.cov Y (gradient g b) = 0) →
    let N := b.val ⁻¹' ({0} : Set ℝ)
    ∃ (R : SmoothManifold (n - 1) .euclidean N)
      (hι : IsSmoothEmbedding R S Subtype.val) (k : RiemannianMetric R)
      (P : SmoothManifold (1 + (n - 1)) .euclidean (ℝ × N)) (h : RiemannianMetric P)
      (Φ : CurveFamily M) (E : (ℝ × N) ≃ M),
      1 + (n - 1) = n ∧
      (∀ (p : N) (v w : TangentSpace R p),
        pairing k p v w = pairing g p.val
          (SmoothManifolds.differential R S Subtype.val hι.1 p v)
          (SmoothManifolds.differential R S Subtype.val hι.1 p w)) ∧
      Geo0701Specs.RealProduct.realProductValue R k P h ∧
      IsGlobalGradientFlow S g C b Φ ∧
      (∀ p : ℝ × N, E p = Φ.curve p.2.val p.1) ∧
      (∀ x : M, (E.symm x).1 = b.val x ∧ (E.symm x).2.val = Φ.curve x (-b.val x)) ∧
      ∃ hf : IsSmoothMap P S E,
        IsSmoothMap S P E.symm ∧
        IsMetricPreserving h g E (fun p => SmoothManifolds.differential P S E hf p) ∧
        ∀ p q, lengthDistance g (E p) (E q) = lengthDistance h p q

end Specs.Geo0701.LevelIsometry
