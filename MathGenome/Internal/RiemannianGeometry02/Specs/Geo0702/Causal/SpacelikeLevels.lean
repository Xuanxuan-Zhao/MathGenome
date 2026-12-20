import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.GlobalHyperbolicity
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TimeFunctions
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

set_option autoImplicit false

namespace Specs.Geo0702.Causal.SpacelikeLevels

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
open _root_.SmoothManifolds.MapClassData
open _root_.Geo0701.PseudoMetricData.Specs (gradient differential)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions

universe u

/-- A temporal function with Cauchy range has embedded spacelike Cauchy levels
with the inherited topology and the tangent spaces given by its differential. -/
def SpacelikeCauchyLevels : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X →
    ∀ (T : GlobalSmooth S), IsTemporalFunction X T → HasCauchyRange X T.val →
    ∀ s : ℝ, (Nonempty M → (T.val ⁻¹' {s}).Nonempty) ∧
      IsCauchySlice X (T.val ⁻¹' {s}) ∧
      ∃ R : SmoothManifold (n - 1) .euclidean (T.val ⁻¹' {s}),
        ∃ hι : IsSmoothEmbedding R S Subtype.val,
          ∀ p : T.val ⁻¹' {s},
            let K := _root_.SmoothManifolds.differential R S Subtype.val hι.1 p
            Function.Injective K ∧
              LinearMap.range K = LinearMap.ker (differential T p.val) ∧
              (∀ v : TangentSpace S p.val,
                v ∈ LinearMap.ker (differential T p.val) ↔
                  X.metric.toPseudoMetric.form p.val
                    (gradient X.metric.toPseudoMetric T p.val) v = 0) ∧
              ∀ v : TangentSpace R p, v ≠ 0 →
                0 < X.metric.toPseudoMetric.form p.val (K v) (K v)

end Specs.Geo0702.Causal.SpacelikeLevels
