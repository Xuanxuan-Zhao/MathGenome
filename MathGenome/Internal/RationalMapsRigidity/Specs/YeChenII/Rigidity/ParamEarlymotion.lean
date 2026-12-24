import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClNeutral
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace YeChenII.ParamEarlymotionSpec

open Set Filter
open scoped Topology
open DiskSpec (S sphericalDist)
open DynSpec (juliaSet)
open ClBallSpec (ParameterBall)
open ClParamdefsSpec (ParameterSpace IsHolomorphicMotion)

/-- Lemma 18.5. The Hausdorff distance uses the spherical length metric,
expressed by its pointwise distances. The parameter limit is taken in the ball. -/
def parameterBall_earlyMotion_type : Prop :=
  ∀ {d : ℕ} (B : ParameterBall d),
    (∀ (t : B.ball) (m : ℕ), 1 ≤ m → ∀ z : S,
      RatdefsSpec.ratIterate (B.rat t) m z = z →
      ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate (B.rat t) m) z‖ ≠ 1) ∧
    ∀ t₀ : B.ball,
      let J := juliaSet (B.rat t₀)
      (∃ (h : ParameterSpace (2 * d + 1) → J → S)
          (hf : MapsTo (B.rat t₀).val J J),
        IsHolomorphicMotion B.center B.radius t₀.val J h ∧
        Continuous (fun p : B.ball × J => h p.1.val p.2) ∧
        ∀ t : B.ball,
          range (h t.val) = juliaSet (B.rat t) ∧
          ∀ x : J, (B.rat t).val (h t.val x) =
            h t.val ⟨(B.rat t₀).val x.val, hf x.property⟩) ∧
      ∀ (m : MetricSpace S), (∀ x y : S, @dist S m.toDist x y = sphericalDist x y) →
        Tendsto (fun t : B.ball =>
          @Metric.hausdorffDist S m.toPseudoMetricSpace (juliaSet (B.rat t)) J)
          (𝓝 t₀) (𝓝 0)

end YeChenII.ParamEarlymotionSpec
