import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.WholeSlabs
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.TemporalOrder
import Mathlib.Topology.Algebra.InfiniteSum.Real

set_option autoImplicit false

namespace Specs.Geo0702.Causal.TemporalSum

open SmoothManifolds.AtlasData (SmoothManifold)
open SmoothManifolds.TangentData (GlobalSmooth)
open Specs.Geo0702.Causal.Conventions Specs.Geo0702.Causal.GlobalHyperbolicity
open Specs.Geo0702.Causal.TimeFunctions
open Set Filter
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- The steps have constant ends and a strictly temporal inner slab at each integer. -/
def IsWholeSlabFamily (X : Spacetime S) (t : M → ℝ) (s : ℤ → GlobalSmooth S) : Prop :=
  ∀ k : ℤ, IsSlabStep X t ((k : ℝ) - 2) ((k : ℝ) + 2)
    {p | (k : ℝ) - 1 ≤ t p ∧ t p ≤ (k : ℝ) + 1} (s k)

/-- The finite local sum defines a Cauchy temporal scalar. The end filters
are on the parameter interval itself, so finite or open parameter ends are allowed. -/
def TemporalSumConstruction : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S) (t : M → ℝ), IsCauchyTimeFunction X t →
    ∀ (s : ℤ → GlobalSmooth S), IsWholeSlabFamily X t s → ∀ p₀ : M,
    ∃ T : GlobalSmooth S,
      (∀ p, T.val p = ∑' k : ℤ, ((s k).val p - (s k).val p₀)) ∧
      (∀ p : M, ∃ F : Finset ℤ, ∀ᶠ q in 𝓝 p, ∀ k ∉ F, (s k).val q = (s k).val p₀) ∧
      (∀ p : M, ∃ k : ℤ, (k : ℝ) - 1 ≤ t p ∧ t p ≤ (k : ℝ) + 1 ∧
        Geo0701.PseudoMetricData.Specs.gradient X.metric.toPseudoMetric (s k) p ∈
          X.timeOrientation.past p) ∧
      IsCauchyTemporalFunction X T ∧
      (∀ (c : ℝ → M) (I : Set ℝ), IsInextendibleFutureCausal X c I →
        Tendsto (fun r : I => T.val (c r)) atTop atTop ∧
        Tendsto (fun r : I => T.val (c r)) atBot atBot) ∧
      (∀ (c : ℝ → M) (a b : ℝ), IsFutureCausalOn X.timeOrientation c a b →
        (∃ r ∈ Icc a b, ∃ r' ∈ Icc a b, c r ≠ c r') → T.val (c a) < T.val (c b))

/-- With the whole-slab existence theorem the construction applies to
every continuous Cauchy time on the given globally hyperbolic spacetime. -/
def ExistsCauchyTemporalOfCauchyTime : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (X : Spacetime S), GloballyHyperbolic X → ∀ t : M → ℝ, IsCauchyTimeFunction X t →
    ∃ T : GlobalSmooth S, IsCauchyTemporalFunction X T

end Specs.Geo0702.Causal.TemporalSum
