import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D02_02
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Set MeasureTheory
namespace FourVolumes.EQ02
universe u

def compactPrimitiveType : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {a b s ρ : ℝ} {ξ : E} {f : ℝ → E → E} {m : ℝ → ℝ}
    (hs : s ∈ Icc a b),
    CaratheodoryOn (Icc a b) (Metric.closedBall ξ ρ) f →
    IntegrableOn m (Icc a b) volume →
    AEForAllStates (Icc a b) (Metric.closedBall ξ ρ) (fun t z => ‖f t z‖ ≤ m t) →
    (∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ m t) →
    (∫ t in Icc a b, m t) < ρ →
    let S : Set C(Icc a b, E) := {x | x ⟨s, hs⟩ = ξ ∧ ∀ t, x t ∈ Metric.closedBall ξ ρ}
    S.Nonempty ∧ IsClosed S ∧ Convex ℝ S ∧ Bornology.IsBounded S ∧
    ∃ T : S → S, Continuous T ∧
      (∀ x : S, ∀ t : Icc a b, (T x).val t =
        ξ + ∫ r in s..t.val, f r (if h : r ∈ Icc a b then x.val ⟨r, h⟩ else ξ)) ∧
      IsCompact (closure (range (fun x : S => (T x).val)))

end FourVolumes.EQ02
