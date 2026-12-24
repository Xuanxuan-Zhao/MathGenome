import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LSeparateTimes
import Mathlib.Algebra.Module.ZLattice.Basic

noncomputable section

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.LBoundedTimeRank

open Limits LReturns LComponentData
open LAut (toPlaneMap)

/-- The real-valued germ of the ratio of two signed times. -/
def timeRatio {U : FreeUltrafilter} (t u : SignedTime U) : Germ (freeFilter U) ℝ :=
  Germ.map₂ (fun x y : ℤ => (x : ℝ) / (y : ℝ)) t u

/-- The return times whose absolute values are bounded by a fixed multiple of `u`. -/
def boundedReturnTimes {U : FreeUltrafilter} (T : AddSubgroup (SignedTime U))
    (u : SignedTime U) : Set T :=
  {t | ∃ k : ℕ, -(k • u) ≤ (t : SignedTime U) ∧ (t : SignedTime U) ≤ k • u}

/-- In a nonelliptic translation chart, the times of order at most `u`
embed in the real time and displacement plane. Their image is discrete,
locally finite in bounded rectangles, and free of integer rank at most two. -/
def bounded_time_rank_type : Prop :=
  ∀ {c μ U r d a}, LComponentData c μ U r d a →
    let A := returnComponent c U r d a
    ∀ (T : AddSubgroup (SignedTime U)),
      (T : Set (SignedTime U)) = signedReturnTimes c U r A →
    ∀ (S : Set ℂ) (P Q : ℂ → ℂ) (β : T →+ ℝ),
      (S = {z : ℂ | 0 < z.re ∧ z.re < Real.pi} ∨ S = {z : ℂ | 0 < z.re}) →
      D12Complex.BiholomorphicPair S A P Q →
      Function.Injective β →
      (∀ t : T, EqOn (Q ∘ toPlaneMap (returnAutomorphism c U r A t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) S) →
    ∀ u : T, (u : SignedTime U) ∈ positiveReturnTimes c U r A →
      ∃ B : AddSubgroup T, (B : Set T) = boundedReturnTimes T u ∧
        ∃ e : B →+ (ℝ × ℝ), Function.Injective e ∧
          (∀ t : B, (timeRatio ((t : T) : SignedTime U) u).Tendsto (𝓝 (e t).1) ∧
            (e t).2 = β t) ∧
          let L := e.range.toIntSubmodule
          (∀ x₀ x₁ y₀ y₁ : ℝ,
            ((L : Set (ℝ × ℝ)) ∩ (Icc x₀ x₁ ×ˢ Icc y₀ y₁)).Finite) ∧
          DiscreteTopology L ∧ Module.Finite ℤ L ∧ Module.Free ℤ L ∧
            Module.finrank ℤ L ≤ 2

end Specs.YeChenExp.LBoundedTimeRank
