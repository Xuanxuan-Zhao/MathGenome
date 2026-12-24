import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LBoundedTimeRank

noncomputable section

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.LAllTimesRank

open Limits LReturns LComponentData LBoundedTimeRank
open LAut (toPlaneMap)

/-- In a nonelliptic chart, one positive return time bounds the whole signed
return group up to constant multiples. The time and displacement map at
that scale identifies the group with a full lattice in the plane. -/
def all_times_rank_type : Prop :=
  ∀ {c μ U r d a}, LComponentData c μ U r d a →
    let A := returnComponent c U r d a
    ∀ (T : AddSubgroup (SignedTime U)),
      (T : Set (SignedTime U)) = signedReturnTimes c U r A →
    ∀ (S : Set ℂ) (P Q : ℂ → ℂ) (β : T →+ ℝ),
      (S = {z : ℂ | 0 < z.re ∧ z.re < Real.pi} ∨ S = {z : ℂ | 0 < z.re}) →
      D12Complex.BiholomorphicPair S A P Q →
      Function.Injective β →
      ¬ DiscreteTopology (Set.range β) →
      (∀ t : T, EqOn (Q ∘ toPlaneMap (returnAutomorphism c U r A t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) S) →
      ∃ u : T, (u : SignedTime U) ∈ positiveReturnTimes c U r A ∧
        boundedReturnTimes T u = Set.univ ∧
        ∃ e : T →+ (ℝ × ℝ), Function.Injective e ∧
          (∀ t : T, (timeRatio (t : SignedTime U) u).Tendsto (𝓝 (e t).1) ∧
            (e t).2 = β t) ∧
          let L := e.range.toIntSubmodule
          DiscreteTopology L ∧ Module.Finite ℤ L ∧ Module.Free ℤ L ∧
            Module.finrank ℤ L = 2 ∧ Submodule.span ℝ (L : Set (ℝ × ℝ)) = ⊤

end Specs.YeChenExp.LAllTimesRank
