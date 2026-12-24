import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LAllTimesRank
import Mathlib.NumberTheory.Real.Irrational

noncomputable section

open Filter Set
open scoped Topology

namespace Specs.YeChenExp.L201

open Limits LReturns LComponentData
open Scales (effectiveTimes)
open LAut (toPlaneMap)

/-- Lemma 20.1. Positive representatives of a return-time basis have
comparable sizes and opposite, incommensurable displacements. Their sum
gives the scale of all nonnegative effective times. -/
def return_time_basis_type : Prop :=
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
      ∃ (basis : Module.Basis (Fin 2) ℤ T) (p q : ℕ → ℕ),
        (basis 0 : SignedTime U) ∈ positiveReturnTimes c U r A ∧
        (basis 1 : SignedTime U) ∈ positiveReturnTimes c U r A ∧
        signedOfNat U p = (basis 0 : SignedTime U) ∧
        signedOfNat U q = (basis 1 : SignedTime U) ∧
        0 < β (basis 0) ∧ β (basis 1) < 0 ∧
        Irrational (β (basis 0) / (-β (basis 1))) ∧
        Asymp (freeFilter U) (fun n => (p n : ℝ)) (fun n => (q n : ℝ)) ∧
        let total : ℕ → ℕ := fun n => p n + q n
        let g : ℕ → ℕ := fun n => Nat.gcd (p n) (q n)
        Tendsto (fun n => total n / g n) (freeFilter U) atTop ∧
        (∀ j : ℕ → ℕ, j ∈ effectiveTimes c U r ↔
          Asymptotics.IsBigO (freeFilter U) (fun n => (j n : ℝ)) (fun n => (total n : ℝ))) ∧
        Asymptotics.IsLittleO (freeFilter U) (fun n => (total n : ℝ)) (fun n => (d n : ℝ))

end Specs.YeChenExp.L201
