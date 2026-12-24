import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LComponentData
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LTimeGroup

noncomputable section

namespace Specs.YeChenExp.LGroupCharts

open Set
open Limits LReturns LComponentData
open LAut (Aut toPlaneMap)

/-- The signed return group acts in one disk chart by rotations, or in a
right half-plane or a strip of width π by vertical translations. In the
translation cases the signed times embed additively into the real
displacements, with nondiscrete image. -/
def return_group_charts_type : Prop :=
  ∀ {c μ U r d a}, LComponentData c μ U r d a →
    let A := returnComponent c U r d a
    let G := returnGroup c U r A
    ∃ T : AddSubgroup (SignedTime U), (T : Set (SignedTime U)) = signedReturnTimes c U r A ∧
      ∃ e : Multiplicative T ≃* G,
        (∀ t : T, (e (Multiplicative.ofAdd t) : Aut A) = returnAutomorphism c U r A t) ∧
        ((∃ P Q : ℂ → ℂ, D12Complex.BiholomorphicPair Base.unitDisk A P Q ∧
          ∀ H : G, ∃ u : ℂ, ‖u‖ = 1 ∧
            EqOn (Q ∘ toPlaneMap (H : Aut A) ∘ P) (fun z => u * z) Base.unitDisk) ∨
        (∃ (S : Set ℂ) (P Q : ℂ → ℂ) (β : T →+ ℝ),
          (S = {z : ℂ | 0 < z.re ∧ z.re < Real.pi} ∨ S = {z : ℂ | 0 < z.re}) ∧
          D12Complex.BiholomorphicPair S A P Q ∧ Function.Injective β ∧
          ¬ DiscreteTopology (Set.range β) ∧
          ∀ t : T, EqOn (Q ∘ toPlaneMap (returnAutomorphism c U r A t) ∘ P)
            (fun z => z + (β t : ℂ) * Complex.I) S))

end Specs.YeChenExp.LGroupCharts
