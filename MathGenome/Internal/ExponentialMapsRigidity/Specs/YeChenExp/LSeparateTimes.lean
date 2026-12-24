import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LGroupCharts

noncomputable section

namespace Specs.YeChenExp.LSeparateTimes

open Set Limits Scales LReturns LComponentData
open LAut (Aut toPlaneMap)

/-- In a nonelliptic translation chart, displacements of distinct signed
returns in the interval `[-u,u]` are uniformly separated, for each positive
effective time `u`. The endpoints are interpreted in the ultrafilter germ order. -/
def return_displacements_separated_type : Prop :=
  ∀ {c μ U r d a}, LComponentData c μ U r d a →
    let A := returnComponent c U r d a
    ∀ (T : AddSubgroup (SignedTime U)),
      (T : Set (SignedTime U)) = signedReturnTimes c U r A →
    ∀ (S : Set ℂ) (P Q : ℂ → ℂ) (β : T →+ ℝ),
      (S = {z : ℂ | 0 < z.re ∧ z.re < Real.pi} ∨ S = {z : ℂ | 0 < z.re}) →
      D12Complex.BiholomorphicPair S A P Q →
      (∀ t : T, EqOn (Q ∘ toPlaneMap (returnAutomorphism c U r A t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) S) →
      ∀ u : ℕ → ℕ, PositiveTime U u → u ∈ effectiveTimes c U r →
        ∃ η : ℝ, 0 < η ∧
          ∀ s t : T, s ≠ t →
            -signedOfNat U u ≤ (s : SignedTime U) → (s : SignedTime U) ≤ signedOfNat U u →
            -signedOfNat U u ≤ (t : SignedTime U) → (t : SignedTime U) ≤ signedOfNat U u →
            η ≤ |β s - β t|

end Specs.YeChenExp.LSeparateTimes
