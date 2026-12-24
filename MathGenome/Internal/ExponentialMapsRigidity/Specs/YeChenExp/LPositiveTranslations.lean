import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L201

noncomputable section

open Filter Set

namespace Specs.YeChenExp.LPositiveTranslations

open Limits LReturns LComponentData Scales
open LAut (Aut toPlaneMap)

/-- In the nonelliptic chart, the two positive basis times give forward
returns at every positive integer combination. Their displacements are
dense on the real line and include arbitrarily small nonzero values. -/
def positive_translations_type : Prop :=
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
    ∀ (basis : Module.Basis (Fin 2) ℤ T) (p q : ℕ → ℕ),
      (basis 0 : SignedTime U) ∈ positiveReturnTimes c U r A →
      (basis 1 : SignedTime U) ∈ positiveReturnTimes c U r A →
      signedOfNat U p = (basis 0 : SignedTime U) →
      signedOfNat U q = (basis 1 : SignedTime U) →
      0 < β (basis 0) → β (basis 1) < 0 →
      Irrational (β (basis 0) / (-β (basis 1))) →
      let δ : ℕ → ℕ → ℝ := fun m n =>
        (m : ℝ) * β (basis 0) - (n : ℝ) * (-β (basis 1))
      (∀ m n : ℕ, 0 < m → 0 < n →
        let s : ℕ → ℕ := fun k => m * p k + n * q k
        ∃ H : Aut A, PositiveTime U s ∧ s ∈ effectiveTimes c U r ∧
          TendstoLocallyUniformlyOn (rescaledIterate c r s) (toPlaneMap H) (freeFilter U) A ∧
          EqOn (Q ∘ toPlaneMap H ∘ P) (fun z => z + (δ m n : ℂ) * Complex.I) S) ∧
      Dense {x : ℝ | ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x = δ m n} ∧
      (∀ ε : ℝ, 0 < ε → ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ 0 < δ m n ∧ δ m n < ε)

end Specs.YeChenExp.LPositiveTranslations
