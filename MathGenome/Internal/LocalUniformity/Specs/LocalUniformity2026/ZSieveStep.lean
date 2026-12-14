import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZSieveNorm

namespace LocalUniformity.Eisenstein.SieveStepSpec

open SieveNormSpec

/-- One improvement step for the quadratic sieve norm. The induction bound
holds on all dyadic lengths, and the improved bound applies when the row
length is at least the column length. Both losses use `D = 2*M*N`. -/
def improvementStatement : Prop :=
  ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer)), ValidExclusions moduli S →
    ∀ β : ℝ, 1 < β → β ≤ 2 →
      EpsilonBound
        (fun X : Set.Ici (1 : ℝ) × Set.Ici (1 : ℝ) => 2 * X.1.val * X.2.val)
        (fun X => sieveBoundValue S X.1.val X.2.val)
        (fun X => X.1.val + X.2.val ^ β) →
      EpsilonBound
        (fun X : { X : Set.Ici (1 : ℝ) × Set.Ici (1 : ℝ) // X.2.val ≤ X.1.val } =>
          2 * X.val.1.val * X.val.2.val)
        (fun X => sieveBoundValue S X.val.1.val X.val.2.val)
        (fun X => X.val.1.val + X.val.2.val ^ (2 * β - 1) * X.val.1.val ^ (1 - β))

end LocalUniformity.Eisenstein.SieveStepSpec
