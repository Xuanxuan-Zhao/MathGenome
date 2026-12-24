import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MAffineTimes

open Filter Function

namespace Specs.YeChenExp.MSeparatedAffine

open MCompactSetup Limits

/-- A positive return separated from all earlier positive times at the
rescaling scale has a nondegenerate affine limit. Its slope is a sign. -/
def separatedAffine_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ → ℕ),
    (∀ᶠ k in freeFilter ultra, 0 < n k) →
    EventuallyBoundedBy (freeFilter ultra) (fun k => ‖(d.g^[n k]) d.x - d.x‖)
      (scale s) →
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ k in freeFilter ultra,
      ∀ j : ℕ, 1 ≤ j → j < n k → c₁ * scale s k ≤ ‖(d.g^[j]) d.x - d.x‖) →
    ∃ a b : ℂ, (a = 1 ∨ a = -1) ∧ HasAffineLimit d s (fun k => (n k : ℤ)) a b

end Specs.YeChenExp.MSeparatedAffine
