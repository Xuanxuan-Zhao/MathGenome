import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MCompactSetup

open Filter Function

namespace Specs.YeChenExp.M122

open MCompactSetup Limits

/-- Translation limits at separated returns (Lemma 12.2). The translation vector
may be zero. The affine-limit predicate includes the full marked orbit segment. -/
def separatedTranslation_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (n : ℕ → ℕ),
    (∀ᶠ k in freeFilter ultra, 0 < n k) →
    EventuallyBoundedBy (freeFilter ultra) (fun k => ‖(d.g^[n k]) d.x - d.x‖)
      (scale s) →
    (∃ c₁ : ℝ, 0 < c₁ ∧ ∀ᶠ k in freeFilter ultra,
      ∀ j : ℕ, 1 ≤ j → j < n k → c₁ * scale s k ≤ ‖(d.g^[j]) d.x - d.x‖) →
    ∃ b : ℂ, HasAffineLimit d s (fun k => (n k : ℤ)) 1 b

end Specs.YeChenExp.M122
