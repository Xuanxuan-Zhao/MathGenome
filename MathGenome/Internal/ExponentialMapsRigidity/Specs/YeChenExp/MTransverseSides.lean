import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MTransverseCurve

open Filter Set
open scoped Topology

noncomputable section

namespace Specs.YeChenExp.MTransverseSides

open MCompactSetup MTransverseCurve Limits JordanSides

/-- In the setting of the two independent positive translation returns,
the transverse Jordan loop has one signed return strictly on each side.
Its bounded side meets the invariant compact set. -/
def transverse_sides_type : Prop :=
  ∀ {c : ℂ} {μ : ℂ → ℂ} {ultra : FreeUltrafilter}
    (d : CompactData c μ) (s : Rescaling ultra) (p q : ℕ → ℤ) (a b : ℂ),
    (∀ᶠ n in freeFilter ultra, 0 < p n ∧ 0 < q n) →
    HasAffineLimit d s p 1 a → HasAffineLimit d s q 1 b →
    LinearIndependent ℝ ![a, b] →
    let P := fun n => max (p n) (q n)
    ∀ ε > (0 : ℝ), ∀ᶠ n in freeFilter ultra,
      ∃ (γ : RegularJordanLoop) (inside outside : Set ℂ),
        IsJordanSides γ inside outside ∧ SimplyConnectedSpace inside ∧
        (inside ∩ d.K).Nonempty ∧
        let forward := signedIterate (Exp.f c) d.g (P n)
        let backward := signedIterate (Exp.f c) d.g (-P n)
        ContinuousOn forward γ.trace ∧ InjOn forward γ.trace ∧
        ContinuousOn backward γ.trace ∧ InjOn backward γ.trace ∧
        ((forward '' γ.trace ⊆ inside ∧ backward '' γ.trace ⊆ outside) ∨
         (backward '' γ.trace ⊆ inside ∧ forward '' γ.trace ⊆ outside)) ∧
        ∀ x ∈ γ.trace, ∀ k ∈ intermediateTimes (P n) ∪ intermediateTimes (-P n),
          signedIterate (Exp.f c) d.g k x ∈ stepDomain d ∧
          Metric.infDist (signedIterate (Exp.f c) d.g k x) d.K < ε

end Specs.YeChenExp.MTransverseSides
