import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LReturns
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime

noncomputable section

namespace Specs.YeChenExp.LTimeGroup

open Limits Scales LReturns
open LAut (Aut)

variable {c : ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter} {r : ℕ → ℝ}
  {A : Set ℂ} {s t : SignedTime U} {H K : Aut A}

/-- Positive effective returns add, with either order of composition. -/
def positiveReturnLimit_add_type : Prop :=
  ∀ {c μ U r A s t H K}, MRegime.MRegime c μ → IsScale U r → IsOpen A →
    PositiveReturnLimit c U r A s H → PositiveReturnLimit c U r A t K →
    PositiveReturnLimit c U r A (s + t) (H * K) ∧
      PositiveReturnLimit c U r A (s + t) (K * H)

/-- The positive difference realizes the later limit composed with the inverse of the earlier one. -/
def positiveReturnLimit_sub_type : Prop :=
  ∀ {c U r A s t H K}, IsScale U r → IsOpen A → s < t →
    PositiveReturnLimit c U r A s H → PositiveReturnLimit c U r A t K →
    PositiveReturnLimit c U r A (t - s) (K * H⁻¹)

/-- No positive effective time realizes the identity on the fixed domain. -/
def positiveReturnLimit_ne_one_type : Prop :=
  ∀ {c μ U r A t H}, MRegime.MRegime c μ → IsScale U r → IsOpen A → A.Nonempty →
    PositiveReturnLimit c U r A t H → H ≠ 1

/-- Signed return times form an additive group, and their action is an isomorphism
onto the generated automorphism group. -/
def signedReturnTimes_group_type : Prop :=
  ∀ {c μ U r A}, MRegime.MRegime c μ → IsScale U r → IsOpen A → A.Nonempty →
    (∃ T : AddSubgroup (SignedTime U), (T : Set (SignedTime U)) = signedReturnTimes c U r A ∧
      ∃ e : Multiplicative T ≃* returnGroup c U r A,
        ∀ t : T, (e (Multiplicative.ofAdd t) : Aut A) = returnAutomorphism c U r A t) ∧
    (∀ H K : returnGroup c U r A, H * K = K * H) ∧
    (∀ H : Aut A, H ∈ returnGroup c U r A → H ≠ 1 →
      ∃ t, PositiveReturnLimit c U r A t H ∨ PositiveReturnLimit c U r A t H⁻¹)

end Specs.YeChenExp.LTimeGroup
