import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D02_04
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.OmegaCut
import Mathlib.SetTheory.Ordinal.Principal

namespace PC2D1.FND04.D02_04
open OmegaCalc OmegaStructural OmegaCut Ordinal
open scoped Classical
universe u

private theorem power_lt {β α : Ordinal.{u}} (h : β < α) : ω ^ β < ω ^ α :=
  (opow_lt_opow_iff_right one_lt_omega0).2 h

theorem lowerRank {P : Option Progression} {r : Nat} {α : Ordinal.{u}} {Γ : Sequent}
    (D : Deriv P (r + 1) α Γ) : Deriv P r (ω ^ α) Γ := by
  induction D with
  | initial h => exact .initial h
  | conj h c bs lt _ ih =>
    exact .conj h c (fun i => ω ^ bs i) (fun i => power_lt (lt i)) ih
  | disj h c j lt _ ih => exact .disj h c j (power_lt lt) ih
  | prog useP hn h bs lt _ ih =>
    exact .prog useP hn h (fun m => ω ^ bs m) (fun m => power_lt (lt m)) ih
  | @cut α Γ β γ a low l k _ _ pos neg =>
    have hl := power_lt l
    have hk := power_lt k
    rcases (Nat.lt_succ_iff.mp low).lt_or_eq with small | eq
    · exact .cut a small hl hk pos neg
    -- Reduction adds heights in the order dictated by the oriented side.
    rcases orient a with o | o
    · exact weaken (reduceCut o eq pos neg) (Finset.Subset.refl _)
        (isPrincipal_add_omega0_opow α hk hl).le le_rfl (fun _ e => e)
    · have pos' : Deriv P r (ω ^ β) (insert (dual (dual a)) Γ) := by
        rw [dual_dual]
        exact pos
      exact weaken (reduceCut o ((rank_dual a).trans eq) neg pos') (Finset.Subset.refl _)
        (isPrincipal_add_omega0_opow α hl hk).le le_rfl (fun _ e => e)

theorem eliminate {P : Option Progression} {r : Nat} {α : Ordinal.{u}} {Γ : Sequent}
    (D : Deriv P r α Γ) : Deriv P 0 ((fun a : Ordinal.{u} => ω ^ a)^[r] α) Γ := by
  induction r generalizing α with
  | zero => exact D
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih (lowerRank D)

theorem bound_lt_epsilon (r : Nat) {α : Ordinal.{u}} (h : α < ε₀) :
    (fun a : Ordinal.{u} => ω ^ a)^[r] α < ε₀ := by
  induction r generalizing α with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply]
    exact ih ((power_lt h).trans_eq (omega0_opow_epsilon 0))

end PC2D1.FND04.D02_04
