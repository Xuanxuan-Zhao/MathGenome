import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C02_06
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.QuotientSeminorm
import Mathlib.Tactic.Ring

namespace JointAnalysis.AN07.C02_06
open C02_06Spec QuotientSeminorm

variable {K : Type*} [RCLike K]

private theorem attained (s : Seminorm K (K × K)) (x y a : K) (r : ℝ)
    (hit : s (x + a, y + a) = r)
    (lower : ∀ b : K, r ≤ s (x + b, y + b)) :
    quotient (diagonal K) s ((diagonal K).mkQ (x,y)) = r := by
  rw [representative]
  apply IsLeast.csInf_eq
  refine ⟨⟨(a,a), rfl, hit⟩, ?_⟩
  rintro _ ⟨⟨b,c⟩, h, rfl⟩
  change b = c at h
  subst c
  exact lower b

theorem diagonalExample (x y : K) :
    quotient (diagonal K) (p K) ((diagonal K).mkQ (x,y)) = 0 ∧
    quotient (diagonal K) (q K) ((diagonal K).mkQ (x,y)) = 0 ∧
    quotient (diagonal K) (p K ⊔ q K) ((diagonal K).mkQ (x,y)) = ‖x - y‖ / 2 := by
  refine ⟨attained _ x y (-x) _ ?_ (fun b => norm_nonneg (x + b)),
    attained _ x y (-y) _ ?_ (fun b => norm_nonneg (y + b)),
    attained _ x y (-(x + y) / 2) _ ?_ ?_⟩
  · change ‖x + -x‖ = 0
    simp
  · change ‖y + -y‖ = 0
    simp
  · change max ‖x + -(x + y) / 2‖ ‖y + -(x + y) / 2‖ = _
    rw [show x + -(x + y) / 2 = (x - y) / 2 by ring,
        show y + -(x + y) / 2 = -((x - y) / 2) by ring,
        norm_neg, max_self, norm_div, RCLike.norm_two]
  · intro b
    change ‖x - y‖ / 2 ≤ max ‖x + b‖ ‖y + b‖
    apply (div_le_iff₀ zero_lt_two).mpr
    rw [mul_two, ← add_sub_add_right_eq_sub x y b]
    exact (norm_sub_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))

end JointAnalysis.AN07.C02_06
