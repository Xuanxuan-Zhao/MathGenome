import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max

noncomputable section

open Function

namespace Specs.YeChenExp.MGaps

abbrev orbitLogModulus_type := ℂ → ℕ → ℂ → ℝ

/-- The paper's (t_j(x)=-\log |f^j(x)|). -/
def orbitLogModulus : orbitLogModulus_type := fun c j x =>
  -Real.log ‖(Specs.YeChenExp.Exp.f c)^[j] x‖

abbrev priorLogMax_type := ℂ → ℕ → ℂ → ℝ

/-- The paper's (M_n(x)), with zero included in the maximum. -/
def priorLogMax : priorLogMax_type := fun c n x =>
  (insert 0 ((Finset.range n).image fun j => orbitLogModulus c j x)).max'
    (Finset.insert_nonempty _ _)

abbrev recordGap_type := ℂ → ℕ → ℂ → ℝ

/-- The paper's (L_n(x)=t_n(x)-M_n(x)), used at positive times. -/
def recordGap : recordGap_type := fun c n x =>
  orbitLogModulus c n x - priorLogMax c n x

abbrev cappedOrbitMin_type := ℂ → ℕ → ℂ → ℝ

/-- The minimum of one and the orbit moduli at times strictly before (n). -/
def cappedOrbitMin : cappedOrbitMin_type := fun c n x =>
  (insert 1 ((Finset.range n).image fun j => ‖(Specs.YeChenExp.Exp.f c)^[j] x‖)).min'
    (Finset.insert_nonempty _ _)

def recordGap_eq_log_ratio_type : Prop :=
  ∀ (c : ℂ) (n : ℕ) (x : ℂ), c ≠ 0 → x ≠ 0 → 1 ≤ n →
    recordGap c n x = Real.log (cappedOrbitMin c n x / ‖(Specs.YeChenExp.Exp.f c)^[n] x‖)

def recordGap_pos_iff_type : Prop :=
  ∀ (c : ℂ) (n : ℕ) (x : ℂ), c ≠ 0 → x ≠ 0 → 1 ≤ n →
    (0 < recordGap c n x ↔
      ‖(Specs.YeChenExp.Exp.f c)^[n] x‖ < 1 ∧
        ∀ j < n, ‖(Specs.YeChenExp.Exp.f c)^[n] x‖ < ‖(Specs.YeChenExp.Exp.f c)^[j] x‖)

end Specs.YeChenExp.MGaps
