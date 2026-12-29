import MathGenome.SingleVariableAnalysis.Sequences

open SingleVariableAnalysis

namespace FourVolumes.AN01

theorem realSupremumBounds (A : Set ℝ) (hne : A.Nonempty) (hb : BddAbove A) :
    IsLUB A (sSup A) ∧
    ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, sSup A - ε < a ∧ a ≤ sSup A :=
  ⟨real_supremum_isLUB A hne hb, real_supremum_approx A hne hb⟩

theorem realInfimumBounds (A : Set ℝ) (hne : A.Nonempty) (hb : BddBelow A) :
    IsGLB A (sInf A) ∧
    sInf A = -sSup ((fun x : ℝ => -x) '' A) ∧
    ∀ ε : ℝ, 0 < ε → ∃ a ∈ A, sInf A ≤ a ∧ a < sInf A + ε := by
  rw [← real_infimum_eq_csInf A hne hb]
  exact ⟨real_infimum_isGLB A hne hb, rfl, real_infimum_approx A hne hb⟩

end FourVolumes.AN01
