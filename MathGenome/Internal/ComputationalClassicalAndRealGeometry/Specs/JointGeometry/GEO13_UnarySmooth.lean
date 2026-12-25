import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Basic

namespace Specs.JointGeometry.GEO13_UnarySmooth

open Set GEO13_OMin

universe v w

open Filter Polynomial

/-- Equip the real field with the real-closed-field instance used by expansions. -/
instance realIsRealClosed : IsRealClosed ℝ := by
  apply IsRealClosed.of_linearOrderedField
  · intro x hx
    exact ⟨Real.sqrt x, (Real.mul_self_sqrt hx).symm⟩
  · intro p hp
    let q := p.comp (-X)
    have hdeg : 0 < p.degree := natDegree_pos_iff_degree_pos.mp hp.pos
    have hdegq : 0 < q.degree := by
      apply natDegree_pos_iff_degree_pos.mp
      simpa [q, natDegree_comp] using hp.pos
    have hl : q.leadingCoeff = -p.leadingCoeff := by
      rw [show q = p.comp (-X) from rfl, leadingCoeff_comp (by simp)]
      simp [hp.neg_one_pow]
    have hroot (a b : ℝ) (hab : 0 ∈ uIcc (p.eval a) (p.eval b)) : ∃ x, p.IsRoot x := by
      obtain ⟨x, _, hx⟩ := intermediate_value_uIcc p.continuous.continuousOn hab
      exact ⟨x, hx⟩
    rcases le_total 0 p.leadingCoeff with hc | hc
    · have ht := p.tendsto_atTop_of_leadingCoeff_nonneg hdeg hc
      have hb := q.tendsto_atBot_of_leadingCoeff_nonpos hdegq (hl.symm ▸ neg_nonpos.mpr hc)
      obtain ⟨a, ha⟩ := (ht.eventually (eventually_ge_atTop 0)).exists
      obtain ⟨b, hb⟩ := (hb.eventually (eventually_le_atBot 0)).exists
      change q.eval b ≤ 0 at hb
      simp [q, eval_comp] at hb
      exact hroot (-b) a (Icc_subset_uIcc ⟨hb, ha⟩)
    · have ht := p.tendsto_atBot_of_leadingCoeff_nonpos hdeg hc
      have hb := q.tendsto_atTop_of_leadingCoeff_nonneg hdegq (hl.symm ▸ neg_nonneg.mpr hc)
      obtain ⟨a, ha⟩ := (ht.eventually (eventually_le_atBot 0)).exists
      obtain ⟨b, hb⟩ := (hb.eventually (eventually_ge_atTop 0)).exists
      change 0 ≤ q.eval b at hb
      simp [q, eval_comp] at hb
      exact hroot a (-b) (Icc_subset_uIcc ⟨ha, hb⟩)

/-- A definable real-valued function on an interval is continuously differentiable
on the open set left after removing finitely many points, with definable derivative. -/
def unarySmoothStatement : Prop :=
  ∀ (E : Expansion.{0,v,w} ℝ), IsOMinimal E →
    ∀ {s : Set ℝ} {f : ℝ → ℝ}, OrdConnected s →
      Definable E {z : Fin 2 → ℝ | z 0 ∈ s ∧ f (z 0) = z 1} →
      ∃ cuts : Finset ℝ, (cuts : Set ℝ) ⊆ s ∧
        IsOpen (s \ (cuts : Set ℝ)) ∧
        ContDiffOn ℝ 1 f (s \ (cuts : Set ℝ)) ∧
        Definable E {z : Fin 2 → ℝ | z 0 ∈ s \ (cuts : Set ℝ) ∧ deriv f (z 0) = z 1}

end Specs.JointGeometry.GEO13_UnarySmooth
