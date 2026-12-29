import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U144.Rulings
import MathGenome.Internal.MultivariableAnalysis.D04.C14.ChartIndependentTangentSpaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

open Set Real
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C10.RuledAreas.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C14.ChartIndependentTangentSpaces.Model

namespace NotesR057.D04.U144

theorem coneRulings : Specs.NotesR057.D04.U144.coneRulingsType := by
  intro R H hR hH M x γ v A
  have curves : ∀ s ∈ ({0, π, π/2} : Set ℝ),
      γ s 0 = x ∧ ContDiffOn ℝ 1 (γ s) (Ico 0 1) ∧ MapsTo (γ s) (Ico 0 1) M ∧
      HasDerivWithinAt (γ s) (v s) (Ici 0) 0 ∧ v s ∈ oneSidedVelocities M x := by
    intro s hs
    have angle : s ∈ Icc 0 (2 * π) := by
      rcases hs with rfl | rfl | h
      · exact ⟨le_rfl, by positivity⟩
      · exact ⟨pi_pos.le, by linarith [pi_pos]⟩
      · have : s = π/2 := h
        rw [this]
        exact ⟨by positivity, by linarith [pi_pos]⟩
    have line : γ s = fun u : ℝ => x + u • v s := by
      ext u i
      fin_cases i <;> simp [γ, cone, x, v] <;> ring
    have start : γ s 0 = x := by simp [line]
    have smooth : ContDiffOn ℝ 1 (γ s) (Ico 0 1) := by
      rw [line]
      exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn
    have maps : MapsTo (γ s) (Ico 0 1) M := by
      intro u hu
      refine ⟨WithLp.toLp 2 ![s, 1-u], ⟨angle, ?_⟩, rfl⟩
      change 1-u ∈ Icc (0 : ℝ) 1
      exact ⟨sub_nonneg.mpr hu.2.le, sub_le_self _ hu.1⟩
    have deriv : HasDerivWithinAt (γ s) (v s) (Ici 0) 0 := by
      rw [line]
      apply HasDerivAt.hasDerivWithinAt
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (v s)).const_add x)
    exact ⟨start, smooth, maps, deriv, γ s, 1, one_pos, start, smooth, maps, deriv⟩
  have pos : 0 < 2 * R^2 * H := by positivity
  have det : |A.det| = 2 * R^2 * H := by
    have eq : A.det = 2 * R^2 * H := by
      simp [A, Matrix.det_fin_three, v]
      ring
    rw [eq, abs_of_pos pos]
  let S : Set (E 3) := {v 0, v π, v (π/2)}
  have span : Submodule.span ℝ S = ⊤ := by
    let P := Submodule.span ℝ S
    have a : v 0 ∈ P := Submodule.subset_span (by simp [S])
    have b : v π ∈ P := Submodule.subset_span (by simp [S])
    have c : v (π/2) ∈ P := Submodule.subset_span (by simp [S])
    apply top_unique
    intro w _
    have eq : w = (w 0 / (2*R)) • (v 0 - v π) +
        (w 1 / R) • v (π/2) - ((w 2 / H + w 1 / R) / 2) • (v 0 + v π) := by
      ext i
      fin_cases i <;> simp [v] <;> field_simp <;> ring
    rw [eq]
    exact P.sub_mem (P.add_mem (P.smul_mem _ (P.sub_mem a b)) (P.smul_mem _ c))
      (P.smul_mem _ (P.add_mem a b))
  have plane : ∀ P : Submodule ℝ (E 3), Module.finrank ℝ P = 2 →
      ¬ oneSidedVelocities M x ⊆ P := by
    intro P dim sub
    have inc : S ⊆ oneSidedVelocities M x := by
      rintro w (rfl | rfl | hw)
      · exact (curves 0 (by simp)).2.2.2.2
      · exact (curves π (by simp)).2.2.2.2
      · rw [show w = v (π/2) from hw]
        exact (curves (π/2) (by simp)).2.2.2.2
    have le : Submodule.span ℝ S ≤ P := Submodule.span_le.mpr (inc.trans sub)
    rw [span] at le
    rw [top_unique le, finrank_top, finrank_euclideanSpace_fin] at dim
    contradiction
  have charts : ∀ c : EmbeddedChart 1 2 3 M, ∀ u ∈ c.source, c.toFun u ≠ x := by
    intro c u hu he
    have reg : ManifoldRegularity 1 := ⟨le_rfl, by simp⟩
    apply plane _ (D04.derivative_rank _ (D04.EmbeddedChart.differential_injective c reg hu))
    rw [← he]
    exact D04.oneSidedVelocities_subset_chart c reg (by decide) hu
  refine ⟨curves, det, pos, span, plane, charts, ?_⟩
  intro manifold
  obtain ⟨start, _, maps, _⟩ := curves 0 (by simp)
  have hx : x ∈ M := start ▸ maps (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl, one_pos⟩)
  obtain ⟨c, u, hu, he⟩ := manifold.2.2 x hx
  exact charts c u hu.1 he

end NotesR057.D04.U144
