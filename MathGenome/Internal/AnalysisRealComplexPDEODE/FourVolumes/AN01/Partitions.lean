import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Partitions

namespace FourVolumes.AN01
open SingleVariableAnalysis

/-- Strict endpoint lists shared by Riemann and Stieltjes sums. -/
abbrev Partition := Riemann.Partition

variable {a b : ℝ}

noncomputable abbrev nodes (P : Partition a b) := Riemann.points P

abbrev cell (P : Partition a b) (i : Fin P.n) :=
  Set.Icc (P.point i.castSucc) (P.point i.succ)

abbrev width (P : Partition a b) (i : Fin P.n) :=
  P.point i.succ - P.point i.castSucc

abbrev Tagging (P : Partition a b) := ∀ i : Fin P.n, {x : ℝ // x ∈ cell P i}

noncomputable abbrev mesh (P : Partition a b) := Riemann.mesh P

/-- Every node of Q occurs in P. -/
abbrev Refines (P Q : Partition a b) : Prop := nodes Q ⊆ nodes P

theorem singleton (x : ℝ) (P : Partition x x) : P.n = 0 ∧ mesh P = 0 := by
  have h := Riemann.n_eq_zero_of_degenerate x P
  exact ⟨h, Riemann.mesh_eq_zero_of_n_eq_zero P h⟩

theorem maximumWidth (P : Partition a b) :
    (∀ i, width P i ≤ mesh P) ∧
    (P.n ≠ 0 → ∃ i, mesh P = width P i) ∧
    (P.n = 0 → mesh P = 0) :=
  ⟨Riemann.cellLength_le_mesh P, (Riemann.mesh_maximum P).2.2,
    Riemann.mesh_eq_zero_of_n_eq_zero P⟩

end FourVolumes.AN01
