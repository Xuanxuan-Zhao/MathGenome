import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_JoinProgram
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace JointGeometry.JoinProgram

/-- A point of the projective plane over a field. -/
abbrev Point := JoinProgramSpec.Point

/-- A projective line represented by its two-dimensional subspace. -/
abbrev Line := JoinProgramSpec.Line

/-- A point is incident with a line when its subspace is contained in the line. -/
abbrev Incident := @JoinProgramSpec.Incident

@[inherit_doc JoinProgramSpec.Frame]
abbrev Frame := JoinProgramSpec.Frame

@[inherit_doc JoinProgramSpec.Program]
abbrev Program := JoinProgramSpec.Program

namespace Program

abbrev done := @JoinProgramSpec.Program.done
abbrev join := @JoinProgramSpec.Program.join
abbrev meet := @JoinProgramSpec.Program.meet

end Program

@[inherit_doc JoinProgramSpec.Runs]
abbrev Runs := @JoinProgramSpec.Runs

@[inherit_doc JoinProgramSpec.Executes]
abbrev Executes := @JoinProgramSpec.Executes

open Module

variable {F : Type*} [Field F]

private theorem finrank_lt_sup_of_ne {A B : Submodule F (Fin 3 → F)}
    (h : A ≠ B) (hr : finrank F A = finrank F B) :
    finrank F A < finrank F (A ⊔ B : Submodule F (Fin 3 → F)) := by
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne le_sup_left ?_
  intro e
  have hBA : B ≤ A := e.symm ▸ le_sup_right
  exact h (Submodule.eq_of_le_of_finrank_eq hBA hr.symm).symm

/-- The join of two distinct points is represented by the sum of their subspaces. -/
theorem join_existsUnique (P Q : Point F) (hne : P ≠ Q) :
    ∃! L : Line F, Incident P L ∧ Incident Q L := by
  have hP := P.finrank_submodule
  have hQ := Q.finrank_submodule
  have hlt := finrank_lt_sup_of_ne (Projectivization.submodule_injective.ne hne) (hP.trans hQ.symm)
  have hle := Submodule.finrank_add_le_finrank_add_finrank P.submodule Q.submodule
  have hsum : finrank F (P.submodule ⊔ Q.submodule : Submodule F (Fin 3 → F)) = 2 := by
    omega
  refine ⟨⟨P.submodule ⊔ Q.submodule, hsum⟩, ?_, ?_⟩
  · change P.submodule ≤ P.submodule ⊔ Q.submodule ∧ Q.submodule ≤ P.submodule ⊔ Q.submodule
    exact ⟨le_sup_left, le_sup_right⟩
  · intro L hL
    have hr : finrank F L.val = 2 := L.property
    exact Subtype.ext (Submodule.eq_of_le_of_finrank_eq (sup_le hL.1 hL.2) (hsum.trans hr.symm)).symm

/-- The meet of two distinct lines is represented by their intersection subspace. -/
theorem meet_existsUnique (L M : Line F) (hne : L ≠ M) :
    ∃! P : Point F, Incident P L ∧ Incident P M := by
  have hL : finrank F L.val = 2 := L.property
  have hM : finrank F M.val = 2 := M.property
  have hlt := finrank_lt_sup_of_ne (Subtype.val_injective.ne hne) (hL.trans hM.symm)
  have hle := (L.val ⊔ M.val).finrank_le
  have hambient : finrank F (Fin 3 → F) = 3 := by simp
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq L.val M.val
  have hinter : finrank F (L.val ⊓ M.val : Submodule F (Fin 3 → F)) = 1 := by
    omega
  let P := Projectivization.mk'' (L.val ⊓ M.val) hinter
  have hP : P.submodule = L.val ⊓ M.val := Projectivization.submodule_mk'' _ _
  refine ⟨P, ?_, ?_⟩
  · change P.submodule ≤ L.val ∧ P.submodule ≤ M.val
    rw [hP]
    exact ⟨inf_le_left, inf_le_right⟩
  · intro Q hQ
    apply Projectivization.submodule_injective
    rw [hP]
    exact Submodule.eq_of_le_of_finrank_eq (le_inf hQ.1 hQ.2) (Q.finrank_submodule.trans hinter.symm)

/-- A successful execution has a unique assignment of the final registers,
which retain all the intermediate results. -/
theorem runs_unique {p l p' l' : Nat} (program : Program p l p' l')
    (points : Fin p → Point F) (lines : Fin l → Line F)
    {points₁ points₂ : Fin p' → Point F} {lines₁ lines₂ : Fin l' → Line F}
    (h₁ : Runs program points lines points₁ lines₁)
    (h₂ : Runs program points lines points₂ lines₂) :
    points₁ = points₂ ∧ lines₁ = lines₂ := by
  induction program with
  | done =>
    exact ⟨h₁.1.symm.trans h₂.1, h₁.2.symm.trans h₂.2⟩
  | join i j rest ih =>
    obtain ⟨hne, L₁, hP₁, hQ₁, hr₁⟩ := h₁
    obtain ⟨_, L₂, hP₂, hQ₂, hr₂⟩ := h₂
    obtain ⟨L, _, hL⟩ := join_existsUnique (points i) (points j) hne
    have h : L₁ = L₂ := (hL L₁ ⟨hP₁, hQ₁⟩).trans (hL L₂ ⟨hP₂, hQ₂⟩).symm
    subst L₂
    exact ih points (Fin.snoc lines L₁) hr₁ hr₂
  | meet i j rest ih =>
    obtain ⟨hne, P₁, hL₁, hM₁, hr₁⟩ := h₁
    obtain ⟨_, P₂, hL₂, hM₂, hr₂⟩ := h₂
    obtain ⟨P, _, hP⟩ := meet_existsUnique (lines i) (lines j) hne
    have h : P₁ = P₂ := (hP P₁ ⟨hL₁, hM₁⟩).trans (hP P₂ ⟨hL₂, hM₂⟩).symm
    subst P₂
    exact ih (Fin.snoc points P₁) lines hr₁ hr₂

end JointGeometry.JoinProgram
