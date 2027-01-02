import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.D04_11
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MuSemantics
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.Mu

namespace PC2D1.FND04.Mu
universe u

theorem positiveBinders : Expected.positiveBinders.{u} :=
  ⟨den_local, den_mono, body_mono, mu_fixed, nu_fixed, mu_le, le_nu⟩

variable (M : Modal.Model.{u})

/-- Redirect the bound name to the fresh variable. Every other relevant
replacement is insensitive to the new variable's value. -/
private theorem substBody (A : Formula) (x : Var) (σ : Var → Formula) (ρ : Env M)
    (ih : ∀ (τ : Var → Formula) (η : Env M),
      den M (A.substMany τ) η = den M A (fun z => den M (τ z) η))
    (S : Set M.W) :
    den M (A.substMany fun z => if z = x then .var (A.fresh σ) else σ z)
      (update M ρ (A.fresh σ) S) =
    den M A (update M (fun z => den M (σ z) ρ) x S) := by
  rw [ih]
  apply den_local
  intro z hz
  by_cases e : z = x
  · simp [e, den, update]
  · simp only [ite_eq_right e, update]
    apply den_local
    intro w hw
    exact ite_eq_right (fun (eq : w = A.fresh σ) => A.fresh_not_mem σ hz (eq ▸ hw))

theorem den_substMany (A : Formula) (σ : Var → Formula) (ρ : Env M) :
    den M (A.substMany σ) ρ = den M A (fun z => den M (σ z) ρ) := by
  induction A generalizing σ ρ with
  | mu x A ih | nu x A ih =>
    simp only [Formula.substMany, den, substBody M A x σ ρ ih]
  | conj A B ha hb | disj A B ha hb =>
    simp only [Formula.substMany, den, ha, hb]
  | box A ih | dia A ih => simp only [Formula.substMany, den, ih]
  | _ => rfl

theorem den_subst (A : Formula) (x : Var) (B : Formula) (ρ : Env M) :
    den M (A.subst x B) ρ = den M A (update M ρ x (den M B ρ)) := by
  rw [Formula.subst, den_substMany]
  apply congrArg (den M A)
  funext z
  by_cases e : z = x <;> simp [e, update, den]

theorem mu_unfold (A : Formula) (x : Var) (ρ : Env M) :
    den M (.mu x A) ρ = den M (A.subst x (.mu x A)) ρ := by
  rw [den_subst, mu_fixed]

theorem nu_unfold (A : Formula) (x : Var) (ρ : Env M) :
    den M (.nu x A) ρ = den M (A.subst x (.nu x A)) ρ := by
  rw [den_subst, nu_fixed]

end PC2D1.FND04.Mu
