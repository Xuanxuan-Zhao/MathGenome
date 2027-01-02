import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.MuDual
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.MuSemantics

namespace PC2D1.FND04.Mu

universe u

def Interface.dual := Formula.dual

theorem fv_dual (A : Formula) : A.dual.fv = A.fv := by
  induction A <;> simp [Formula.dual, Formula.fv, *]

variable (M : Modal.Model.{u})

/-- Complement takes the least fixed point to a postfixed set.
In reverse it takes the greatest fixed point to a prefixed set. -/
private theorem nu_eq_compl_mu (A B : Formula) (ρ τ : Env M) (x : Var)
    (h : ∀ S : Set M.W,
      den M B (update M τ x Sᶜ) = (den M A (update M ρ x S))ᶜ) :
    den M (.nu x B) τ = (den M (.mu x A) ρ)ᶜ := by
  apply Set.Subset.antisymm
  · have e := h (den M (.nu x B) τ)ᶜ
    rw [compl_compl, nu_fixed] at e
    have sub := mu_le M A ρ x (den M (.nu x B) τ)ᶜ (by
      exact fun _ ha hb => (e ▸ hb : _ ∈ (den M A (update M ρ x
        (den M (.nu x B) τ)ᶜ))ᶜ) ha)
    exact fun _ hb ha => sub ha hb
  · apply le_nu
    rw [h, mu_fixed]

theorem den_dual (A : Formula) (ρ τ : Env M)
    (h : ∀ x ∈ A.fv, τ x = (ρ x)ᶜ) : den M A.dual τ = (den M A ρ)ᶜ := by
  induction A generalizing ρ τ with
  | atom | negAtom | top | bot => simp [Formula.dual, den]
  | var x => exact h x (by simp [Formula.fv])
  | conj A B ha hb | disj A B ha hb =>
    rw [Formula.fv] at h
    have a := ha ρ τ fun z hz => h z (Finset.mem_union.mpr (.inl hz))
    have b := hb ρ τ fun z hz => h z (Finset.mem_union.mpr (.inr hz))
    simp [Formula.dual, den, a, b, Set.compl_inter]
  | box A ih | dia A ih =>
    ext w
    simp [Formula.dual, den, ih ρ τ h, box, dia]
  | mu x A ih | nu x A ih =>
    rw [Formula.fv] at h
    have step (S : Set M.W) :
        den M A.dual (update M τ x Sᶜ) = (den M A (update M ρ x S))ᶜ := by
      apply ih
      intro z hz
      by_cases e : z = x
      · simp [update, e]
      · simpa [update, e] using h z (Finset.mem_erase.mpr ⟨e, hz⟩)
    first
    | exact nu_eq_compl_mu M A A.dual ρ τ x step
    | have rev := nu_eq_compl_mu M A.dual A τ ρ x (by
        intro S
        have e := step Sᶜ
        rw [compl_compl] at e
        rw [e, compl_compl])
      rw [Formula.dual, rev, compl_compl]

end PC2D1.FND04.Mu
