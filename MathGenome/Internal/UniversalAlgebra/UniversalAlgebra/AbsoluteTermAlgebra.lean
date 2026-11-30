import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.TermSyntax

universe s x

namespace UniversalAlgebra

/-- The absolute term algebra, with operations given by grafting at a new root. -/
def Term.algebra (S : Signature.{s}) (X : Type x) : Algebra S (Term S X) where
  op := Term.app

variable {S : Signature.{s}} {X : Type x}

/-- The canonical map sending each variable to its leaf. -/
def Term.variable (v : X) : Term S X := Term.var v

theorem Term.variable_injective : Function.Injective (Term.variable (S := S) (X := X)) := by
  intro a b h
  exact Term.var.inj h

/-- A term exists exactly when there is a variable or a nullary symbol. -/
theorem Term.nonempty_iff : Nonempty (Term S X) ↔ Nonempty X ∨ ∃ σ : S.Symbol, S.arity σ = 0 := by
  constructor
  · rintro ⟨t⟩
    induction t with
    | var v => exact Or.inl ⟨v⟩
    | app σ children ih =>
      by_cases h : S.arity σ = 0
      · exact Or.inr ⟨σ, h⟩
      · exact ih ⟨0, Nat.pos_of_ne_zero h⟩
  · intro h
    rcases h with hX | hσ
    · obtain ⟨v⟩ := hX
      exact ⟨Term.variable v⟩
    · obtain ⟨σ, h⟩ := hσ
      exact ⟨Term.app σ (fun i => Fin.elim0 (Fin.cast h i))⟩

end UniversalAlgebra
