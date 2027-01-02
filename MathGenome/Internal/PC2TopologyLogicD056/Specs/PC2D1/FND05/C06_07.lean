import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SyntaxCodes

namespace PC2D1.FND05.ImplicitTruth
open FND04 FND04.Arithmetic FND04.HilbertSyntax FND04.SyntaxCodes

def truth (k : ℕ) : Prop :=
  ∃ a : Sentence (lang []), form a.val = k ∧ TrueInNat a.val (fun _ => 0)

@[instance_reducible] def expansion (P : ℕ → Prop) : (lang [1]).Structure ℕ :=
  standardExpansion [1] (fun r xs => P (xs ⟨0, by
    have e := r.property
    have h : r.val = 0 := @Subsingleton.elim (Fin 1) inferInstance _ _
    rw [h] at e
    exact e ▸ Nat.zero_lt_one⟩))

def holds (P : ℕ → Prop) (ρ : ℕ → ℕ) (a : Fm [1]) : Prop :=
  letI := expansion P
  a.toFOL.Realize ρ

def Expected.result : Prop :=
  (∃ s : Sentence (lang [1]), ∀ P : ℕ → Prop, (∀ ρ, holds P ρ s.val) ↔ P = truth) ∧
  ¬ ∃ (a : Fm []) (v : ℕ) (ρ : ℕ → ℕ), ∀ n,
    TrueInNat a (Function.update ρ v n) ↔ truth n

end PC2D1.FND05.ImplicitTruth
