import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaStructural

namespace PC2D1.FND04.OmegaBasic
open OmegaCalc
open scoped Classical
universe u

def XFree : {d : Nat} → Form d → Prop
  | _, .eq .. => True
  | _, .pred .. => False
  | _, .bin _ a b => XFree a ∧ XFree b
  | _, .quant _ a => XFree a

/-- External arithmetic truth on closed normal forms, with X interpreted as empty. -/
def Holds : Closed → Prop
  | .eq s a b => (s = true ↔ a = b)
  | .pred s _ => s = false
  | .bin true a b => Holds a ∧ Holds b
  | .bin false a b => Holds a ∨ Holds b
  | .quant true a => ∀ n, Holds (inst a n)
  | .quant false a => ∃ n, Holds (inst a n)
termination_by a => rank a
decreasing_by
  all_goals
    have aux : ∀ {d e} (σ : Fin d → Term e) (b : Form d), rank (subForm σ b) = rank b := by
      intro d e σ b
      induction b generalizing e <;> simp_all only [rank, subForm]
    simp only [inst, aux, rank]
    omega

namespace Expected
def arithmetic : Prop := ∀ (A : Closed), XFree A → Holds A →
    Deriv.{u} none 0 (rank A : Ordinal) {A}

def identity : Prop := ∀ (Γ : Sequent) (A : Closed),
    Deriv.{u} none 0 ((2 * rank A : Nat) : Ordinal) (insert A (insert (dual A) Γ))

def pack : Prop := ∀ {P r} {α : Ordinal.{u}} {Γ : Sequent} {A B : Closed},
    Deriv P r α (insert A (insert B Γ)) →
    Deriv P r (α + 2) (insert (.bin false A B) Γ)

/-- Remove any finite list of separate components of a disjunction. -/
def packFamily : Prop := ∀ {P r} {α : Ordinal.{u}} {Γ : Sequent} {C I f},
    Components false C I f → ∀ (l : List I),
    Deriv P r α ((l.map f).toFinset ∪ Γ) →
    Deriv P r (α + l.length) (insert C Γ)
end Expected
end PC2D1.FND04.OmegaBasic
