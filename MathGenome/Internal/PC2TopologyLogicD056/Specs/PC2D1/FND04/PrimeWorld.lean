import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Intuitionistic
import Mathlib.Data.Set.Finite.Basic

namespace PC2D1.FND04.Intuitionistic.PrimeWorld
universe u
variable {P : Type u}

def SubformulaClosed (F : Set (Formula P)) : Prop :=
  ∀ A B : Formula P, A.conj B ∈ F ∨ A.disj B ∈ F ∨ A.imp B ∈ F → A ∈ F ∧ B ∈ F

def IsWorld (F w : Set (Formula P)) : Prop :=
  w ⊆ F ∧ ¬ Derives w .bot ∧
  (∀ A ∈ F, Derives w A → A ∈ w) ∧
  (∀ A B : Formula P, A.disj B ∈ w → A ∈ w ∨ B ∈ w)

def World (F : Set (Formula P)) := {w // IsWorld F w}

instance (F : Set (Formula P)) : PartialOrder (World F) :=
  inferInstanceAs (PartialOrder {w // IsWorld F w})

def valuation (F : Set (Formula P)) [Nonempty (World F)] : Valuation P (World F) where
  atoms p := {w | Formula.atom p ∈ w.val}
  upward _ _ _ h hm := h hm

namespace Expected
def extension : Prop := ∀ {P : Type u} {F S : Set (Formula P)} {E : Formula P},
  F.Finite → SubformulaClosed F → S ⊆ F → E ∈ F → ¬ Derives S E →
  ∃ w : World F, S ⊆ w.val ∧ ¬ Derives w.val E

def truth : Prop := ∀ {P : Type u} {F : Set (Formula P)} [Nonempty (World F)],
  F.Finite → SubformulaClosed F → ∀ A ∈ F, ∀ w : World F,
  w ∈ forcing (valuation F) A ↔ A ∈ w.val

def witness : Prop := ∀ {P : Type u} {F : Set (Formula P)} [Nonempty (World F)],
  F.Finite → SubformulaClosed F → ∀ A B : Formula P, A.imp B ∈ F →
  ∀ w : World F, A.imp B ∉ w.val →
  ∃ v : World F, w ≤ v ∧ v ∈ forcing (valuation F) A ∧ v ∉ forcing (valuation F) B
end Expected
end PC2D1.FND04.Intuitionistic.PrimeWorld
