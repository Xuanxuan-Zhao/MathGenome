import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Beta
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C02_01

namespace PC2D1.FND04.Beta
open PC2D1.FND04.Binding

structure Substitution where
  keys : List Nat
  value : Nat → Lam
  outside : ∀ x, x ∉ keys → value x = .var x

def Substitution.assignment (σ : Substitution) : Assignment Unit LamLabel where
  keys := σ.keys.map (fun x => ((), x))
  value x := (σ.value x.2).raw
  sorted _ := Subsingleton.elim _ _
  outside := by
    rintro ⟨_, x⟩ h
    rw [σ.outside x (by intro hx; exact h (List.mem_map.mpr ⟨x,hx,rfl⟩))]
    rfl

def simultaneous (m : Lam) (σ : Substitution) : Lam :=
  decode (m.raw.subst σ.assignment)

namespace DevelopmentExpected
def substitution : Prop := ∀ {m n : Lam} (σ τ : Substitution), Parallel m n →
  (∀ x, m.raw.pointers.FV ((), x) → Parallel (σ.value x) (τ.value x)) →
  Parallel (simultaneous m σ) (simultaneous n τ)

def triangle : Prop := ∀ {m n : Lam}, Parallel m n → Parallel n (develop m)

def diamond : Prop := ∀ {m n p : Lam}, Parallel m n → Parallel m p →
  ∃ q, Parallel n q ∧ Parallel p q

def coincidence : Prop := ∀ {m n : Lam}, ParallelMany m n ↔ Many m n
end DevelopmentExpected
end PC2D1.FND04.Beta
