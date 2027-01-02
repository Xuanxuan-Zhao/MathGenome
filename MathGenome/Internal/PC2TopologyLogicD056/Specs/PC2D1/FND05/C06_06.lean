import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.EffectiveSyntax

namespace PC2D1.FND05.Presburger

/-- Flattened sums. The empty sum is zero, token zero is one,
and token i+1 is variable i. Addition concatenates sums. -/
def sum (ρ : ℕ → ℕ) (t : List ℕ) :=
  (t.map fun i => (Nat.casesOn i 1 ρ : ℕ)).sum

/-- First-order syntax in the complete basis ≤, NAND, ∃.
Equality is the conjunction of the two comparisons. Binders use
de Bruijn indices, with the newest variable at index zero. -/
inductive Expr where
  | le (s t : List ℕ)
  | nand (p q : Expr)
  | ex (p : Expr)

def Expr.holds : Expr → (ℕ → ℕ) → Prop
  | .le s t, ρ => sum ρ s ≤ sum ρ t
  | .nand p q, ρ => ¬ (p.holds ρ ∧ q.holds ρ)
  | .ex p, ρ => ∃ x : ℕ, p.holds (fun i => Nat.casesOn i x ρ)

def Expr.arity : Expr → ℕ
  | .le s t => (s ++ t).foldr max 0
  | .nand p q => max p.arity q.arity
  | .ex p => p.arity.pred

def Expr.code : Expr → ℕ
  | .le s t => EffectiveSyntax.node 0 (Encodable.encode s) (Encodable.encode t)
  | .nand p q => EffectiveSyntax.node 1 p.code q.code
  | .ex p => EffectiveSyntax.node 2 p.code 0

def Decision : Prop :=
  ∃ d : ℕ → Bool, Computable d ∧ ∀ n, d n = true ↔
    ∃ p : Expr, p.code = n ∧ p.arity = 0 ∧ p.holds (fun _ => 0)

def Periodicity : Prop :=
  ∀ (p : Expr) (ρ : ℕ → ℕ), ∃ N M : ℕ, 0 < M ∧ ∀ x ≥ N,
    p.holds (fun i => Nat.casesOn i x ρ) ↔ p.holds (fun i => Nat.casesOn i (x+M) ρ)

end PC2D1.FND05.Presburger
