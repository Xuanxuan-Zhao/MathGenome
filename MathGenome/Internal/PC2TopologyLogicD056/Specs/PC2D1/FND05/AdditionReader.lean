import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.NonstandardSeparator

namespace PC2D1.FND05.AdditionReader
open FND04 Arithmetic PABase NonstandardSeparator Enumeration

def plus [(lang []).Structure ℕ] (x y : ℕ) : ℕ :=
  (add (v 0) (v 1)).realize (fun i => if i = 0 then x else y)

def copies (op : ℕ → ℕ → ℕ) (z x k : ℕ) : ℕ :=
  Nat.rec z (fun _ acc => op acc x) k

/-- The code enumerates a quotient name and a standard remainder. -/
def hit (op : ℕ → ℕ → ℕ) (z oneName u d c : ℕ) : Prop :=
  (Nat.unpair c).2 < d ∧
  u = op (copies op z (Nat.unpair c).1 d) (copies op z oneName (Nat.unpair c).2)

def Spec.reader : Prop :=
  ∀ [_s : (lang []).Structure ℕ], Hilbert.Models PA ℕ → Computable₂ plus →
    ∀ (u : ℕ) (m : ℕ → ℕ), Computable m → (∀ n, 0 < m n) →
    (∃ f : ℕ → ℕ, Computable f ∧ ∀ n,
      hit plus (num 0) (num 1) u (m n) (f n) ∧
      (∀ c < f n, ¬ hit plus (num 0) (num 1) u (m n) c) ∧
      ((Nat.unpair (f n)).2 = 0 ↔ test u (num (m n)))) ∧
    DecidableSet {n | test u (num (m n))}

end PC2D1.FND05.AdditionReader
