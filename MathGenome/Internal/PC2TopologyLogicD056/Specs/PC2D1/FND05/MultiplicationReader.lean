import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.NonstandardSeparator
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PowerFactors

namespace PC2D1.FND05.MultiplicationReader
open FND04 Arithmetic HilbertSyntax PABase PARecordExist NonstandardSeparator Enumeration

/-- Internal record starting at one and doubling at each step up to slot 0.
Slot 1 holds the last value. -/
def doubling : F :=
  let rd := readAt (v 2) (v 3)
  .ex 2 (.ex 3 (.conj (rd zero (succ zero)) (.conj
    (.all 4 (.imp (Arithmetic.lt (v 4) (v 0))
      (.ex 5 (Formula.conj (rd (v 4) (v 5))
        (rd (succ (v 4)) (mul (v 5) PowerFactors.two))))))
    (rd (v 0) (v 1)))))

variable [(lang []).Structure ℕ]

def times (x y : ℕ) : ℕ :=
  (mul (v 0) (v 1)).realize (fun i => if i = 0 then x else y)

def repeatMul (x n : ℕ) : ℕ := Nat.rec (num 1) (fun _ a => times a x) n

def hit (c m y r : ℕ) : Prop :=
  r < m ∧ times (repeatMul y m) (repeatMul (num 2) r) = c

def expected : Prop :=
  ∀ [s : (lang []).Structure ℕ], Hilbert.Models PA ℕ → Computable₂ times →
    ∀ u : ℕ, ∃ c : ℕ, doubling.toFOL.Realize (fun i => if i = 0 then u else c) ∧
    ∀ m : ℕ → ℕ, Computable m → (∀ n, 0 < m n) →
      (∃ f : ℕ → ℕ × ℕ, Computable f ∧ ∀ n, hit c (m n) (f n).1 (f n).2) ∧
      (∀ n y r, hit c (m n) y r → (test u (num (m n)) ↔ r = 0)) ∧
      DecidableSet {n | test u (num (m n))}
end PC2D1.FND05.MultiplicationReader
