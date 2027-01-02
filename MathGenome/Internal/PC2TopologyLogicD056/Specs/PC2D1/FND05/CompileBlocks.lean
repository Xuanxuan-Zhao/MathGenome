import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartialTrees
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RegisterMacros

namespace PC2D1.FND05.Blocks
open Register Register.Macros

/-- Execute pre, decrement r or exit on zero, execute post and increment i. -/
def cycleCode (pre : Program) (r : ℕ) (post : Program) (i : ℕ) : Program :=
  pre ++ [.dec r (pre.length+1) (pre.length+1+post.length+1)] ++
    relocate (pre.length+1) post ++ [.inc i 0]

def args : {m : ℕ} → (Fin m → Program) → (Fin m → ℕ) → Program → Program
  | 0, _, _, p => p
  | _+1, g, a, p => seq (g 0) (seq (args (Fin.tail g) (Fin.tail a) p) (clear (a 0)))

def drop (w : ℕ → ℕ) (k : ℕ) := fun i => w (k+i)

/-- Scratch slots are reused after each subroutine returns. -/
def compile : {n : ℕ} → PartialTree n → (Fin n → ℕ) → ℕ → (ℕ → ℕ) → Program
  | _, .zero, _, o, _ => clear o
  | _, .succ, x, o, w => seq (copy (x 0) o (w 0)) (load o 1)
  | _, .proj i, x, o, w => copy (x i) o (w 0)
  | _, @PartialTree.comp _ m f gs, x, o, w =>
    let a := fun i : Fin m => w i.val
    args (fun i => compile (gs i) x (a i) (drop w m)) a (compile f a o (drop w m))
  | n+1, .prec g h, x, o, w =>
    let stepCode := compile h (Fin.snoc (Fin.snoc (Fin.init x) (w 1)) o) (w 2) (drop w 3)
    seq (compile g (Fin.init x) o (drop w 3))
      (seq (copy (x (Fin.last n)) (w 0) (w 2))
        (seq (cycleCode [] (w 0) (seq stepCode (seq (clear o) (move (w 2) o))) (w 1))
          (clear (w 1))))
  | _, .mu g, x, o, w =>
    seq (clear o) (cycleCode (compile g (Fin.snoc x o) (w 0) (drop w 1)) (w 0) [] o)

def width (k : ℕ) := k * (k+3)
def fresh (xs : List ℕ) (o j : ℕ) := xs.foldr max o + 1 + j

def Fits {n} (x : Fin n → ℕ) (o : ℕ) (w : ℕ → ℕ) (k : ℕ) : Prop :=
  (∀ i, x i ≠ o) ∧ (∀ j < k, w j ≠ o ∧ ∀ i, x i ≠ w j) ∧
  ∀ i < k, ∀ j < k, i ≠ j → w i ≠ w j

def Infinite (p : Program) (s : Registers) := ∀ n, ∃ j t, Trace p 0 s j t n

namespace Spec
def CompileType := ∀ {n : ℕ}, PartialTree n → (Fin n → ℕ) → ℕ → (ℕ → ℕ) → Program
def correct : Prop := ∀ {n} (e : PartialTree n) (x : Fin n → ℕ) o w (s : Registers),
  Fits x o w (width e.code) → (∀ j < width e.code, s (w j) = 0) →
  (∀ t, Executes (compile e x o w) s t ↔
    ∃ v ∈ e.eval (fun i => s (x i)), t = s.update o v) ∧
  (¬ (e.eval (fun i => s (x i))).Dom → Infinite (compile e x o w) s)
def allocation : Prop :=
  Primrec width ∧ Primrec (fun z : List ℕ × ℕ × ℕ => fresh z.1 z.2.1 z.2.2) ∧
  ∀ {n} (e : PartialTree n) (x : Fin n → ℕ) o, (∀ i, x i ≠ o) →
    Fits x o (fresh (List.ofFn x) o) (width e.code)
end Spec
end PC2D1.FND05.Blocks
