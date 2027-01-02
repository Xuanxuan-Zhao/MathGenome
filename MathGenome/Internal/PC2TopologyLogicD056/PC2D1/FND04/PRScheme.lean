import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.PRScheme

namespace PC2D1.FND04.PRScheme

/-- The numerical function denoted by a finite scheme. -/
abbrev denote {n : Nat} (s : PRScheme n) : (Fin n → Nat) → Nat := eval s

variable {n m : Nat}

@[simp] theorem eval_zero_eq (x : Fin n → Nat) : eval zero x = 0 := rfl

@[simp] theorem eval_succ_eq (x : Fin 1 → Nat) : eval succ x = x 0 + 1 := rfl

@[simp] theorem eval_proj_eq (i : Fin n) (x : Fin n → Nat) :
    eval (proj i) x = x i := rfl

@[simp] theorem eval_comp_eq (f : PRScheme m) (gs : Fin m → PRScheme n)
    (x : Fin n → Nat) : eval (comp f gs) x = eval f (fun i => eval (gs i) x) := rfl

@[simp] theorem eval_prec_zero (g : PRScheme n) (h : PRScheme (n + 2)) (x : Fin n → Nat) :
    eval (prec g h) (Fin.snoc x 0) = eval g x := by
  rw [eval, Fin.init_snoc, Fin.snoc_last]
  rfl

@[simp] theorem eval_prec_succ (g : PRScheme n) (h : PRScheme (n + 2))
    (x : Fin n → Nat) (j : Nat) :
    eval (prec g h) (Fin.snoc x (j + 1)) =
      eval h (Fin.snoc (Fin.snoc x j) (eval (prec g h) (Fin.snoc x j))) := by
  simp only [eval, Fin.init_snoc, Fin.snoc_last]

end PC2D1.FND04.PRScheme
