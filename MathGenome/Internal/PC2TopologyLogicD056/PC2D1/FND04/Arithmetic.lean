import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Arithmetic

namespace PC2D1.FND04.Arithmetic.Interface

def Op := @PC2D1.FND04.Arithmetic.Op
def Letter := @PC2D1.FND04.Arithmetic.Letter
def lang := @PC2D1.FND04.Arithmetic.lang
def Tm := @PC2D1.FND04.Arithmetic.Tm
def Fm := @PC2D1.FND04.Arithmetic.Fm
def zero := @PC2D1.FND04.Arithmetic.zero
def succ := @PC2D1.FND04.Arithmetic.succ
def add := @PC2D1.FND04.Arithmetic.add
def mul := @PC2D1.FND04.Arithmetic.mul
def numeral := @PC2D1.FND04.Arithmetic.numeral
def codeNumeral := @PC2D1.FND04.Arithmetic.codeNumeral
def allBlock := @PC2D1.FND04.Arithmetic.allBlock
def exBlock := @PC2D1.FND04.Arithmetic.exBlock
def close := @PC2D1.FND04.Arithmetic.close
def qBodies := @PC2D1.FND04.Arithmetic.qBodies
def Q := @PC2D1.FND04.Arithmetic.Q
def le := @PC2D1.FND04.Arithmetic.le
def lt := @PC2D1.FND04.Arithmetic.lt
def comparison := @PC2D1.FND04.Arithmetic.comparison
def boundedAll := @PC2D1.FND04.Arithmetic.boundedAll
def boundedEx := @PC2D1.FND04.Arithmetic.boundedEx
def Delta0 := @PC2D1.FND04.Arithmetic.Delta0
def Sigma1 := @PC2D1.FND04.Arithmetic.Sigma1
def IsArithmetic := @PC2D1.FND04.Arithmetic.IsArithmetic
def inductionAxiom := @PC2D1.FND04.Arithmetic.inductionAxiom
def InductionScope := @PC2D1.FND04.Arithmetic.InductionScope
def peano := @PC2D1.FND04.Arithmetic.peano
def PA := @PC2D1.FND04.Arithmetic.PA
def PAX := @PC2D1.FND04.Arithmetic.PAX
def X := @PC2D1.FND04.Arithmetic.X
def natOp := @PC2D1.FND04.Arithmetic.natOp
@[instance_reducible] def standardExpansion := @PC2D1.FND04.Arithmetic.standardExpansion
@[instance_reducible] def standard := @PC2D1.FND04.Arithmetic.standard
def TrueInNat := @PC2D1.FND04.Arithmetic.TrueInNat

end PC2D1.FND04.Arithmetic.Interface

namespace PC2D1.FND04.Arithmetic

theorem comparison_fresh {P : List Nat} (s t : Tm P) :
    (s.varFinset ∪ t.varFinset).sup id + 1 ∉ s.varFinset ∪ t.varFinset := by
  intro h
  exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)

theorem Delta0.sigma1 {P : List Nat} {a : Fm P} (h : Delta0 a) : Sigma1 a :=
  ⟨[], a, h, rfl⟩

theorem pure_arithmetic (a : Fm []) : IsArithmetic a := by
  induction a with
  | atom r _ => exact Fin.elim0 r.val
  | _ => simp [IsArithmetic, *]

theorem induction_mem_PA (x : Nat) (a : Fm []) : inductionAxiom x a ∈ PA :=
  Or.inr ⟨x, a, Or.inr (pure_arithmetic a), rfl⟩

theorem induction_mem_PAX (x : Nat) (a : Fm [1]) : inductionAxiom x a ∈ PAX :=
  Or.inr ⟨x, a, Or.inl rfl, rfl⟩

theorem numeral_realize (n : Nat) (ρ : Nat → Nat) :
    letI := standard
    (numeral (P := []) n).realize ρ = n := by
  letI := standard
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

end PC2D1.FND04.Arithmetic
