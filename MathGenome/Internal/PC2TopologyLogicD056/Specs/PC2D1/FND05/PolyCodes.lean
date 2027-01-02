import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FiniteDioph
import Mathlib.Computability.Partrec

namespace PC2D1.FND05.PolyCodes

abbrev Signed := ℕ × ℕ
def val (u : Signed) : ℤ := (u.1 : ℤ) - u.2
def reprZ (z : ℤ) : Signed := (z.toNat, (-z).toNat)
def diff (u v : Signed) : Signed := (u.1 + v.2, u.2 + v.1)
def times (u v : Signed) : Signed :=
  (u.1*v.1 + u.2*v.2, u.1*v.2 + u.2*v.1)

/-- Postfix instructions push a coordinate or constant, or combine two operands
by multiplication (true) or subtraction (false). -/
abbrev Op := ℕ ⊕ (Signed ⊕ Bool)
abbrev Code := ℕ × List Op
def lit (z : ℤ) : Op := .inr (.inl (reprZ z))
def bin (b : Bool) : Op := .inr (.inr b)
def emit {n} : ZExpr (Fin n) → List Op
  | .var i => [.inl i.val]
  | .const z => [lit z]
  | .sub p q => emit p ++ emit q ++ [bin false]
  | .mul p q => emit p ++ emit q ++ [bin true]
def pack {n} (p : ZExpr (Fin n)) : Code := (n, emit p)

def step (x s : List Signed) (op : Op) : List Signed :=
  Sum.casesOn op (fun i => x.getD i (0,0) :: s) fun t =>
    Sum.casesOn t (fun z => z :: s) fun b =>
      (cond b (times (s.getD 1 (0,0)) (s.getD 0 (0,0)))
        (diff (s.getD 1 (0,0)) (s.getD 0 (0,0)))) :: s.tail.tail

def evalZ (c : Code) (x : List Signed) : Signed :=
  (c.2.foldl (step x) []).getD 0 (0,0)
def evalN (c : Code) (x : List ℕ) : Signed := evalZ c (x.map fun a => (a,0))

def replace (f : ℕ → List Op) (op : Op) : List Op :=
  Sum.casesOn op f (fun t => [.inr t])
def plug (a : ℕ) (c : Code) : Code :=
  (c.1 - 1, c.2.flatMap (replace fun i =>
    if i = 0 then [lit a] else [.inl (i-1)]))

def plus {α} (p q : ZExpr α) : ZExpr α := .sub p (.sub (.const 0) q)
def four {α} (x : Fin 4 → α) : ZExpr α :=
  let sq := fun j => ZExpr.mul (.var (x j)) (.var (x j))
  plus (plus (plus (sq 0) (sq 1)) (sq 2)) (sq 3)

def idx {n} (i : Fin n) (j : Fin 4) : Fin (4*n) := ⟨4*i.val+j.val, by omega⟩
def sqOps (i : ℕ) : List Op :=
  let sq := fun j : ℕ => [Sum.inl (4*i+j), Sum.inl (4*i+j), bin true]
  sq 0 ++ [lit 0] ++ sq 1 ++ [bin false, bin false] ++ [lit 0] ++
    sq 2 ++ [bin false, bin false] ++ [lit 0] ++ sq 3 ++ [bin false, bin false]
def squares (c : Code) : Code := (4*c.1, c.2.flatMap (replace sqOps))

def subst {α β} (f : α → ZExpr β) : ZExpr α → ZExpr β
  | .var i => f i
  | .const z => .const z
  | .sub p q => .sub (subst f p) (subst f q)
  | .mul p q => .mul (subst f p) (subst f q)

def plugExpr {n} (a : ℕ) (p : ZExpr (Fin (n+1))) : ZExpr (Fin n) :=
  subst (Fin.cases (.const a) ZExpr.var) p
def squaresExpr {n} (p : ZExpr (Fin n)) : ZExpr (Fin (4*n)) :=
  subst (fun i => four (idx i)) p

def SolN (c : Code) : Prop := ∃ x : Fin c.1 → ℕ, val (evalN c (List.ofFn x)) = 0
def SolZ (c : Code) : Prop := ∃ x : Fin c.1 → ℤ, val (evalZ c (List.ofFn (reprZ ∘ x))) = 0
def test (c : Code) (x : List ℕ) : Bool :=
  decide (x.length = c.1 ∧ (evalN c x).1 = (evalN c x).2)
def search (c : Code) : Part ℕ :=
  Nat.rfind fun k => Part.some (test c (Denumerable.ofNat (List ℕ) k))

namespace Expected
def effective : Prop :=
  Primrec₂ evalZ ∧ Primrec₂ evalN ∧ Primrec₂ plug ∧ Primrec squares
def evaluation : Prop :=
  ∀ {n} (p : ZExpr (Fin n)),
    (∀ x : Fin n → Signed, val (evalZ (pack p) (List.ofFn x)) = p.eval (val ∘ x)) ∧
    (∀ x : Fin n → ℕ, val (evalN (pack p) (List.ofFn x)) = p.eval (fun i => x i)) ∧
    (∀ x : Fin n → ℤ, val (evalZ (pack p) (List.ofFn (reprZ ∘ x))) = p.eval x)
def numeral : Prop :=
  ∀ {n} (a : ℕ) (p : ZExpr (Fin (n+1))),
    plug a (pack p) = pack (plugExpr a p) ∧
    ∀ x : Fin n → ℤ, (plugExpr a p).eval x = p.eval (Fin.cases (a : ℤ) x)
def substitution : Prop :=
  ∀ {n} (p : ZExpr (Fin n)), squares (pack p) = pack (squaresExpr p) ∧
    ∀ x : Fin (4*n) → ℤ, (squaresExpr p).eval x = p.eval (fun i =>
      x (idx i 0)^2 + x (idx i 1)^2 + x (idx i 2)^2 + x (idx i 3)^2)
def semidecision : Prop :=
  Partrec search ∧ (∀ c, (search c).Dom ↔ SolN c) ∧
    (∀ c : Code, c.1 = 0 → ((search c).Dom ↔ val (evalN c []) = 0))
end Expected
end PC2D1.FND05.PolyCodes
