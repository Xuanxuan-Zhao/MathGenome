import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Register
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_10
import Mathlib.Data.Fintype.Prod

namespace PC2D1.FND05.ColumnConstraints
open Register
noncomputable section

def Covers (p : Program) (R : Finset ℕ) : Prop :=
  0 ∈ R ∧ ∀ a ∈ p, match a with
    | .halt => True
    | .inc r _ | .dec r _ _ => r ∈ R

/-- The extra label p.length is the rejecting sink. -/
def label (p : Program) (i : ℕ) := min i p.length

def isDec : Option Instr → Bool
  | some (.dec ..) => true
  | _ => false

/-- The second edge (true) is the zero branch. -/
abbrev Edge (p : Program) :=
  {e : Fin (p.length + 1) × Bool // e.2 = false ∨ isDec p[e.1.val]? = true}

def src {p : Program} (e : Edge p) := e.val.1.val

def dst {p : Program} (e : Edge p) : ℕ :=
  match p[src e]? with
  | none | some .halt => src e
  | some (.inc _ i) => label p i
  | some (.dec _ i j) => label p (if e.val.2 then j else i)

inductive Effect where
  | keep | add | sub | zero

def effect {p : Program} (e : Edge p) (r : ℕ) : Effect :=
  match p[src e]? with
  | none | some .halt => .keep
  | some (.inc k _) => if r = k then .add else .keep
  | some (.dec k _ _) => if r = k then (if e.val.2 then .zero else .sub) else .keep

def test (a : Effect) (s u v : ℕ) : Prop :=
  match a with
  | .keep => u = v
  | .add => v = u + s
  | .sub => u = v + s
  | .zero => u = 0 ∧ v = 0

/-- Width, length, PC, initial tuple, final tuple, register columns, selectors. -/
abbrev Coord (p : Program) (R : Finset ℕ) :=
  Fin 3 ⊕ (↥R ⊕ ↥R ⊕ ↥R ⊕ Edge p)

def before (B t X s : ℕ) := (X % B ^ t) &&& ((B - 1) * s)
def after (B X s : ℕ) := (X / B) &&& ((B - 1) * s)

def constraints (p : Program) (R : Finset ℕ) (entry : ℕ) (x : Coord p R → ℕ) : Prop :=
  let b := x (.inl 0)
  let t := x (.inl 1)
  let P := x (.inl 2)
  let I := fun r : ↥R => x (.inr (.inl r))
  let F := fun r : ↥R => x (.inr (.inr (.inl r)))
  let X := fun r : ↥R => x (.inr (.inr (.inr (.inl r))))
  let S := fun e : Edge p => x (.inr (.inr (.inr (.inr e))))
  let B := 2 ^ b
  let U := (B ^ t - 1) / (B - 1)
  let V := U + B ^ t
  let M := (B / 2 - 1) * V
  2 ≤ b ∧ 2 * p.length < B ∧
  BitIncluded P M ∧ P % B = label p entry ∧
  (∃ i : {i : Fin p.length // p[i.val]? = some .halt}, P / B ^ t = i.val.val) ∧
  (∀ r, BitIncluded (X r) M ∧ X r % B = I r ∧ X r / B ^ t = F r) ∧
  (∀ e, BitIncluded (S e) U) ∧
  (∀ d : {d : Edge p × Edge p // d.1 ≠ d.2}, (S d.val.1 &&& S d.val.2) = 0) ∧
  (∑ e, S e) = U ∧
  ∀ e, before B t P (S e) = src e * S e ∧ after B P (S e) = dst e * S e ∧
    ∀ r, test (effect e r.val) (S e) (before B t (X r) (S e)) (after B (X r) (S e))

def expected : Prop :=
  ∀ (p : Program) (R : Finset ℕ) (entry : ℕ), Covers p R →
    FiniteDioph {x | constraints p R entry x}

end
end PC2D1.FND05.ColumnConstraints
