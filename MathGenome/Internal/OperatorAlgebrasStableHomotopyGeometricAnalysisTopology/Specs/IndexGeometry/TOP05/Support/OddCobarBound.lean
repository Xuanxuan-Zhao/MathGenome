import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.UniversalOddUpperBound

noncomputable section
namespace IndexGeometry.TOP05.UniversalOddUpperBound
open UniversalHomologySpec OddPowerSpec EMRepresentSpec ProductSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p n d : ℕ}
abbrev Gen (p n : ℕ) := {w : Word // admissible p w ∧ strict p n w}
abbrev EvenGen (p n : ℕ) := {w : Gen p n // Even (degree p n w.val)}
/-- Old generators, transgressions of positive-height p-power towers,
and the extra classes from the Bocksteins of those transgressions. -/
inductive Index (p n : ℕ) where
  | old (w : Gen p n)
  | trans (w : EvenGen p n) (k : ℕ)
  | secondary (w : EvenGen p n) (k : ℕ)

/-- Homological and internal degrees in the resolution of the trivial module.
A truncated polynomial factor in degree a contributes a step of degree
(1,a) and a periodicity of degree (2,p*a). -/
def lengthDeg : Index p n → ℕ
  | .secondary _ _ => 2
  | _ => 1

def internal : Index p n → ℕ
  | .old w => degree p n w.val
  | .trans w k | .secondary w k => p^(k+1) * degree p n w.val.val

def barDegree (i : Index p n) := internal i + lengthDeg i

def repeatable : Index p n → Prop
  | .old w => ¬Even (degree p n w.val)
  | .trans _ _ => False
  | .secondary _ _ => True
abbrev BarTerm (p n d : ℕ) := {m : Multiset (Index p n) //
  m.Pairwise (fun x y => x = y → repeatable x) ∧ (m.map barDegree).sum = d}
def column (u : BarTerm p n d) := (u.val.map lengthDeg).sum

namespace Cobar

abbrev Slot (p n : ℕ) := Σ d, Monomial p n d

abbrev Basis (p n i j : ℕ) :=
  {l : List (Slot p n) // l.length = i ∧ (l.map Sigma.fst).sum = j}

abbrev V (p n i j : ℕ) := Basis p n i j →₀ ZMod p

/-- Each occurrence independently goes left or right. Sending a letter
right crosses precisely the letters sent left from the tail. -/
def splits (p n : ℕ) : List Word → List (List Word × List Word × ℕ)
  | [] => [([], [], 0)]
  | w :: l => (splits p n l).flatMap fun (a,b,e) =>
      [(w::a,b,e), (a,w::b,e + degree p n w * total p n a)]

open Classical in
def pack (p n : ℕ) (a : List Word) : Option (Slot p n) :=
  if h : a ≠ [] ∧ (∀ w ∈ a, admissible p w ∧ strict p n w) ∧
      a.Pairwise (ordered p n) then
    some ⟨total p n a, a, h.1, h.2.1, h.2.2, rfl⟩
  else none

def term (i j : ℕ) (l : List (Slot p n)) (e : ℕ) : V p n i j :=
  if h : l.length = i ∧ (l.map Sigma.fst).sum = j then
    Finsupp.single ⟨l,h⟩ ((-1 : ZMod p)^e)
  else 0

/-- The prefix is already processed. Only proper, nonempty splits
survive packing, since both pieces are ordered sublists. -/
def scan (i j : ℕ) (pre : List (Slot p n)) : List (Slot p n) → V p n (i+1) j
  | [] => 0
  | x :: xs =>
    ((splits p n x.2.val).map fun (a,b,e) =>
      match pack p n a, pack p n b with
      | some u, some v => term (i+1) j (pre ++ u :: v :: xs) (pre.length+1+e)
      | _, _ => 0).sum + scan i j (pre ++ [x]) xs

def δ (p n i j : ℕ) : V p n i j →ₗ[ZMod p] V p n (i+1) j :=
  Finsupp.linearCombination (ZMod p) fun x : Basis p n i j => scan i j [] x.val

abbrev Cycles (p n i j : ℕ) := ↥(LinearMap.ker (δ p n i j))

def Boundary {p n : ℕ} : {i j : ℕ} → V p n i j → Prop
  | 0, _, z => z = 0
  | i+1, j, z => z ∈ LinearMap.range (δ p n i j)

def DetectSpec : Prop :=
  ∀ p : ℕ, Nat.Prime p → Odd p → ∀ n : ℕ, 0 < n →
  ∀ i j : ℕ, 2*n+1 < i+j →
  ∃ f : Cycles p n i j → ({u : BarTerm p n (i+j) // column u = i} → ZMod p),
    ∀ x y, f x = f y → Boundary (x.val - y.val)

end Cobar
end IndexGeometry.TOP05.UniversalOddUpperBound
