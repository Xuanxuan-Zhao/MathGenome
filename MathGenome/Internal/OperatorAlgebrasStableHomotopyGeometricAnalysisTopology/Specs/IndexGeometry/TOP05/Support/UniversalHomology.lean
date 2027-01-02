import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_14
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_13
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.OddPower

noncomputable section
namespace IndexGeometry.TOP05.UniversalHomologySpec
open OddPowerSpec SmashSpec EMRepresentSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

abbrev Word := List ℕ

/-- Positive letters stand for squares or reduced powers. Zero denotes β only at odd p.
Words are written in composition order. -/
def shift (p i : ℕ) := if p = 2 then i else if i = 0 then 1 else 2*i*(p-1)

def weight (p : ℕ) : Word → ℕ
  | [] => 0
  | i :: w => shift p i + weight p w

def follows (p i : ℕ) : Word → Prop
  | [] => True
  | j :: w => if j = 0 then p * w.headD 0 + 1 ≤ i else p*j ≤ i

def admissible (p : ℕ) : Word → Prop
  | [] => True
  | i :: w => (if i = 0 then p ≠ 2 ∧ w.headD 1 ≠ 0 else follows p i w) ∧ admissible p w

/-- Strict instability bound at every power, excluding top powers which are products. -/
def strict (p n : ℕ) : Word → Prop
  | [] => True
  | i :: w => (if p = 2 then i else 2*i) < n + weight p w ∧ strict p n w

def degree (p n : ℕ) (w : Word) := n + weight p w

def ordered (p n : ℕ) (u v : Word) : Prop :=
  u < v ∨ (u = v ∧ (p = 2 ∨ Even (degree p n u)))

def total (p n : ℕ) (l : List Word) := (l.map (degree p n)).sum

/-- Nonconstant ordered monomials in the augmentation ideal. At odd primes
each odd-degree generator occurs at most once. -/
abbrev Monomial (p n d : ℕ) := {l : List Word // l ≠ [] ∧
  (∀ w ∈ l, admissible p w ∧ strict p n w) ∧ l.Pairwise (ordered p n) ∧ total p n l = d}

abbrev StableWord (p j : ℕ) := {w : Word // admissible p w ∧ weight p w = j}

abbrev space (p n : ℕ) := pt (K (ZMod p) n)
abbrev Group (p n d : ℕ) := Coh p (space p n) d
abbrev Action (p n : ℕ) := ∀ i d : ℕ, Group p n d → Group p n (d + shift p i)

variable {p n d : ℕ}

def act (A : Action p n) (x : Group p n n) : (w : Word) → Group p n (degree p n w)
  | [] => x
  | i :: w => ProductSpec.regrade (by unfold degree; rw [weight]; omega)
      (A i _ (act A x w))

def product (c : Cups p (space p n)) (A : Action p n) (x : Group p n n) :
    (l : List Word) → Group p n (total p n l)
  | [] => 0
  | [w] => ProductSpec.regrade (by simp [total]) (act A x w)
  | w :: v :: l => c _ _ (act A x w) (product c A x (v :: l))

def monomialValue (c : Cups p (space p n)) (A : Action p n) (x : Group p n n)
    (m : Monomial p n d) : Group p n d :=
  ProductSpec.regrade m.property.2.2.2 (product c A x m.val)

def stableValue (A : Action p n) (x : Group p n n) (w : StableWord p d) : Group p n (n+d) :=
  ProductSpec.regrade (congrArg (n + ·) w.property.2) (act A x w.val)

/-- Coefficients act by repeated addition in the integral-chain model. -/
def BasisAt {ι : Type} (v : ι → Group p n d) : Prop :=
  (∀ y : Group p n d, p • y = 0) ∧
  Function.Bijective (fun a : ι →₀ ZMod p => a.sum fun i r => r.val • v i)

def Free (A : Action p n) (x : Group p n n) : Prop :=
  ∃ c : Cups p (space p n), IsCup c ∧ ∀ d, BasisAt (monomialValue (d := d) c A x)

def StableBasis (A : Action p n) (x : Group p n n) : Prop :=
  ∀ j, j < n → BasisAt (stableValue (d := j) A x)

def squares (S : SteenrodSpec.Squares) (n : ℕ) : Action 2 n :=
  fun i d x => ((S.M.rel (space 2 n)).coh ((d+i : ℕ) : ℤ)).symm
    (S.relative (space 2 n) d i ((S.M.rel (space 2 n)).coh d x))

def powers (P : Powers.{0} p) (B : Beta.{0} p) (n : ℕ) (hp : p ≠ 2) : Action p n :=
  fun i d x => if hi : i = 0 then ProductSpec.regrade (by simp [shift,hp,hi]) (B _ d x)
    else ProductSpec.regrade (by simp [shift,hp,hi,deg]) (P _ i d x)

def IsBeta (B : Beta.{0} p) : Prop :=
  ∃ s : BocksteinSpec.Sequence (ZMod p) (ZMod (p^2)) (ZMod p),
    (∀ a : ℕ, s.inc a = ↑(p*a)) ∧ (∀ a : ℕ, s.proj a = ↑a) ∧
    ∀ X (m : ℕ), BocksteinSpec.Formula s (Chains.integralChains X) m ((m+1 : ℕ) : ℤ) (B X m)

def calculation : Prop :=
  ∀ (ι : Family.{0}), Represents ι → ∀ n : ℕ, 0 < n →
    (∀ S : SteenrodSpec.Squares, Free (squares S n) (ι (ZMod 2) n) ∧
      StableBasis (squares S n) (ι (ZMod 2) n)) ∧
    ∀ p : ℕ, Nat.Prime p → (hp : Odd p) →
    ∀ (P : Powers.{0} p) (B : Beta.{0} p), Laws P → IsBeta B →
      let A := powers P B n (by rintro rfl; obtain ⟨k,hk⟩ := hp; omega)
      Free A (ι (ZMod p) n) ∧ StableBasis A (ι (ZMod p) n)
end IndexGeometry.TOP05.UniversalHomologySpec
