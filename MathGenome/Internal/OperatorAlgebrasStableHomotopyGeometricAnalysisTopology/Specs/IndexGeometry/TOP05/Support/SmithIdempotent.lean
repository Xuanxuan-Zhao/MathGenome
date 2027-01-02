import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Nat.Choose.Basic

noncomputable section
namespace IndexGeometry.TOP05.Smith

variable {p d n : ℕ}
abbrev Word (d n : ℕ) := Fin n → Fin d
abbrev GroupRing (n : ℕ) := MonoidAlgebra ℚ (Equiv.Perm (Fin n))

/-- The p-local group ring inside the rational group ring. -/
def LocalAt (p : ℕ) (e : GroupRing n) : Prop :=
  ∀ σ, ¬ p ∣ (e.coeff σ).den

def reduce (p : ℕ) [Fact p.Prime] (a : ℚ) : ZMod p := a.num / (a.den : ZMod p)

def parity (a : ℤ) : ℕ := (a % 2).toNat

def koszul (p : ℕ) (g : Fin d → ℤ) (σ : Equiv.Perm (Fin n)) (x : Word d n) : ZMod p :=
  (-1) ^ (∑ i, ∑ j, if i < j ∧ σ j < σ i then
    parity (g (x i)) * parity (g (x j)) else 0)

def act (p : ℕ) [Fact p.Prime] (g : Fin d → ℤ) (e : GroupRing n) :
    Module.End (ZMod p) (Word d n → ZMod p) :=
  Matrix.toLin' (Matrix.of fun y x : Word d n =>
    ∑ σ : Equiv.Perm (Fin n), if y = x ∘ σ.symm then
      reduce p (e.coeff σ) * koszul p g σ x else 0)

/-- D i is dual to the monomial of exponent i. Allow either grading direction.
The length-two case uses the primitive exterior coalgebra. -/
structure Action (p : ℕ) (g : Fin d → ℤ) where
  q : ℕ
  δ : ℤ
  kind : (q = 2 ∧ Odd δ) ∨
    ∃ t : ℕ, 0 < t ∧ q = p ^ t ∧ (p = 2 ∨ Even δ)
  D : ℕ → Matrix (Fin d) (Fin d) (ZMod p)
  unit : D 0 = 1
  trunc : ∀ i, q ≤ i → D i = 0
  mul : ∀ i j, D i * D j = (Nat.choose (i+j) i : ZMod p) • D (i+j)
  grade : ∀ i a b, D i a b ≠ 0 → g a = g b + i * δ

variable {g : Fin d → ℤ}

/-- The socle operator detects a nonzero regular summand. -/
def HasSummand (A : Action p g) : Prop := A.D (A.q - 1) ≠ 0

def diagonal (A : Action p g) (n k : ℕ) :
    Module.End (ZMod p) (Word d n → ZMod p) :=
  Matrix.toLin' (Matrix.of fun y x : Word d n =>
    ∑ a : Fin n → Fin A.q, if (∑ i, (a i).val) = k then
      (-1 : ZMod p) ^ (∑ i, ∑ j, if i < j then
        parity (g (x i)) * parity A.δ * (a j).val else 0) *
        ∏ i, A.D (a i).val (y i) (x i)
      else 0)

def Homogeneous (g : Fin d → ℤ) (v : Word d n → ZMod p) : Prop :=
  ∃ l : ℤ, ∀ x, v x ≠ 0 → ∑ i, g (x i) = l

/-- A homogeneous basis of translates of a family of free generators. -/
def FreeImage (A : Action p g) (S : Submodule (ZMod p) (Word d n → ZMod p)) : Prop :=
  (∀ k < A.q, ∀ v, v ∈ S → diagonal A n k v ∈ S) ∧
  ∃ (r : ℕ) (v : Fin r → Word d n → ZMod p),
    (∀ i, v i ∈ S ∧ Homogeneous g (v i)) ∧
    let b := fun z : Fin r × Fin A.q => diagonal A n z.2.val (v z.1)
    LinearIndependent (ZMod p) b ∧ Submodule.span (ZMod p) (Set.range b) = S

def Statement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d : ℕ) (g : Fin d → ℤ),
    (∃ i, Even (g i)) → (∃ i, Odd (g i)) →
    ∃ (n : ℕ) (_ : 0 < n) (e : GroupRing n),
      LocalAt p e ∧ e * e = e ∧ act p g e ≠ 0 ∧
      ∀ A : Action p g, HasSummand A → FreeImage A (LinearMap.range (act p g e))

end IndexGeometry.TOP05.Smith
