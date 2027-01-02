import Mathlib.AlgebraicTopology.SimplicialSet.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open CategoryTheory Simplicial
namespace IndexGeometry.TOP05.OddBarCocyclesSpec
noncomputable section

def delta {U : SSet.{0}} {R : Type} [CommRing R] {n : ℕ}
    (a : U _⦋n⦌ → R) (s : U _⦋n+1⦌) : R :=
  ∑ i : Fin (n+2), (-1 : R)^i.val * a (U.δ i s)

def front (n : ℕ) : ⦋n⦌ ⟶ ⦋n+2⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨i.val, by omega⟩, fun _ _ h => h⟩

def back (n : ℕ) : ⦋2⦌ ⟶ ⦋n+2⦌ :=
  SimplexCategory.mkHom ⟨fun i => ⟨n+i.val, by omega⟩, fun _ _ h => Nat.add_le_add_left h n⟩

def cupPow {U : SSet.{0}} {p : ℕ} (y : U _⦋2⦌ → ZMod p) :
    (k : ℕ) → U _⦋2*(k+1)⦌ → ZMod p
  | 0 => y
  | k+1 => fun s => cupPow y k (U.map (front (2*(k+1))).op s) *
      y (U.map (back (2*(k+1))).op s)

def Model (p : ℕ) : Prop :=
  ∃ (U : SSet.{0}) (_ : U _⦋0⦌) (x : U _⦋1⦌ → ZMod p)
    (l : U _⦋1⦌ → ZMod (p^2)) (y : U _⦋2⦌ → ZMod p),
    delta x = 0 ∧ delta y = 0 ∧
    (∀ s, (l s).val.cast = x s) ∧
    (∀ s, delta l s = ↑(p * (y s).val)) ∧
    (∀ a : U _⦋0⦌ → ZMod p, delta a ≠ x) ∧
    ∀ k (a : U _⦋2*(k+1)-1⦌ → ZMod p), delta a ≠ cupPow y k

def exists_model : Prop := ∀ p : ℕ, Nat.Prime p → 2 < p → Model p
end
end IndexGeometry.TOP05.OddBarCocyclesSpec
