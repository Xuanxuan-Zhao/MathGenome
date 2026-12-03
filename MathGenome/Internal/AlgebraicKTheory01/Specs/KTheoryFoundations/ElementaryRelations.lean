import Mathlib.GroupTheory.IsPerfect
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ElementaryGroups

/-! The elementary relations and perfectness assertions of B02. -/

universe u

namespace KTheoryFoundations.Specs.ElementaryRelations

open ElementaryGroups
open scoped commutatorElement

def FiniteTransvectionAdd : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : R),
    finiteTransvection i j hij a * finiteTransvection i j hij b =
      finiteTransvection i j hij (a + b)

def FiniteTransvectionDisjoint : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (i j k l : Fin n) (hij : i ≠ j) (hkl : k ≠ l)
    (_hjk : j ≠ k) (_hil : i ≠ l) (a b : R),
    ⁅finiteTransvection i j hij a, finiteTransvection k l hkl b⁆ = 1

def FiniteTransvectionChain : Prop :=
  ∀ {R : Type u} [Ring R] {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (a b : R),
    ⁅finiteTransvection i j hij a, finiteTransvection j k hjk b⁆ =
      finiteTransvection i k hik (a * b)

def TransvectionAdd : Prop :=
  ∀ {R : Type u} [Ring R] (i j : ℕ) (hij : i ≠ j) (a b : R),
    transvection ⟨i, j, hij, a⟩ * transvection ⟨i, j, hij, b⟩ =
      transvection ⟨i, j, hij, a + b⟩

def TransvectionDisjoint : Prop :=
  ∀ {R : Type u} [Ring R] (g h : ElementaryGenerator R) (_hjk : g.col ≠ h.row)
    (_hil : g.row ≠ h.col),
    ⁅transvection g, transvection h⁆ = 1

def TransvectionChain : Prop :=
  ∀ {R : Type u} [Ring R] (i j k : ℕ) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R),
    ⁅transvection ⟨i, j, hij, a⟩, transvection ⟨j, k, hjk, b⟩⁆ =
      transvection ⟨i, k, hik, a * b⟩

def FiniteElementaryIsPerfect : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ), 3 ≤ n → Group.IsPerfect (FiniteElementary R n)

def ElementaryIsPerfect : Prop :=
  ∀ (R : Type u) [Ring R], Group.IsPerfect (Elementary R)

end KTheoryFoundations.Specs.ElementaryRelations
