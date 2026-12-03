import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.ElementaryGroups
import Mathlib.GroupTheory.IsPerfect

/-! Elementary transvection relations and perfectness in finite rank and stably. -/

universe u

namespace KTheoryFoundations

open ALG02GroupTheory.Extensions
open scoped commutatorElement

variable {R : Type u} [Ring R]

theorem finiteTransvection_add {n : ℕ} (i j : Fin n) (hij : i ≠ j) (a b : R) :
    finiteTransvection i j hij a * finiteTransvection i j hij b =
      finiteTransvection i j hij (a + b) :=
  StableSteinberg.Spec.finiteTransvection_add i j hij a b

theorem finiteTransvection_disjoint {n : ℕ} (i j k l : Fin n)
    (hij : i ≠ j) (hkl : k ≠ l) (hjk : j ≠ k) (hil : i ≠ l) (a b : R) :
    ⁅finiteTransvection i j hij a, finiteTransvection k l hkl b⁆ = 1 :=
  StableSteinberg.Spec.finiteTransvection_disjoint i j k l hij hkl hjk hil a b

theorem finiteTransvection_chain {n : ℕ} (i j k : Fin n)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (a b : R) :
    ⁅finiteTransvection i j hij a, finiteTransvection j k hjk b⁆ =
      finiteTransvection i k hik (a * b) :=
  StableSteinberg.Spec.finiteTransvection_chain i j k hij hjk hik a b

theorem transvection_add (i j : ℕ) (hij : i ≠ j) (a b : R) :
    transvection ⟨i, j, hij, a⟩ * transvection ⟨i, j, hij, b⟩ =
      transvection ⟨i, j, hij, a + b⟩ :=
  (StableSteinberg.Spec.transvection_satisfiesRelations (R := R)).1 i j hij a b

theorem transvection_disjoint (g h : ElementaryGenerator R)
    (hjk : g.col ≠ h.row) (hil : g.row ≠ h.col) :
    ⁅transvection g, transvection h⁆ = 1 :=
  (StableSteinberg.Spec.transvection_satisfiesRelations (R := R)).2.1 g h hjk hil

theorem transvection_chain (i j k : ℕ) (hij : i ≠ j) (hjk : j ≠ k)
    (hik : i ≠ k) (a b : R) :
    ⁅transvection ⟨i, j, hij, a⟩, transvection ⟨j, k, hjk, b⟩⁆ =
      transvection ⟨i, k, hik, a * b⟩ :=
  (StableSteinberg.Spec.transvection_satisfiesRelations (R := R)).2.2 i j k hij hjk hik a b

/-- In size at least three, each generator is a commutator of two elementary matrices. -/
theorem finiteElementary_isPerfect (R : Type u) [Ring R] (n : ℕ) (hn : 3 ≤ n) :
    Group.IsPerfect (FiniteElementary R n) := by
  apply Subgroup.isPerfect_iff.mpr
  apply le_antisymm
  · apply Subgroup.commutator_le.mpr
    intro x hx y hy
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hx hy) (inv_mem hx)) (inv_mem hy)
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hij, a, rfl⟩
    obtain ⟨k, hki, hkj⟩ := Fin.exists_ne_and_ne_of_two_lt i j hn
    have hcomm := finiteTransvection_chain i k j hki.symm hkj hij a (1 : R)
    rw [mul_one] at hcomm
    change finiteTransvection i j hij a ∈
      ⁅FiniteElementarySubgroup R n, FiniteElementarySubgroup R n⁆
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator
      (finiteTransvection_mem i k hki.symm a) (finiteTransvection_mem k j hkj (1 : R))

theorem elementary_isPerfect (R : Type u) [Ring R] : Group.IsPerfect (Elementary R) :=
  StableSteinberg.elementary_isPerfect R

end KTheoryFoundations
