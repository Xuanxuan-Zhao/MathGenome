import Mathlib.Algebra.Algebra.Prod
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs

/-! R057-D07-506, D07 chapter 22, lines 753–781. -/
namespace Specs.NotesR057.D07.U506
open Polynomial
universe u v

def stability : Prop :=
  ∀ (R : Type u) (B : Type v) [CommRing R] [CommRing B] [Algebra R B]
    (x : B) (M : Submodule R B), (∀ m ∈ M, x * m ∈ M) →
    ∀ y ∈ Algebra.adjoin R ({x} : Set B), ∀ m ∈ M, y * m ∈ M

def counterexample : Prop :=
  ∀ (k : Type u) [Field k],
    let x : k × k[X] := (0, X)
    let M : Submodule k (k × k[X]) := Submodule.prod ⊤ ⊥
    let A := Algebra.adjoin k ({x} : Set (k × k[X]))
    (∀ a : k, algebraMap k (k × k[X]) a = (a, C a)) ∧
    M = Submodule.span k ({(1, 0)} : Set (k × k[X])) ∧
    M.FG ∧ (∀ m ∈ M, x * m = 0) ∧
    (∀ m ∈ M, x * m ∈ M) ∧ (∀ y ∈ A, ∀ m ∈ M, y * m ∈ M) ∧
    1 ∉ M ∧
    (∀ a b : k, (∀ m ∈ M, a • m = b • m) → a = b) ∧
    (∃ y : A, (y : k × k[X]) = x ∧ y ≠ 0 ∧
      ∀ m ∈ M, (y : k × k[X]) * m = ((0 : A) : k × k[X]) * m) ∧
    ¬ IsIntegral k x

end Specs.NotesR057.D07.U506
