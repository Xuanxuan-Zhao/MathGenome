import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
namespace JointExpansions.AN13
open Polynomial

/-- Interior junctions indexed in order, without endpoint repetitions. -/
structure KnotData where
  a : ℝ
  b : ℝ
  ab : a < b
  p : ℕ
  k : ℕ
  ξ : Fin k → ℝ
  ordered : StrictMono ξ
  interior : ∀ j, a < ξ j ∧ ξ j < b
  mult : Fin k → ℕ
  bounds : ∀ j, 1 ≤ mult j ∧ mult j ≤ p + 1

namespace KnotData
variable (d : KnotData)

def n : ℕ := d.p + 1 + ∑ j, d.mult j

def knots : List ℝ :=
  List.replicate (d.p + 1) d.a ++
    (List.finRange d.k).flatMap (fun j => List.replicate (d.mult j) (d.ξ j)) ++
    List.replicate (d.p + 1) d.b

def left : Fin (d.k + 1) → ℝ := Fin.cons d.a d.ξ
def right : Fin (d.k + 1) → ℝ := Fin.snoc d.ξ d.b

def onPiece (i : Fin (d.k + 1)) (x : ℝ) : Prop :=
  d.left i ≤ x ∧ (x < d.right i ∨ (i = Fin.last d.k ∧ x = d.b))

def matchingJets (P : Fin (d.k + 1) → ℝ[X]) : Prop :=
  ∀ (j : Fin d.k) (q : ℕ), q + d.mult j ≤ d.p →
    (derivative^[q] (P j.castSucc)).eval (d.ξ j) =
    (derivative^[q] (P j.succ)).eval (d.ξ j)

def space : Submodule ℝ (Set.Icc d.a d.b → ℝ) where
  carrier := {f | ∃ P : Fin (d.k + 1) → ℝ[X],
    (∀ i, (P i).natDegree ≤ d.p) ∧ d.matchingJets P ∧
    ∀ i (x : Set.Icc d.a d.b), d.onPiece i x → f x = (P i).eval (x : ℝ)}
  zero_mem' := by
    refine ⟨fun _ => 0, by simp, ?_, by simp⟩
    intro j q _
    rfl
  add_mem' := by
    rintro f g ⟨P,hP,mP,eP⟩ ⟨Q,hQ,mQ,eQ⟩
    refine ⟨fun i => P i + Q i, fun i =>
      natDegree_add_le _ _ |>.trans (max_le (hP i) (hQ i)), ?_, ?_⟩
    · intro j q h
      simp only [iterate_map_add, eval_add, mP j q h, mQ j q h]
    · intro i x hx
      rw [Pi.add_apply, eP i x hx, eQ i x hx, eval_add]
  smul_mem' := by
    rintro c f ⟨P,hP,mP,eP⟩
    refine ⟨fun i => c • P i, fun i => (natDegree_smul_le _ _).trans (hP i), ?_, ?_⟩
    · intro j q h
      simp only [iterate_derivative_C_mul, smul_eq_C_mul, eval_mul, eval_C, mP j q h]
    · intro i x hx
      simp only [smul_eq_mul, Pi.smul_apply, eP i x hx, smul_eq_C_mul, eval_mul, eval_C]
end KnotData

/-- Indices start at zero. The default is unused for valid indices. -/
def knot (t : List ℝ) (i : ℕ) : ℝ := t.getD i 0

def validIndex (t : List ℝ) (r i : ℕ) : Prop := i + r + 1 < t.length

/-- Cox–de Boor on a fixed list. At its last entry use the left trace of
each indicator and evaluate the continuous factors there. Division in ℝ
makes each term with zero denominator zero. -/
def bspline (t : List ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0, i, x =>
    if t.getLast? = some x then
      if knot t i < x ∧ x ≤ knot t (i+1) then 1 else 0
    else if knot t i ≤ x ∧ x < knot t (i+1) then 1 else 0
  | r+1, i, x =>
    (x - knot t i) / (knot t (i+r+1) - knot t i) * bspline t r i x +
    (knot t (i+r+2) - x) / (knot t (i+r+2) - knot t (i+1)) * bspline t r (i+1) x

namespace KnotSpec
def dataType := Type
def dataValue : Type := KnotData
def countType := KnotData → ℕ
def listType := KnotData → List ℝ
def spaceType := (d : KnotData) → Submodule ℝ (Set.Icc d.a d.b → ℝ)
def indexType := List ℝ → ℕ → ℕ → Prop
def basisType := List ℝ → ℕ → ℕ → ℝ → ℝ
end KnotSpec
end JointExpansions.AN13
