import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalPoly
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace JointExpansions.AN13
open Polynomial
variable (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)

/-- Cardinal polynomial for the j-th real node, over either scalar field. -/
def cardinalPoly (j : Fin (n+1)) : 𝕂[X] :=
  Lagrange.basis Finset.univ (fun k => ((x k).val : 𝕂)) j

def cardinalFun (j : Fin (n+1)) : C(Set.Icc a b, 𝕂) :=
  intervalRestrict 𝕂 a b (cardinalPoly 𝕂 x j)

/-- Formal polynomial interpolating arbitrary nodal data. -/
def nodalInterpolant (y : Fin (n+1) → 𝕂) : 𝕂[X] :=
  ∑ j, Polynomial.C (y j) * cardinalPoly 𝕂 x j

def intervalInterpolant (f : C(Set.Icc a b, 𝕂)) : C(Set.Icc a b, 𝕂) :=
  ∑ j, f (x j) • cardinalFun 𝕂 x j

namespace Expected

def cardinalFun_product : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)
    (j : Fin (n+1)) (t : Set.Icc a b),
    cardinalFun 𝕂 x j t = ∏ k ∈ Finset.univ.erase j,
      ((t.val : 𝕂) - (x k).val) / (((x j).val : 𝕂) - (x k).val)

def cardinalPoly_eval : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)
    (_hx : Function.Injective x) (j k : Fin (n+1)),
    (cardinalPoly 𝕂 x j).eval ((x k).val : 𝕂) = if j = k then 1 else 0

def cardinalFun_node : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)
    (_hx : Function.Injective x) (j k : Fin (n+1)),
    cardinalFun 𝕂 x j (x k) = if j = k then 1 else 0

def nodalInterpolant_iff : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)
    (_hx : Function.Injective x) (y : Fin (n+1) → 𝕂) (p : 𝕂[X]),
    (p.degree ≤ n ∧ ∀ j, p.eval ((x j).val : 𝕂) = y j) ↔
      p = nodalInterpolant 𝕂 x y

def nodalInterpolant_reproduce : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)
    (_hx : Function.Injective x) (p : 𝕂[X]) (_hp : p.degree ≤ n),
    nodalInterpolant 𝕂 x (fun j => p.eval ((x j).val : 𝕂)) = p

def intervalInterpolant_eq_restrict : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)
    (f : C(Set.Icc a b, 𝕂)),
    intervalInterpolant 𝕂 x f =
      intervalRestrict 𝕂 a b (nodalInterpolant 𝕂 x (fun j => f (x j)))

def intervalInterpolant_iff : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)
    (_hx : Function.Injective x) (f g : C(Set.Icc a b, 𝕂)),
    (g ∈ intervalPoly 𝕂 a b n ∧ ∀ j, g (x j) = f (x j)) ↔
      g = intervalInterpolant 𝕂 x f

def intervalInterpolant_reproduce : Prop :=
  ∀ (𝕂 : Type*) [RCLike 𝕂] {a b : ℝ} {n : ℕ} (x : Fin (n+1) → Set.Icc a b)
    (_hx : Function.Injective x) (f : C(Set.Icc a b, 𝕂)) (_hf : f ∈ intervalPoly 𝕂 a b n),
    intervalInterpolant 𝕂 x f = f

end Expected
end JointExpansions.AN13
