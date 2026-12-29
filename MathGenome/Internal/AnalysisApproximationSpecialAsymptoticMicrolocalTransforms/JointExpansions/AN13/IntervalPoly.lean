import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.IntervalPoly
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.LinearAlgebra.Dimension.Constructions

namespace JointExpansions.AN13
open Polynomial
variable (𝕂 : Type*) [RCLike 𝕂] (a b : ℝ)

@[simp] theorem intervalRestrict_apply (p : 𝕂[X]) (x : Set.Icc a b) :
    intervalRestrict 𝕂 a b p x = p.eval (x.val : 𝕂) := rfl

theorem intervalRestrict_injective (hab : a < b) :
    Function.Injective (intervalRestrict 𝕂 a b) := by
  intro p q h
  apply p.eq_of_infinite_eval_eq q
  refine ((Set.Icc_infinite hab).image (RCLike.ofReal_injective (K := 𝕂)).injOn).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact DFunLike.congr_fun h ⟨x, hx⟩

theorem intervalPoly_bot : intervalPoly 𝕂 a b ⊥ = ⊥ := by
  have hz : degreeLE 𝕂 ⊥ = ⊥ := by
    ext p
    simp [mem_degreeLE]
  rw [intervalPoly, hz, Submodule.map_bot]

theorem intervalPoly_finrank (hab : a < b) (n : ℕ) :
    Module.finrank 𝕂 (intervalPoly 𝕂 a b n) = n + 1 := by
  rw [intervalPoly, ← (Submodule.equivMapOfInjective _
    (intervalRestrict_injective 𝕂 a b hab) (degreeLE 𝕂 n)).finrank_eq,
    ← degreeLT_succ_eq_degreeLE, (degreeLTEquiv 𝕂 (n + 1)).finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

theorem intervalPoly_span (n : ℕ) :
    intervalPoly 𝕂 a b n = Submodule.span 𝕂
      ((fun i : ℕ => intervalRestrict 𝕂 a b (X ^ i)) '' Set.Iic n) := by
  classical
  rw [intervalPoly, degreeLE_eq_span_X_pow, Submodule.map_span,
    Finset.coe_image, Set.image_image]
  have hr : (↑(Finset.range (n + 1)) : Set ℕ) = Set.Iic n := by
    ext i
    simp
  rw [hr]

end JointExpansions.AN13
