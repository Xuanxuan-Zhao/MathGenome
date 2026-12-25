import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_AlgebraicDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RealInstance

namespace JointGeometry

open Polynomial

/-- The inherited order makes the canonical field inclusion strictly monotone. -/
theorem RealAlgebraic.strictMono_algebraMap :
    StrictMono (algebraMap RealAlgebraic ℝ) := by
  intro x y hxy
  exact hxy

private theorem mem_realAlgebraic_of_aeval_eq_zero {p : RealAlgebraic[X]} {y : ℝ}
    (hp : p ≠ 0) (hy : aeval y p = 0) : y ∈ algebraicClosure ℚ ℝ :=
  mem_algebraicClosure_iff.mpr
    ((show IsAlgebraic RealAlgebraic y from ⟨p, hp, hy⟩).restrictScalars ℚ)

/-- The ordered field of real algebraic numbers is real closed. -/
instance instIsRealClosedRealAlgebraic : IsRealClosed RealAlgebraic := by
  refine IsRealClosed.of_linearOrderedField ?_ ?_
  · intro x hx
    have hxReal : 0 ≤ (x : ℝ) := hx
    obtain ⟨y, hy⟩ := IsRealClosed.nonneg_iff_isSquare.mp hxReal
    have hp : (X ^ 2 - C x : RealAlgebraic[X]) ≠ 0 :=
      (monic_X_pow_sub_C x (by decide : 2 ≠ 0)).ne_zero
    have hyAlg : y ∈ algebraicClosure ℚ ℝ :=
      mem_realAlgebraic_of_aeval_eq_zero hp (by simp [pow_two, ← hy])
    exact ⟨⟨y, hyAlg⟩, Subtype.ext hy⟩
  · intro p hp
    have hpNe : p ≠ 0 := by
      rintro rfl
      simp at hp
    have hf : Function.Injective (algebraMap RealAlgebraic ℝ) :=
      (algebraMap RealAlgebraic ℝ).injective
    have hLeading : algebraMap RealAlgebraic ℝ p.leadingCoeff ≠ 0 :=
      (map_ne_zero_iff _ hf).mpr (leadingCoeff_ne_zero.mpr hpNe)
    have hpReal : Odd (p.map (algebraMap RealAlgebraic ℝ)).natDegree := by
      rwa [natDegree_map_of_leadingCoeff_ne_zero _ hLeading]
    obtain ⟨y, hy⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree hpReal
    have hyEval : aeval y p = 0 := by
      simpa only [IsRoot, eval_map, aeval_def] using hy
    let root : RealAlgebraic := ⟨y, mem_realAlgebraic_of_aeval_eq_zero hpNe hyEval⟩
    exact ⟨root, isRoot_of_aeval_algebraMap_eq_zero hyEval⟩

end JointGeometry
