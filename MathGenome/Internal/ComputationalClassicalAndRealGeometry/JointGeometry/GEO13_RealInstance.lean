import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_RCF
import Mathlib.Analysis.Real.Sqrt
import MathGenome.Internal.D07.Appendix.RealOddExtensions

namespace JointGeometry.GEO13

open Polynomial

/-- The actual real numbers are real closed. -/
instance instIsRealClosedReal : IsRealClosed ℝ :=
  IsRealClosed.of_linearOrderedField
    (fun {x} hx => ⟨Real.sqrt x, (Real.mul_self_sqrt hx).symm⟩)
    (fun {p} hp => D07.Appendix.RealOddExtensions.odd_polynomial_has_real_zero p hp)

/-- Condition 1 of GEO13-C01-02 for the specified order. -/
theorem isRealClosed_iff (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    IsRealClosed R ↔
      (∀ x : R, 0 < x → IsSquare x) ∧
      (∀ p : R[X], Odd p.natDegree → ∃ x : R, p.IsRoot x) := by
  constructor
  · intro h
    let _ : IsRealClosed R := h
    exact ⟨fun _ hx => IsRealClosed.nonneg_iff_isSquare.mp hx.le,
      fun _ hp => IsRealClosed.exists_isRoot_of_odd_natDegree hp⟩
  · rintro ⟨hsquare, hroot⟩
    refine IsRealClosed.of_linearOrderedField ?_ (fun {p} hp => hroot p hp)
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · exact IsSquare.zero
    · exact hsquare x hpos

private theorem le_iff_isSquare_sub {R : Type*} [Field R] [IsRealClosed R]
    [LinearOrder R] [IsStrictOrderedRing R] (x y : R) :
    x ≤ y ↔ IsSquare (y - x) :=
  sub_nonneg.symm.trans IsRealClosed.nonneg_iff_isSquare

/-- The linear order compatible with a real closed field is unique. -/
theorem linearOrder_eq_of_isRealClosed (R : Type*) [Field R] [IsRealClosed R]
    (A B : LinearOrder R)
    [hA : @IsStrictOrderedRing R _ A.toPartialOrder]
    [hB : @IsStrictOrderedRing R _ B.toPartialOrder] : A = B := by
  apply LinearOrder.ext
  intro x y
  exact (@le_iff_isSquare_sub R _ _ A hA x y).trans
    (@le_iff_isSquare_sub R _ _ B hB x y).symm

/-- A field embedding from a real closed field into any ordered field
preserves strict comparisons. -/
theorem strictMono_ringHom_of_isRealClosed {R K : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : R →+* K) :
    StrictMono f := by
  intro x y hxy
  have hsquare := (le_iff_isSquare_sub x y).mp hxy.le
  have hnonneg : 0 ≤ f (y - x) := (hsquare.map f).nonneg
  rw [map_sub, sub_nonneg] at hnonneg
  exact lt_of_le_of_ne hnonneg (fun heq => hxy.ne (f.injective heq))

end JointGeometry.GEO13
