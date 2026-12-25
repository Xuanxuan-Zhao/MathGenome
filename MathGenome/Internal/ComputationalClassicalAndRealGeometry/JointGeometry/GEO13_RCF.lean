import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_RCF

namespace JointGeometry.GEO13

open Polynomial

universe u v

noncomputable section

/-- The field `R(i)` when `R` is ordered, with the standard `R`-algebra map
of the polynomial quotient. -/
abbrev AdjoinI (R : Type u) [Field R] : Type u :=
  Specs.JointGeometry.GEO13_RCF.AdjoinI R

/-- The adjoined square root of `-1`. -/
abbrev i (R : Type u) [Field R] : AdjoinI R :=
  Specs.JointGeometry.GEO13_RCF.i R

@[simp]
theorem i_sq (R : Type u) [Field R] : i R ^ 2 = -1 := by
  apply eq_neg_of_add_eq_zero_left
  let p := Specs.JointGeometry.GEO13_RCF.imaginaryPolynomial R
  have h := AdjoinRoot.eval₂_root p
  change ((X : R[X]) ^ 2 + C 1).eval₂ (AdjoinRoot.of p) (i R) = 0 at h
  rwa [eval₂_add, eval₂_X_pow, eval₂_C, map_one] at h

/-- The ordered algebraic extension given by `algebraMap F R` is a real closure. -/
abbrev IsRealClosure (F : Type u) (R : Type v)
    [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Algebra F R] : Prop :=
  Specs.JointGeometry.GEO13_RCF.IsRealClosure F R

/-- The topology on finite coordinate spaces over a field with the order topology. -/
abbrev coordinateTopology (F : Type u) [Preorder F] (n : ℕ) :
    TopologicalSpace (Fin n → F) :=
  Specs.JointGeometry.GEO13_RCF.coordinateTopology F n

end

end JointGeometry.GEO13
