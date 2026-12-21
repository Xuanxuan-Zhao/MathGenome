import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.ExpVariation
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C02.OperatorD
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.ExpDerivative
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open scoped ContDiff Manifold Interval

namespace GeoEleven

open Specs.GeoEleven.ExpDerivative

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Integrating the derivative of `exp ((t - 1) • A) (b t)` yields the
endpoint of the inhomogeneous equation with zero initial value. -/
private theorem variation_eq_integral (A : E →L[ℝ] E) (Y : E) (b : ℝ → E)
    (hzero : b 0 = 0) (hb : ∀ t, HasDerivAt b (Y - A (b t)) t) :
    b 1 = ∫ u in (0 : ℝ)..1, NormedSpace.exp ((-u) • A) Y := by
  let P (t : ℝ) := NormedSpace.exp ((t - 1) • A)
  have hP (t : ℝ) : HasDerivAt P (P t * A) t := by
    simpa only [P, Function.comp_def, one_smul] using
      (hasDerivAt_exp_smul_const A (t - 1)).scomp t
        ((hasDerivAt_id' t).sub_const 1)
  have hprod (t : ℝ) : HasDerivAt (fun s => P s (b s)) (P t Y) t := by
    convert (hP t).clm_apply (hb t) using 1
    change P t Y = P t (A (b t)) + P t (Y - A (b t))
    rw [← map_add]
    congr 1
    abel
  have hcont : Continuous (fun t => P t Y) :=
    (ContinuousLinearMap.apply ℝ E Y).continuous.comp <|
      continuous_iff_continuousAt.mpr fun t => (hP t).continuousAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hprod t) (hcont.intervalIntegrable 0 1)
  have hreflect := intervalIntegral.integral_comp_sub_left
    (fun u : ℝ => NormedSpace.exp ((-u) • A) Y) (a := 0) (b := 1) 1
  calc
    b 1 = P 1 (b 1) - P 0 (b 0) := by simp [P, hzero]
    _ = ∫ t in (0 : ℝ)..1, P t Y := hint.symm
    _ = ∫ u in (0 : ℝ)..1, NormedSpace.exp ((-u) • A) Y := by
      simpa only [P, neg_sub, sub_self, sub_zero] using hreflect

end

theorem leftTrivializedExpDerivative_eq_integral : integralType := by
  intro E G _ _ _ _ _ _ _ _ _ _ X Y
  let b : ℝ → E := fun t => ExpVariation.variationCoefficient (G := G) X Y (0, t)
  have hb := ExpVariation.variationODE (G := G) X Y
  have hend : b 1 = leftTrivializedDifferential (G := G) X Y :=
    ExpVariation.endpoint (G := G) X Y
  rw [← hend]
  exact variation_eq_integral (ad (G := G) X) Y b hb.1 hb.2

theorem leftTrivializedExpDerivative_eq_operatorD : seriesType := by
  intro E G _ _ _ _ _ _ _ _ _ _ X Y
  exact (leftTrivializedExpDerivative_eq_integral (G := G) X Y).trans
    (C02.operatorD_apply_eq_integral (ad (G := G) X) Y).symm

end GeoEleven
