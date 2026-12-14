import MathGenome.Internal.RiemannianGeometry01.Geo0701.MetricContractions
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.GaussianTraceTwo
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Double metric contraction of a curvature tensor in dimension two. -/

namespace Geo0701.GaussianTraceTwo

open LinearMap (BilinForm)
open MetricTensorAlgebra MetricContractions

universe u

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

private theorem gramMatrix_det (g : BilinForm ℝ V) (hs : g.IsSymm)
    (b : Module.Basis (Fin 2) ℝ V) :
    (BilinForm.toMatrix b g).det =
      g (b 0) (b 0) * g (b 1) (b 1) - g (b 0) (b 1) ^ 2 := by
  rw [Matrix.det_fin_two]
  simp only [BilinForm.toMatrix_apply, hs.eq (b 1) (b 0), pow_two]

theorem gramDet_ne_zero (g : BilinForm ℝ V) (hg : g.Nondegenerate) (hs : g.IsSymm)
    (b : Module.Basis (Fin 2) ℝ V) :
    g (b 0) (b 0) * g (b 1) (b 1) - g (b 0) (b 1) ^ 2 ≠ 0 := by
  rw [← gramMatrix_det g hs b]
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (gramMatrix_isUnit g hg b)).ne_zero

theorem scalarCurvature_eq_two_mul_gaussianCurvature [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate) (hs : g.IsSymm)
    (L : CovariantFour V) (hL : IsAlgebraicCurvature L)
    (b : Module.Basis (Fin 2) ℝ V) :
    scalarCurvature g hg L = 2 * gaussianCurvature g L b := by
  let D := g (b 0) (b 0) * g (b 1) (b 1) - g (b 0) (b 1) ^ 2
  have hD : D ≠ 0 := gramDet_ne_zero g hg hs b
  have hinv : (BilinForm.toMatrix b g)⁻¹ =
      D⁻¹ • !![g (b 1) (b 1), -g (b 0) (b 1);
               -g (b 0) (b 1), g (b 0) (b 0)] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two, gramMatrix_det g hs b]
    simp only [BilinForm.toMatrix_apply, hs.eq (b 1) (b 0)]
    rfl
  have first_repeat (x z t : V) : L ![x, x, z, t] = 0 :=
    CharZero.eq_neg_self_iff.1 (hL.1 x x z t)
  have last_repeat (x y z : V) : L ![x, y, z, z] = 0 :=
    CharZero.eq_neg_self_iff.1 (hL.2.1 x y z z)
  have both_swap : L ![b 1, b 0, b 1, b 0] = L ![b 0, b 1, b 0, b 1] := by
    rw [hL.1 (b 0) (b 1) (b 1) (b 0), hL.2.1 (b 0) (b 1) (b 0) (b 1), neg_neg]
  change metricTrace g hg (ricci g hg L) = 2 * (L ![b 0, b 1, b 0, b 1] / D)
  rw [metricTrace_eq_sum_inverse g hg hs b]
  simp_rw [ricci_eq_sum_inverse g hg hs b]
  simp only [Fin.sum_univ_two, hinv, Matrix.smul_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, first_repeat,
    last_repeat, hL.1 (b 0) (b 1) (b 0) (b 1), hL.2.1 (b 0) (b 1) (b 0) (b 1),
    both_swap, mul_zero, zero_add, add_zero]
  field_simp [hD]
  ring

theorem gaussianCurvature_of_independent_pair [FiniteDimensional ℝ V]
    (hn : Module.finrank ℝ V = 2) (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hs : g.IsSymm) (L : CovariantFour V) (hL : IsAlgebraicCurvature L)
    (X Y : V) (hxy : LinearIndependent ℝ (![X, Y] : Fin 2 → V)) :
    g X X * g Y Y - g X Y ^ 2 ≠ 0 ∧
      2 * L ![X, Y, X, Y] / (g X X * g Y Y - g X Y ^ 2) = scalarCurvature g hg L := by
  let hcard : Fintype.card (Fin 2) = Module.finrank ℝ V := by
    rw [Fintype.card_fin, hn]
  let b := basisOfLinearIndependentOfCardEqFinrank hxy hcard
  have hb : ⇑b = (![X, Y] : Fin 2 → V) :=
    coe_basisOfLinearIndependentOfCardEqFinrank hxy hcard
  refine ⟨?_, ?_⟩
  · simpa only [hb, Matrix.cons_val_zero, Matrix.cons_val_one] using gramDet_ne_zero g hg hs b
  · have h := (scalarCurvature_eq_two_mul_gaussianCurvature g hg hs L hL b).symm
    change 2 * (L ![b 0, b 1, b 0, b 1] /
      (g (b 0) (b 0) * g (b 1) (b 1) - g (b 0) (b 1) ^ 2)) = scalarCurvature g hg L at h
    simpa only [hb, Matrix.cons_val_zero, Matrix.cons_val_one, mul_div_assoc] using h

theorem gaussianCurvature_basis_independent [FiniteDimensional ℝ V]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate) (hs : g.IsSymm)
    (L : CovariantFour V) (hL : IsAlgebraicCurvature L)
    (b b' : Module.Basis (Fin 2) ℝ V) :
    gaussianCurvature g L b = gaussianCurvature g L b' :=
  mul_left_cancel₀ (show (2 : ℝ) ≠ 0 by norm_num)
    ((scalarCurvature_eq_two_mul_gaussianCurvature g hg hs L hL b).symm.trans
      (scalarCurvature_eq_two_mul_gaussianCurvature g hg hs L hL b'))

end Geo0701.GaussianTraceTwo
