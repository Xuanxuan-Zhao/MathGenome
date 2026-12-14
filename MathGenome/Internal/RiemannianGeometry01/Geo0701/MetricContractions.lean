import MathGenome.Internal.RiemannianGeometry01.Geo0701.MetricTensorAlgebra
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricContractions
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Basis.SMul
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Tactic.NormNum

/-! Inverse-metric contractions and signed orthonormal bases for C02.13. -/

namespace Geo0701.MetricContractions

open LinearMap (BilinForm)
open MetricTensorAlgebra
open scoped BigOperators

universe u v

variable {V : Type u} [AddCommGroup V] [Module ℝ V]

theorem gramMatrix_isUnit {ι : Type v} [Fintype ι] [DecidableEq ι]
    (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (b : Module.Basis ι ℝ V) : IsUnit (BilinForm.toMatrix b g) :=
  (Matrix.isUnit_iff_isUnit_det _).2 <| isUnit_iff_ne_zero.2 <|
    (BilinForm.nondegenerate_iff_det_ne_zero b).1 hg

/-- In dual-basis coordinates, a bilinear form as a linear map has its
second argument in the row position. -/
private theorem toMatrix_toDual_apply {ι : Type v} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ V) (S : BilinForm ℝ V)
    (i j : ι) : LinearMap.toMatrix b b.dualBasis S i j = S (b j) (b i) := by
  rw [LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr]

variable [FiniteDimensional ℝ V]
variable {ι : Type v} [Fintype ι] [DecidableEq ι]

theorem metricTrace_eq_sum_inverse (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hs : g.IsSymm) (b : Module.Basis ι ℝ V) (S : BilinForm ℝ V) :
    metricTrace g hg S = ∑ i, ∑ j, ((BilinForm.toMatrix b g)⁻¹) i j * S (b i) (b j) := by
  have hflat : LinearMap.toMatrix b b.dualBasis g = BilinForm.toMatrix b g := by
    ext i j
    rw [toMatrix_toDual_apply, BilinForm.toMatrix_apply, hs.eq]
  have hcomp : (sharp g hg).toLinearMap.comp g = LinearMap.id := by
    ext x
    exact (g.toDual hg).symm_apply_apply x
  have hsharp : LinearMap.toMatrix b.dualBasis b (sharp g hg).toLinearMap =
      (BilinForm.toMatrix b g)⁻¹ := by
    symm
    apply Matrix.inv_eq_left_inv
    rw [← hflat, ← LinearMap.toMatrix_comp, hcomp, LinearMap.toMatrix_id]
  change LinearMap.trace ℝ V ((sharp g hg).toLinearMap.comp S) = _
  rw [LinearMap.trace_eq_matrix_trace ℝ b, LinearMap.toMatrix_comp b b.dualBasis b, hsharp]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, toMatrix_toDual_apply]

theorem contract_eq_sum_inverse (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hs : g.IsSymm) (b : Module.Basis ι ℝ V) (p : SlotPlacement)
    (L : CovariantFour V) (y t : V) :
    contract g hg p L y t = ∑ i, ∑ j, ((BilinForm.toMatrix b g)⁻¹) i j *
      L ((Sum.elim ![y, t] ![b i, b j]) ∘ p.symm) := by
  rw [contract_apply, metricTrace_eq_sum_inverse g hg hs b]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (_ * ·) (contractionSlices_apply p L ![y, t] ![b i, b j])

theorem ricci_eq_sum_inverse (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hs : g.IsSymm) (b : Module.Basis ι ℝ V) (L : CovariantFour V) (y t : V) :
    ricci g hg L y t = ∑ i, ∑ j, ((BilinForm.toMatrix b g)⁻¹) i j *
      L ![b i, y, b j, t] := by
  change contract g hg ricciSlots L y t = _
  rw [contract_apply, metricTrace_eq_sum_inverse g hg hs b]
  simp only [ricciSlice_apply]

theorem exists_signedOrthonormalBasis (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (hs : g.IsSymm) :
    ∃ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V)
      (ε : Fin (Module.finrank ℝ V) → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i j, g (b i) (b j) = if i = j then ε i else 0 := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b, hb⟩ := BilinForm.exists_orthogonal_basis (B := g) ⟨fun x y => hs.eq x y⟩
  let d := fun i => g (b i) (b i)
  have hd : ∀ i, d i ≠ 0 := by
    intro i hi
    refine b.ne_zero i ?_
    have hrow : g (b i) = 0 := b.ext fun j => by
      by_cases hij : i = j
      · subst j
        exact hi
      · exact hb hij
    exact hg.1 (b i) (fun x => LinearMap.congr_fun hrow x)
  let a := fun i => Real.sqrt |d i|
  have ha : ∀ i, a i ^ 2 = |d i| := fun i => Real.sq_sqrt (abs_nonneg _)
  have ha₀ : ∀ i, a i ≠ 0 := fun i => Real.sqrt_ne_zero'.2 (abs_pos.2 (hd i))
  let w : Fin (Module.finrank ℝ V) → ℝˣ := fun i => (Units.mk0 (a i) (ha₀ i))⁻¹
  let ε := fun i => if 0 < d i then (1 : ℝ) else -1
  refine ⟨b.unitsSMul w, ε, fun i => ?_, fun i j => ?_⟩
  · by_cases hp : 0 < d i <;> simp [ε, hp]
  · rw [Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply]
    change g ((a i)⁻¹ • b i) ((a j)⁻¹ • b j) = _
    rw [BilinForm.smul_left, BilinForm.smul_right]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      change (a i)⁻¹ * ((a i)⁻¹ * d i) = ε i
      rw [← mul_assoc, ← pow_two, inv_pow, ha]
      change |d i|⁻¹ * d i = (if 0 < d i then 1 else -1)
      rcases lt_or_gt_of_ne (hd i) with hn | hp
      · rw [ite_eq_right (not_lt_of_ge hn.le), abs_of_neg hn, inv_neg, neg_mul,
          inv_mul_cancel₀ (hd i)]
      · rw [ite_eq_left hp, abs_of_pos hp, inv_mul_cancel₀ (hd i)]
    · rw [ite_eq_right hij, hb hij, mul_zero, mul_zero]

theorem metricTrace_eq_sum_signed (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (S : BilinForm ℝ V) : metricTrace g hg S = ∑ i, ε i * S (b i) (b i) := by
  have hgram : BilinForm.toMatrix b g = Matrix.diagonal ε := by
    ext i j
    rw [BilinForm.toMatrix_apply, Matrix.diagonal_apply, hb]
  have hs : g.IsSymm :=
    (BilinForm.isSymm_toMatrix_iff_isSymm b).1 (hgram ▸ Matrix.isSymm_diagonal _)
  have hinv : (Matrix.diagonal ε)⁻¹ = Matrix.diagonal ε := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal]
    have hsq : (fun i => ε i * ε i) = fun _ => 1 := by
      funext i
      rcases hε i with hi | hi <;> simp [hi]
    rw [hsq, Matrix.diagonal_one]
  rw [metricTrace_eq_sum_inverse g hg hs b, hgram, hinv]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.diagonal_apply, ite_mul]

theorem ricci_eq_sum_signed (g : BilinForm ℝ V) (hg : g.Nondegenerate)
    (b : Module.Basis ι ℝ V) (ε : ι → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hb : ∀ i j, g (b i) (b j) = if i = j then ε i else 0)
    (L : CovariantFour V) (y t : V) :
    ricci g hg L y t = ∑ i, ε i * L ![b i, y, b i, t] := by
  change contract g hg ricciSlots L y t = _
  rw [contract_apply, metricTrace_eq_sum_signed g hg b ε hε hb]
  simp only [ricciSlice_apply]

end Geo0701.MetricContractions
