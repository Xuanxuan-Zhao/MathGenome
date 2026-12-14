import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.HarmonicReplacement
import MathGenome.Internal.RiemannianGeometry01.Geo0701.SobolevOrder
import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakDirichlet
import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakComparison

open Set TopologicalSpace MeasureTheory Filter P201Specs
open scoped ENNReal InnerProductSpace Matrix.Norms.Elementwise

namespace Geo0701.HarmonicReplacement

private theorem operator_test_eq {n : ℕ} (Ω : Domain n)
    (A : Dirichlet.MatrixField n) (u : H ℝ Ω 1) (φ : Test ℝ Ω) :
    (∫ x in Ω, inner ℝ (Dirichlet.matrixOperator (A x) (hGradient u x)) (gradient φ x)) =
      WeakComparison.testEnergy Ω A (fun _ => 0) u φ := by
  unfold WeakComparison.testEnergy
  apply integral_congr_ae
  filter_upwards [P201.Dirichlet.gradient_ae Ω u] with x hx
  have hCoord (i : Fin n) :
      (Dirichlet.matrixOperator (A x) (hGradient u x)) i =
        ∑ j, A x i j * hFirstDerivative u j x := by
    rw [hx]
    simp [Dirichlet.matrixOperator, Matrix.toEuclideanLin, Matrix.toLpLin,
      Matrix.mulVec, dotProduct]
  simp only [zero_mul, add_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hCoord,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem testEnergy_eq_form {n : ℕ} (Ω : Domain n)
    (A : Dirichlet.MatrixField n) (hA : MemLp A ∞ (domainMeasure Ω))
    (u : H ℝ Ω 1) (φ : Test ℝ Ω) :
    WeakComparison.testEnergy Ω A (fun _ => 0) u φ =
      ellipticEnergyForm Ω A u (Truncation.testToH Ω φ) := by
  rw [← P201.WeakComparison.energy_test Ω A hA (fun _ => 0) MemLp.zero']
  simp [WeakComparison.energy]

/-- Solve the homogeneous equation in the affine Sobolev class and compare
with zero and the given supersolution. -/
theorem exists_replacement : Specs.Geo0701.HarmonicReplacement.ExistsReplacementStatement := by
  intro n hn p r _ Ω A hA lam hlam hEll hSym u w hu hw hOrder
  have hBound : Bornology.IsBounded (Ω : Set (Space n)) := Metric.isBounded_ball
  obtain ⟨_, z, hz, _⟩ :=
    P201.Dirichlet.symmetric_energy hn Ω hBound A hA lam hlam hEll hSym 0 w
  let h : H ℝ Ω 1 := w + z.val
  have hTest (φ : Test ℝ Ω) : WeakComparison.testEnergy Ω A (fun _ => 0) h φ = 0 := by
    have hMem : Truncation.testToH Ω φ ∈ hZeroSubmodule ℝ Ω := by
      change Truncation.testToH Ω φ ∈ (hZeroSubmodule ℝ Ω : Set (H ℝ Ω 1))
      rw [P201.Truncation.hZero_eq_closure_test]
      exact subset_closure ⟨φ, rfl⟩
    rw [testEnergy_eq_form Ω A hA]
    exact (hz ⟨Truncation.testToH Ω φ, hMem⟩).trans (zero_apply _)
  have hSub : WeakComparison.Subsolution Ω A (fun _ => 0) (fun _ => 0) h :=
    fun φ _ => (hTest φ).le
  have hSuper : WeakComparison.Supersolution Ω A (fun _ => 0) (fun _ => 0) h :=
    fun φ _ => (hTest φ).ge
  have hZero : WeakComparison.Subsolution Ω A (fun _ => 0) (fun _ => 0) 0 := by
    intro φ _
    rw [testEnergy_eq_form Ω A hA]
    change P201.ellipticEnergyForm Ω A 0 (Truncation.testToH Ω φ) ≤ 0
    rw [← P201.Dirichlet.form_apply Ω A hA]
    simp
  have hNegW : ∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 (-w) x ≤ 0 := by
    rw [map_neg]
    filter_upwards [Lp.coeFn_neg (hUnderlying Ω 1 w), hOrder] with x hx hwx
    rw [hx, Pi.neg_apply]
    exact neg_nonpos.mpr hwx.1
  have hWSubU : ∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 (w - u) x ≤ 0 := by
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (hUnderlying Ω 1 w) (hUnderlying Ω 1 u), hOrder]
      with x hx hwx
    rw [hx, Pi.sub_apply]
    exact sub_nonpos.mpr hwx.2
  have hLower := Geo0701.SobolevOrder.comparison hn Ω hBound A hA lam hlam hEll
    0 h (-z) (-w) (by simp [h, add_comm]) hNegW hZero hSuper
  have hUpper := Geo0701.SobolevOrder.comparison hn Ω hBound A hA lam hlam hEll
    h u z (w - u) (by dsimp [h]; abel) hWSubU hSub hu
  refine ⟨h, z, rfl, ?_, ?_, ?_⟩
  · intro φ
    rw [operator_test_eq Ω A h φ, hTest φ]
    simp
  · rw [map_zero] at hLower
    filter_upwards [hLower, hUpper, Lp.coeFn_zero ℝ 2 (domainMeasure Ω)] with x hl hh hx
    exact ⟨by simpa only [hx, Pi.zero_apply] using hl, hh⟩
  · intro hEq
    have hwEq : w = -z.val := eq_neg_of_add_eq_zero_left hEq
    apply hw
    rw [hwEq]
    exact (hZeroSubmodule ℝ Ω).neg_mem z.property

end Geo0701.HarmonicReplacement
