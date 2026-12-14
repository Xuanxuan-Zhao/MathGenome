import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SobolevOrder
import MathGenome.Internal.LinearPDE.P201.Elliptic.InteriorH2
import MathGenome.Internal.LinearPDE.P201.Elliptic.WeakComparison

open Set TopologicalSpace MeasureTheory Filter P201Specs
open scoped Topology

namespace Geo0701.SobolevOrder

private theorem positivePart_test_add_mem {n : ℕ} (Ω : Domain n) (φ : Test ℝ Ω)
    (w : H ℝ Ω 1) (hw : ∀ᵐ x ∂domainMeasure Ω, hUnderlying Ω 1 w x ≤ 0) :
    Truncation.positivePart Ω (Truncation.testToH Ω φ + w) ∈ hZeroSubmodule ℝ Ω := by
  apply P201.InteriorH2.compactSupport_mem_hZero
  refine ⟨⟨tsupport φ, φ.hasCompactSupport⟩, φ.tsupport_subset, ?_⟩
  have hadd := Lp.coeFn_add (hUnderlying Ω 1 (Truncation.testToH Ω φ)) (hUnderlying Ω 1 w)
  have hpositive := P201.Truncation.positivePart_underlying Ω (Truncation.testToH Ω φ + w)
  rw [map_add] at hpositive
  filter_upwards [hw, hadd, hpositive, P201.Truncation.testToH_underlying Ω φ]
    with x hxw hxadd hxpositive hxφ hx
  have hzero : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
  rw [hxpositive, hxadd]
  simp only [Pi.add_apply, hxφ, hzero, zero_add]
  exact max_eq_right hxw

/-- The positive part respects the zero-boundary condition under a
nonpositive Sobolev perturbation. -/
theorem positivePart_add_mem : Specs.Geo0701.SobolevOrder.PositivePartAddMemStatement := by
  intro n Ω z w hw
  have hz : z.val ∈ closure (range (Truncation.testToH Ω)) :=
    P201.Truncation.hZero_eq_closure_test Ω ▸ z.property
  obtain ⟨a, ha, hlim⟩ := mem_closure_iff_seq_limit.mp hz
  have hlimPos : Tendsto (fun k => Truncation.positivePart Ω (a k + w)) atTop
      (𝓝 (Truncation.positivePart Ω (z.val + w))) :=
    (P201.Truncation.positivePart_continuous Ω).continuousAt.tendsto.comp
      (hlim.add tendsto_const_nhds)
  have hclosed : IsClosed (hZeroSubmodule ℝ Ω : Set (H ℝ Ω 1)) :=
    Submodule.isClosed_topologicalClosure _
  apply hclosed.mem_of_tendsto hlimPos
  exact Eventually.of_forall fun k => by
    obtain ⟨φ, hφ⟩ := ha k
    rw [← hφ]
    exact positivePart_test_add_mem Ω φ w hw

/-- Weak comparison for the homogeneous divergence-form equation. -/
theorem comparison : Specs.Geo0701.SobolevOrder.ComparisonStatement := by
  intro n hn Ω hΩ A hA lam hlam hEll u v z w huv hw hu hv
  apply P201.WeakComparison.comparison hn Ω hΩ A hA lam hlam hEll
    (fun _ => 0) (MemLp.zero') (Eventually.of_forall fun _ => le_rfl)
    (fun _ => 0) u v _ hu hv
  rw [huv]
  exact positivePart_add_mem Ω z w hw

end Geo0701.SobolevOrder
