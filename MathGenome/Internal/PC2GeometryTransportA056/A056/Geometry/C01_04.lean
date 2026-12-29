import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.C01_04
import Mathlib.Analysis.Convex.Cone.InnerDual

open scoped Pointwise RealInnerProductSpace
universe u
namespace A056.Geometry

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem dualCone_eq_neg_polarCone [FiniteDimensional ℝ V] (S : Set V) :
    dualCone S = -polarCone S := by
  ext y
  simp [dualCone, polarCone, inner_neg_left]

theorem polarCone_neg (S : Set V) : polarCone (-S) = dualCone S := by
  ext y
  constructor
  · intro h x hx
    have h' := h (-x) (by simpa using hx)
    simpa [inner_neg_right] using h'
  · intro h x hx
    have h' := h (-x) hx
    simpa [inner_neg_right] using h'

variable [FiniteDimensional ℝ V]

theorem dualCone_eq_innerDual (S : Set V) :
    dualCone S = (ProperCone.innerDual S : Set V) := by
  ext y
  constructor
  · intro h x hx
    change 0 ≤ ⟪x, y⟫
    rw [real_inner_comm]
    exact h x hx
  · intro h x hx
    rw [real_inner_comm]
    exact h hx

theorem dualCone_closedCone (S : Set V) :
    ∃ C : ProperCone ℝ V, dualCone S = (C : Set V) :=
  ⟨_, dualCone_eq_innerDual S⟩

theorem polarCone_closedCone (S : Set V) :
    ∃ C : ProperCone ℝ V, polarCone S = (C : Set V) := by
  simpa only [← polarCone_neg, neg_neg] using dualCone_closedCone (-S)

theorem dualCone_dualCone (S : Set V) :
    dualCone (dualCone S) = closure (PointedCone.hull ℝ S : Set V) := by
  rw [dualCone_eq_innerDual, dualCone_eq_innerDual]
  let K : ProperCone ℝ V := Submodule.closure (PointedCone.hull ℝ S)
  have hS : S ⊆ (K : Set V) := fun _ hx => subset_closure (show _ ∈ PointedCone.hull ℝ S from Submodule.subset_span hx)
  apply Set.Subset.antisymm
  · have h := ProperCone.innerDual_le_innerDual (ProperCone.innerDual_le_innerDual hS)
    rw [ProperCone.innerDual_innerDual] at h
    exact h
  · apply closure_minimal _ (ProperCone.isClosed _)
    apply Submodule.span_le.mpr
    intro x hx y hy
    change 0 ≤ ⟪y, x⟫
    rw [real_inner_comm]
    exact hy hx

theorem polarCone_polarCone (S : Set V) :
    polarCone (polarCone S) = closure (PointedCone.hull ℝ S : Set V) := by
  rw [← dualCone_dualCone, dualCone_eq_neg_polarCone S, ← polarCone_neg, neg_neg]

end A056.Geometry
