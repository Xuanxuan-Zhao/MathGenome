import Mathlib.Topology.MetricSpace.Defs

namespace Geo05

/-- A copy of `X` at the positive distance scale `r`. -/
structure Scaled (X : Type*) (r : ℝ) (_hr : 0 < r) where
  unscaled : X

namespace Scaled

/-- The canonical correspondence of points, including the choice of basepoint. -/
def equiv (X : Type*) (r : ℝ) (hr : 0 < r) : X ≃ Scaled X r hr where
  toFun x := ⟨x⟩
  invFun := unscaled
  left_inv _ := rfl
  right_inv x := by cases x; rfl

noncomputable instance instMetricSpace {X : Type*} [MetricSpace X] {r : ℝ} {hr : 0 < r} :
    MetricSpace (Scaled X r hr) where
  dist x y := dist x.unscaled y.unscaled / r
  dist_self x := by rw [dist_self, zero_div]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← add_div]
    exact (div_le_div_iff_of_pos_right hr).2 (dist_triangle x.unscaled y.unscaled z.unscaled)
  eq_of_dist_eq_zero := by
    rintro ⟨x⟩ ⟨y⟩ h
    change dist x y / r = 0 at h
    have hxy : x = y := dist_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right hr.ne')
    cases hxy
    rfl

end Scaled
end Geo05

namespace Specs.Geo05.ScaleMetric
universe u

open _root_.Geo05

def metricType : Type (u + 1) :=
  ∀ (X : Type u) [MetricSpace X] (r : ℝ) (hr : 0 < r), MetricSpace (Scaled X r hr)

noncomputable def metricValue : metricType :=
  fun _ _ _ _ => Scaled.instMetricSpace

def distType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} {hr : 0 < r} (x y : Scaled X r hr),
    dist x y = dist x.unscaled y.unscaled / r

def distEquivType : Prop :=
  ∀ {X : Type u} [MetricSpace X] {r : ℝ} (hr : 0 < r) (x y : X),
    dist (Scaled.equiv X r hr x) (Scaled.equiv X r hr y) = dist x y / r

end Specs.Geo05.ScaleMetric
