import Mathlib.Topology.MetricSpace.PiNat

namespace PC2D1.TOP01.Binary

abbrev X := ℕ → Bool

section
attribute [local instance] PiNat.dist

/-- The book numbers the first coordinate 1. Keep this metric local. -/
@[instance_reducible] noncomputable def metric : MetricSpace X :=
  MetricSpace.ofDistTopology (fun x y : X => dist x y / 2)
    (by intro x; rw [PiNat.dist_self, zero_div])
    (by intro x y; rw [PiNat.dist_comm x y])
    (by
      intro x y z
      rw [← add_div]
      exact div_le_div_of_nonneg_right (PiNat.dist_triangle x y z) (by norm_num))
    (by
      intro s
      rw [PiNat.isOpen_iff_dist]
      constructor
      · intro h x hx
        obtain ⟨r, hr, hs⟩ := h x hx
        exact ⟨r / 2, half_pos hr, fun y hy => hs y
          ((div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2)).mp hy)⟩
      · intro h x hx
        obtain ⟨r, hr, hs⟩ := h x hx
        exact ⟨r * 2, mul_pos hr (by norm_num), fun y hy =>
          hs y ((div_lt_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr hy)⟩)
    (by
      intro x y h
      exact PiNat.eq_of_dist_eq_zero x y ((div_eq_zero_iff.mp h).resolve_right (by norm_num)))
end

namespace Specs

def productTopology : Prop :=
  metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace X)

def clopen : Prop := ∀ (x : X) (k : ℕ), IsClopen (PiNat.cylinder x k)

def basis : Prop :=
  TopologicalSpace.IsTopologicalBasis
    {s : Set X | ∃ (x : X) (k : ℕ), s = PiNat.cylinder x k}

attribute [local instance] metric

def distance : Prop :=
  (∀ x : X, dist x x = 0) ∧
  ∀ x y : X, x ≠ y → dist x y = (1 / 2 : ℝ) ^ (PiNat.firstDiff x y + 1)

def ultrametric : Prop :=
  ∀ x y z : X, dist x z ≤ max (dist x y) (dist y z)

def ball : Prop :=
  ∀ (x : X) (k : ℕ) (y : X), y ∈ PiNat.cylinder x k →
    PiNat.cylinder x k = Metric.ball y ((1 / 2 : ℝ) ^ k)

end Specs
end PC2D1.TOP01.Binary
