import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.PlaneData

noncomputable section
open scoped InnerProductSpace
namespace A056

namespace PlaneData

abbrev G := A056.G
abbrev planeSubspace {n m : ℕ} (V : G n m) := A056.planeSubspace V
abbrev perpProj {n m : ℕ} (V : G n m) := A056.perpProj V
abbrev X {n m : ℕ} (x : E n) (V : G n m) (s : ℝ) := A056.X x V s

end PlaneData

variable {n m : ℕ}

theorem plane_dist (V W : G n m) : dist V W = ‖V.val - W.val‖ :=
  dist_eq_norm V.val W.val

theorem plane_projection (V : G n m) : V.val = (planeSubspace V).starProjection :=
  (isStarProjection_iff_eq_starProjection_range.mp V.property.1).choose_spec

theorem plane_perp_projection (V : G n m) :
    perpProj V = (planeSubspace V)ᗮ.starProjection := by
  rw [Submodule.starProjection_orthogonal', ← plane_projection]
  rfl

theorem plane_exists (U : Submodule ℝ (E n)) (h : Module.finrank ℝ U = m) :
    ∃ V : G n m, planeSubspace V = U :=
  ⟨⟨U.starProjection, isStarProjection_starProjection, by rw [U.range_starProjection, h]⟩,
    U.range_starProjection⟩

theorem plane_dim_le (V : G n m) : m ≤ n := by
  simpa only [V.property.2, E, finrank_euclideanSpace_fin] using
    V.val.range.finrank_le

end A056
