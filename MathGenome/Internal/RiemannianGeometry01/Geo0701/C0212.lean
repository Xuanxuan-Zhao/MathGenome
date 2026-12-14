import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0212
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.Schur
import Mathlib.LinearAlgebra.Dimension.RankNullity

set_option autoImplicit false

namespace Geo0701.C0212

open SmoothManifolds.TangentData

universe u

theorem schur : Specs.Geo0701.C0212.schurType.{u} := by
  intro n M _ _ S g C hC T hT hn k hk
  obtain ⟨k₀, h₀⟩ :=
    P202.Geometry.Schur.schur g C hC T hT hn (fun p => ⟨k p, hk p⟩)
  refine ⟨k₀, fun p => ?_⟩
  obtain ⟨_, hdim⟩ := SmoothManifolds.tangent_dimension S p
  have htwo : 1 < Module.finrank ℝ (TangentSpace S p) := by
    rw [hdim]
    exact lt_of_lt_of_le (by decide : 1 < 3) hn
  have hpos : 0 < Module.finrank ℝ (TangentSpace S p) := lt_trans Nat.zero_lt_one htwo
  obtain ⟨x, hx⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := TangentSpace S p)).mp hpos
  obtain ⟨y, hxy⟩ := exists_linearIndependent_pair_of_one_lt_finrank (R := ℝ) htwo hx
  exact (hk p x y hxy).symm.trans (h₀ p x y hxy)

end Geo0701.C0212
