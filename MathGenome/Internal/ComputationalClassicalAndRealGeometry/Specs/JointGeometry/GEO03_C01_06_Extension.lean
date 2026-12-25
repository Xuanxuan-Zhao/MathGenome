import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

namespace JointGeometry.Specs.GEO03

/-- Equal corresponding edge lengths extend to an ambient affine isometric equivalence
in equal finite dimension. -/
def ExistsAffineIsometryEquivOfSimplexDistEq : Prop :=
  ∀ {V W P Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    [MetricSpace P] [NormedAddTorsor V P] [MetricSpace Q] [NormedAddTorsor W Q]
    {n : ℕ} (p : Affine.Simplex ℝ P n) (q : Affine.Simplex ℝ Q n),
    Module.finrank ℝ V = Module.finrank ℝ W →
    (∀ i j, dist (p.points i) (p.points j) = dist (q.points i) (q.points j)) →
    ∃ e : P ≃ᵃⁱ[ℝ] Q, ∀ i, e (p.points i) = q.points i

end JointGeometry.Specs.GEO03
