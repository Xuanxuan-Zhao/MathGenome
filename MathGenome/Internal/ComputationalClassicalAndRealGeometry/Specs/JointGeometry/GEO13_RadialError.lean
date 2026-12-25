import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Strata
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Dimension

namespace Specs.JointGeometry.GEO13_RadialError

open Set Filter GEO13_OMin GEO13_Strata GEO13_Dimension
open scoped Topology InnerProductSpace

universe v w

noncomputable section

local notation "Coords" => fun n : ℕ => Fin n → ℝ

/-- The projection onto the horizontal affine plane in an orthogonal splitting. -/
def flatProjection {n d k : ℕ} (a : Coords n)
    (e : (Fin d ⊕ Fin k → ℝ) ≃L[ℝ] Coords n) (x : Coords n) : Coords n :=
  a + e (Sum.elim (e.symm (x - a) ∘ Sum.inl) 0)

/-- The length of the normal projection of the unit radial direction. -/
def radialError {n : ℕ} (S : Set (Coords n)) (x z : Coords n) : ℝ :=
  ‖(embeddedTangentSpace S x)ᗮ.starProjection (secantDirection x z)‖

/-- The radial faults on an open flat patch form a definable locus of strictly
smaller dimension, measured in coordinates on the plane. The two summands of
the splitting parametrize the plane and its orthogonal complement. -/
def radialErrorStatement : Prop :=
  ∀ {n d k dS p : ℕ} (E : Expansion.{0,v,w} ℝ), IsOMinimal E →
    ∀ (S : Set (Coords n)), IsDefinableManifold E p dS S →
    ∀ (a : Coords n) (e : (Fin d ⊕ Fin k → ℝ) ≃L[ℝ] Coords n),
    (∀ (y : Coords d) (z : Coords k),
      ⟪toEuclidean n (e (Sum.elim y 0)), toEuclidean n (e (Sum.elim 0 z))⟫_ℝ = 0) →
    ∀ (U : Set (Coords d)), Definable E U → IsOpen U →
    (∀ y ∈ U, a + e (Sum.elim y 0) ∉ S) →
    let B := {y ∈ U | ¬ Tendsto (fun x => radialError S x (flatProjection a e x))
      (𝓝[S] (a + e (Sum.elim y 0))) (𝓝 0)}
    Definable E B ∧ intrinsicDimension E B < (d : WithBot ℕ)

end

end Specs.JointGeometry.GEO13_RadialError
