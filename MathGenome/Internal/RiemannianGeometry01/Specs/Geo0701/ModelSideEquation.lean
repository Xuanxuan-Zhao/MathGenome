import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelHinge
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.TriangleData

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace Specs.Geo0701.ModelSideEquation

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.SpaceFormData P202.HyperboloidData P202.ModelPolarData P202.MetricData
  P202.ConnectionData P202.LeviCivitaData
open TriangleData Set

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The model equation for the side from `x` to `y`, using the chosen side
from `x` to the opposite vertex `o` for the initial angle. The perimeter
bound in extended reals is automatic when the comparison radius is infinite. -/
def SideEquation (k : ℝ) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) : Prop :=
  ∀ (o x y : M) (radial : Side g C x o) (side : Side g C x y),
    let L := side.length
    let a := radial.length
    let d := fun t => P202.CompleteExponentialData.lengthDistance g o (side.point t)
    let w := fun t => ModelFunctions.mValue k (d t)
    ∀ hL : 0 < L,
      ENNReal.ofReal ((a + L + d L) / 2) < ModelFunctions.bValue k →
      (∀ t ∈ Icc 0 L, ENNReal.ofReal (d t) < ModelFunctions.bValue k) ∧
      ContinuousOn w (Icc 0 L) ∧
      (∀ t ∈ Ioo 0 L, HasDerivAt (deriv w) (1 - k * w t) t) ∧
      (a = 0 → EqOn d id (Icc 0 L)) ∧
      (∀ ha : 0 < a,
        let β := includedAngle radial side ha hL
        HasDerivWithinAt d (-Real.cos β) (Icc 0 L) 0 ∧
        ∀ t ∈ Icc 0 L,
          w t = ModelFunctions.mValue k a +
            deriv (ModelFunctions.sValue k) a * ModelFunctions.mValue k t -
            ModelFunctions.sValue k a * ModelFunctions.sValue k t * Real.cos β)

def euclideanType : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ G : EuclideanModel n, G.Conclusion →
    SideEquation 0 G.metric G.connection

def sphericalType : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k : ℝ, 0 < k →
    ∀ (A : EuclideanModel (n + 1)) (B : SphericalModel n (Real.sqrt k)⁻¹ A),
      B.Conclusion → SideEquation k B.metric B.connection

def hyperbolicType : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k : ℝ, k < 0 →
    ∀ (S : SmoothManifold n .euclidean (Hyperboloid n (Real.sqrt (-k))⁻¹))
      (g : RiemannianMetric S) (C : Connection (tangentBundle S)),
      HasProjectionChart S → IsInduced g → IsLeviCivita g C →
        SideEquation k g C

end Specs.Geo0701.ModelSideEquation
