import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! Sphere representatives for integral homology in degree two (SC02). -/

noncomputable section

open CategoryTheory

universe u

namespace KTheoryFoundations.SphereHurewiczSpec

/-- The Euclidean unit two-sphere, lifted to the universe of the target spaces. -/
abbrev twoSphere : TopCat.{u} :=
  TopCat.of (ULift.{u} (P202.Cellular.Sphere 3))

/-- The first coordinate unit vector, used as the sphere's basepoint. -/
def sphereBasepoint : twoSphere.{u} :=
  ULift.up ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

/-- The image of 1 under the fixed orientation is a fundamental class of
the actual two-sphere. Every class is represented at every chosen basepoint. -/
def sphereRepresentatives : Prop :=
  ∃ orientation : ℤ ≃ₗ[ℤ] (TopologyModelSpec.integralHomology 2).obj twoSphere.{u},
    ∀ (X : TopCat.{u}) [P202.Cellular.CWStructure X] [SimplyConnectedSpace X]
      (x : X) (a : (TopologyModelSpec.integralHomology 2).obj X),
      ∃ f : TopologyModelSpec.BasedMap sphereBasepoint.{u} x,
        (TopologyModelSpec.integralHomology 2).map (TopCat.ofHom f.map) (orientation 1) = a

end KTheoryFoundations.SphereHurewiczSpec
