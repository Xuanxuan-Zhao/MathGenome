import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_SphericalTriangle
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RoundMinimizers
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The minor sides and the side trigonometry of GEO03-C05-02. -/
set_option autoImplicit false

noncomputable section

namespace JointGeometry.SphericalSidesSpecs.Expected

open JointGeometry.SpaceFormSpecs JointGeometry.SphericalTriangleSpecs
open JointGeometry.RoundModelSpecs (IsRound)
open P202.SpaceFormData (E EuclideanModel SphericalModel)
open P202.GeodesicData (Phase)

def open_hemisphereType : Prop :=
  ∀ T : Triangle, ∃ w : E 3, ‖w‖ = 1 ∧
    (∀ i, 0 < sphereDot (n := 2) w (T.vertex i).val) ∧
    ∀ x ∈ region T, 0 < sphereDot (n := 2) w x.val

def sideLength_boundsType : Prop :=
  ∀ (T : Triangle) (i : Fin 3), 0 < sideLength T i ∧ sideLength T i < Real.pi

def angle_boundsType : Prop :=
  ∀ (T : Triangle) (i : Fin 3), 0 < angle T i ∧ angle T i < Real.pi

def sideTangent_formulaType : Prop :=
  ∀ (T : Triangle) (i j : Fin 3), i ≠ j →
    let θ := Real.arccos (sphereDot (n := 2) (T.vertex i).val (T.vertex j).val)
    sideTangent T i j = (Real.sin θ)⁻¹ • ((T.vertex j).val - Real.cos θ • (T.vertex i).val)

def side_is_minor_arcType : Prop :=
  ∀ {A : EuclideanModel 3} {B : SphericalModel 2 1 A}, IsRound B →
    ∀ (T : Triangle) (i : Fin 3),
      let p := T.vertex (i + 1)
      let q := T.vertex (i + 2)
      let L := sideLength T i
      ∃ γ : ℝ → Phase B.manifold,
        IsCompleteUnitSpeedGeodesic (sphereMetric B) B.connection γ ∧
        IsUnitSpeedMinimizingSegment (sphereMetric B) B.connection p q L γ ∧
        B.ambientVector (γ 0).1 (γ 0).2 = sideTangent T (i + 1) (i + 2) ∧
        side T i = (fun t => (γ t).1) '' Set.Icc 0 L

def side_cosine_lawType : Prop :=
  ∀ (T : Triangle) (i : Fin 3),
    Real.cos (sideLength T i) =
      Real.cos (sideLength T (i + 1)) * Real.cos (sideLength T (i + 2)) +
      Real.sin (sideLength T (i + 1)) * Real.sin (sideLength T (i + 2)) *
        Real.cos (angle T i)

def determinant_sineType : Prop :=
  ∀ (T : Triangle) (i : Fin 3),
    |Matrix.det (fun j k => (T.vertex j).val k)| =
      Real.sin (sideLength T (i + 1)) * Real.sin (sideLength T (i + 2)) *
        Real.sin (angle T i)

def sine_lawType : Prop :=
  ∀ (T : Triangle) (i j : Fin 3),
    Real.sin (angle T i) / Real.sin (sideLength T i) =
      Real.sin (angle T j) / Real.sin (sideLength T j)

end JointGeometry.SphericalSidesSpecs.Expected
