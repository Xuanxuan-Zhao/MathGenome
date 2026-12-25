import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_ForcedCube
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_RelativeTowers

/-!
The cubic incidence obstruction in GEO03-D03-04. Affine coordinates are
ratios in the frame chart. For a direction we use a nonzero pivot among
the first two homogeneous coordinates.
-/

namespace JointGeometry.CubeObstructionSpec

open D07.Ch15.StraightedgeCompass (InitialData origin unitPoint QuadraticTower)
open Specs.D07.Ch15.ConstructibleDefinition (coordinateFieldValue)
open Specs.JointGeometry.RelativeTowers (IsObtainableCoordinate)
open FramedArithmeticSpec (affinePoint)
open RealizationSpec
open ForcedCubeSpec (configuration)
open IntermediateField

/-- The finite fixed points of the framed configuration. -/
def initialData : InitialData where
  points := {origin, unitPoint, (1, 1)}
  finite_points := by simp
  origin_mem := by simp
  unitPoint_mem := by simp

/-- All affine coordinates of the finite starting set belong to the rational subfield. -/
def HasRationalCoordinates (P : InitialData) : Prop :=
  ∀ p ∈ P.points, p.1 ∈ (⊥ : IntermediateField ℚ ℝ) ∧
    p.2 ∈ (⊥ : IntermediateField ℚ ℝ)

def initialDataType := InitialData

def realRoot : Prop :=
  ∃ a : ℝ, a ^ 3 = 2

def rootDegree : Prop :=
  ∀ a : ℝ, a ^ 3 = 2 → IsIntegral ℚ a ∧ Module.finrank ℚ ℚ⟮a⟯ = 3

def realRealization : Prop :=
  ∃ r : Assignment ℝ (Fin 23) (Fin 28), IsRealization configuration r

def noRationalRealization : Prop :=
  ¬ ∃ r : Assignment ℚ (Fin 23) (Fin 28), IsRealization configuration r

def coordinateFieldEqBot : Prop :=
  ∀ P : InitialData, HasRationalCoordinates P → coordinateFieldValue P = ⊥

def initialDataRational : Prop :=
  HasRationalCoordinates initialData

/-- In all representatives of the fixed classes, the affine points give starting
points and the ideal points give rational projective directions. -/
def fixedPointsInChart : Prop :=
  ∀ (r : Assignment ℝ (Fin 23) (Fin 28)), IsRealization configuration r →
    ∀ q ∈ (configuration (F := ℝ)).fixedPoints,
      ∀ v : NonzeroCoordinates ℝ, pointOfCoordinates v = r.point q.1 →
        (v.val 2 ≠ 0 ∧ (v.val 0 / v.val 2, v.val 1 / v.val 2) ∈ initialData.points) ∨
        (v.val 2 = 0 ∧ ∃ j : Fin 2, v.val j.castSucc ≠ 0 ∧
          ∀ i : Fin 2, v.val i.castSucc / v.val j.castSucc ∈ (⊥ : IntermediateField ℚ ℝ))

def rootOutsideTowers : Prop :=
  ∀ a : ℝ, a ^ 3 = 2 → ¬ ∃ M : IntermediateField ℚ ℝ, QuadraticTower ⊥ M ∧ a ∈ M

/-- The same unobtainable affine coordinate is forced in every homogeneous
representative, including ones scaled by arbitrary nonzero real numbers. -/
def forcedCoordinateUnobtainable : Prop :=
  ∀ P : InitialData, HasRationalCoordinates P →
    ∀ (r : Assignment ℝ (Fin 23) (Fin 28)), IsRealization configuration r →
      ∃ a : ℝ, a ^ 3 = 2 ∧ r.point 4 = affinePoint (LinearEquiv.refl ℝ _) a 0 ∧
        ¬ IsObtainableCoordinate P a ∧
        ∀ v : NonzeroCoordinates ℝ, pointOfCoordinates v = r.point 4 →
          v.val 2 ≠ 0 ∧ v.val 0 / v.val 2 = a ∧ v.val 1 / v.val 2 = 0

end JointGeometry.CubeObstructionSpec
