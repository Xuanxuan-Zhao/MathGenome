import MathGenome.Internal.Specs.D07.Ch15.NormalClosureCriterion

/-!
The relative constructibility criteria of GEO03-D03-01. The shared initial
data are a finite set containing (0,0) and (1,0), and the base field
adjoins both coordinate projections. The shared geometric predicates
quantify over finite intersection histories. The quadratic towers are
chains of real subfields, with zero steps allowed and each extension
required to be finite of degree at most two.
-/

namespace Specs.JointGeometry.RelativeTowers

open D07.Ch15.StraightedgeCompass
open Specs.D07.Ch15.ConstructibleDefinition
open IntermediateField

universe v

/-- A scalar occurs as either coordinate of a point reached from the initial data. -/
def IsObtainableCoordinate (P : InitialData) (a : ℝ) : Prop :=
  ∃ p : Point, isConstructibleValue P p ∧ (p.1 = a ∨ p.2 = a)

def ProjectionAxisCriterion : Prop :=
  ∀ (P : InitialData) (a : ℝ),
    IsObtainableCoordinate P a ↔ isConstructibleRealValue P a

def AxisCoordinateCriterion : Prop :=
  ∀ (P : InitialData) (a : ℝ),
    isConstructibleRealValue P a ↔
      ∃ M : IntermediateField ℚ ℝ, QuadraticTower (coordinateFieldValue P) M ∧ a ∈ M

def ObtainableCoordinateCriterion : Prop :=
  ∀ (P : InitialData) (a : ℝ),
    IsObtainableCoordinate P a ↔
      ∃ M : IntermediateField ℚ ℝ, QuadraticTower (coordinateFieldValue P) M ∧ a ∈ M

def CommonTowerCriterion : Prop :=
  ∀ (P : InitialData) (a b : ℝ),
    (isConstructibleRealValue P a ∧ isConstructibleRealValue P b) ↔
      ∃ M : IntermediateField ℚ ℝ, QuadraticTower (coordinateFieldValue P) M ∧ a ∈ M ∧ b ∈ M

def PointCriterion : Prop :=
  ∀ (P : InitialData) (p : Point),
    isConstructibleValue P p ↔
      ∃ M : IntermediateField ℚ ℝ, QuadraticTower (coordinateFieldValue P) M ∧ p.1 ∈ M ∧ p.2 ∈ M

/-- The normal closure is taken in an algebraic closure of the base field. -/
def NormalClosureCriterion : Prop :=
  ∀ (P : InitialData) (a : ℝ), IsIntegral (coordinateFieldValue P) a →
    ∀ (Ω : Type v) [Field Ω] [Algebra (coordinateFieldValue P) Ω]
      [IsAlgClosure (coordinateFieldValue P) Ω],
      IsObtainableCoordinate P a ↔
        ∃ n : ℕ, Module.finrank (coordinateFieldValue P)
          (normalClosure (coordinateFieldValue P) (coordinateFieldValue P)⟮a⟯ Ω) = 2 ^ n

/-- Constructibility forces algebraicity and power-of-two simple degree over the full base. -/
def NecessaryDegree : Prop :=
  ∀ (P : InitialData) (a : ℝ), isConstructibleRealValue P a →
    IsIntegral (coordinateFieldValue P) a ∧
      ∃ n : ℕ, Module.finrank (coordinateFieldValue P) (coordinateFieldValue P)⟮a⟯ = 2 ^ n

/-- Power-of-two simple degree is insufficient already at degree four over ℚ. -/
def DegreeFourCounterexample : Prop :=
  ∃ a : ℝ, IsIntegral ℚ a ∧ Module.finrank ℚ ℚ⟮a⟯ = 4 ∧
    ¬ ∃ M : IntermediateField ℚ ℝ, QuadraticTower ⊥ M ∧ a ∈ M

end Specs.JointGeometry.RelativeTowers
