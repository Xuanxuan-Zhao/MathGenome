import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Geo05.KSplitPlane

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The coefficients of the vertices P and X on the labelled edges PX and XZ.
The remaining coefficient, belonging to Z, is (1-a-b). -/
def Outer (a b : ℝ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1 ∧ a * (1 - a - b) = 0

/-- Barycentric evaluation in a triangle with vertices P, X, Z. -/
noncomputable def point (P X Z : Plane) (a b : ℝ) : Plane :=
  Z + (a • (P - Z) + b • (X - Z))

/-- Distance comparison for two labelled outer points in one small model. -/
def SameSideSpec : Prop :=
  ∀ (P X Z P' X' Z' : Plane),
    dist P' X' = dist P X →
    dist X' Z' = dist X Z →
    dist P' Z' ≤ dist P Z →
    ∀ (a b d e : ℝ), Outer a b → Outer d e →
      dist (point P' X' Z' a b) (point P' X' Z' d e) ≤
        dist (point P X Z a b) (point P X Z d e)

/-- Comparison across the common side. The balance equation locates Z on XY
at distances u from X and v from Y. The common fraction is measured from Z
toward P in both small models. -/
def OppositeSidesSpec : Prop :=
  ∀ (P X Y Z P₁ X₁ Z₁ P₂ Y₂ Z₂ : Plane) (u v m : ℝ),
    0 < u → 0 < v →
    dist X Z = u → dist Y Z = v →
    v • (X - Z) + u • (Y - Z) = 0 →
    dist P₁ X₁ = dist P X → dist X₁ Z₁ = u →
    dist P₂ Y₂ = dist P Y → dist Y₂ Z₂ = v →
    dist P₁ Z₁ = m → dist P₂ Z₂ = m → m ≤ dist P Z →
    ∀ (a b d e : ℝ), Outer a b → Outer d e →
      ∃ r ∈ Set.Icc (0 : ℝ) 1,
        dist (point P₁ X₁ Z₁ a b) (point P₁ X₁ Z₁ r 0) +
          dist (point P₂ Y₂ Z₂ r 0) (point P₂ Y₂ Z₂ d e) ≤
          dist (point P X Z a b) (point P Y Z d e)

end Geo05.KSplitPlane
