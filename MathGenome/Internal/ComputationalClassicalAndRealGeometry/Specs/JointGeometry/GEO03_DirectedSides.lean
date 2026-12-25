import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Affine

/-! The ordered side-line data shared by the directed Ceva and Menelaus criteria. -/

namespace JointGeometry.Specs.GEO03

set_option linter.checkUnivs false

section

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The point lies on the affine line of the two endpoints and differs from both. -/
def IsDirectedSide (a b x : P) : Prop :=
  x ∈ affineSpan ℝ ({a, b} : Set P) ∧ x ≠ a ∧ x ≠ b

/-- A plane frame with side points on the ordered lines BC, CA, and AB. -/
def IsDirectedTriangle (A B C D E F : P) : Prop :=
  IsAffineFrame ℝ (![A, B, C] : Fin 3 → P) ∧
    IsDirectedSide B C D ∧ IsDirectedSide C A E ∧ IsDirectedSide A B F

open AffineSubspace in
/-- The affine coefficient of the second endpoint. -/
noncomputable def sideParameter {a b x : P} (h : IsDirectedSide a b x) : ℝ :=
  Classical.choose (mem_affineSpan_pair_iff_exists_lineMap_eq.mp h.1)

/-- The signed ratio along the ordered side, with numerator from a to x. -/
noncomputable def directedRatio {a b x : P} (h : IsDirectedSide a b x) : ℝ :=
  sideParameter h / (1 - sideParameter h)

end

def IsDirectedSideType :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P], P → P → P → Prop

def IsDirectedTriangleType :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P],
    P → P → P → P → P → P → Prop

def SideParameterType :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {a b x : P}, IsDirectedSide a b x → ℝ

def DirectedRatioType := SideParameterType

def SideParameterSpec : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {a b x : P} (h : IsDirectedSide a b x),
    AffineMap.lineMap a b (sideParameter h) = x ∧
      sideParameter h ≠ 0 ∧ 1 - sideParameter h ≠ 0

def SideParameterUnique : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {a b x : P} (h : IsDirectedSide a b x) {t : ℝ},
    AffineMap.lineMap a b t = x → t = sideParameter h

def IsDirectedSideIffExistsUnique : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {a b x : P}, a ≠ b →
    (IsDirectedSide a b x ↔ ∃! t : ℝ, AffineMap.lineMap a b t = x ∧ t ≠ 0 ∧ 1 - t ≠ 0)

def DirectedRatioOfLineMap : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {a b x : P} (h : IsDirectedSide a b x) {t : ℝ},
    AffineMap.lineMap a b t = x → directedRatio h = t / (1 - t)

def DirectedRatioNeZero : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {a b x : P} (h : IsDirectedSide a b x), directedRatio h ≠ 0

end JointGeometry.Specs.GEO03
