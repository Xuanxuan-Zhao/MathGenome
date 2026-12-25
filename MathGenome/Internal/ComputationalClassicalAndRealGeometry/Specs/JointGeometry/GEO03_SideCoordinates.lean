import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_DirectedSides

/-! Barycentric coordinates and signed side measurements for GEO03-C01-04 and C01-05. -/

open scoped BigOperators

set_option linter.checkUnivs false

namespace JointGeometry.Specs.GEO03

variable {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]

/-- The frame vertices map to the three unit coordinate vectors. The point and
displacement coordinates identify the plane and its translation space with the
triples of sum one and sum zero, respectively. -/
def ExistsFrameCoordinates : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    (p : Fin 3 → P), IsAffineFrame ℝ p →
    ∃ c : P →ᵃ[ℝ] (Fin 3 → ℝ),
      (∀ i j, c (p i) j = if j = i then 1 else 0) ∧
      Function.Injective c ∧
      (∀ w, (∃ x, c x = w) ↔ ∑ i, w i = 1) ∧
      Function.Injective c.linear ∧
      (∀ w, (∃ v, c.linear v = w) ↔ ∑ i, w i = 0)

/-- The three cyclic side points have the displayed coordinates, and the
corresponding directed ratios are quotients of their nonzero coordinates. -/
def CyclicSideCoordinates : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {A B C D E F : P} (h : IsDirectedTriangle A B C D E F)
    (c : P →ᵃ[ℝ] (Fin 3 → ℝ))
    (_ : ∀ i j, c ((![A, B, C] : Fin 3 → P) i) j = if j = i then 1 else 0),
    let tD := sideParameter h.2.1
    let tE := sideParameter h.2.2.1
    let tF := sideParameter h.2.2.2
    (c D = ![0, 1 - tD, tD] ∧ tD ≠ 0 ∧ 1 - tD ≠ 0 ∧
      directedRatio h.2.1 = c D 2 / c D 1) ∧
    (c E = ![tE, 0, 1 - tE] ∧ tE ≠ 0 ∧ 1 - tE ≠ 0 ∧
      directedRatio h.2.2.1 = c E 0 / c E 2) ∧
    (c F = ![1 - tF, tF, 0] ∧ tF ≠ 0 ∧ 1 - tF ≠ 0 ∧
      directedRatio h.2.2.2 = c F 1 / c F 0)

/-- Measuring both displacements in the same nonzero side direction gives
unique signed coefficients. For a unit direction they are the signed lengths. -/
def DirectedRatioEqSignedLengths : Prop :=
  ∀ {V P : Type*} [AddCommGroup V] [Module ℝ V] [AddTorsor V P]
    {a b x : P} (h : IsDirectedSide a b x) (u : V), u ≠ 0 →
    b -ᵥ a ∈ Submodule.span ℝ ({u} : Set V) →
    ∃! l : ℝ × ℝ,
      x -ᵥ a = l.1 • u ∧ b -ᵥ x = l.2 • u ∧
      l.1 ≠ 0 ∧ l.2 ≠ 0 ∧ directedRatio h = l.1 / l.2

end JointGeometry.Specs.GEO03
