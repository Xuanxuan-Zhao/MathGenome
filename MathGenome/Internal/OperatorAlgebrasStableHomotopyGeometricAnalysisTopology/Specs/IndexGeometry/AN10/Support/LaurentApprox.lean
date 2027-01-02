import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.BasedLoop

namespace Specs.IndexGeometry.AN10.LaurentApprox
open BasedLoop
open scoped Matrix.Norms.Operator
universe u

def closeHomotopic : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (n : ℕ) (g : Circle → Mat A n), IsLoop A n g →
    ∃ δ : ℝ, 0 < δ ∧ ∀ h, IsLoop A n h →
      (∀ z, ‖h z - g z‖ < δ) → Homotopic A n g h

def approximateLoop : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (n : ℕ) (g : Circle → Mat A n), IsLoop A n g →
    ∀ ε : ℝ, 0 < ε → ∃ h, IsLaurentLoop A n h ∧
      (∀ z, ‖h z - g z‖ < ε) ∧ Homotopic A n g h

def approximateHomotopy : Prop :=
  ∀ (A : Type u) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (n : ℕ) (g h : Circle → Mat A n) (H : unitInterval → Circle → Mat A n),
    (IsLaurentLoop A n g ∨ IsPolynomialLoop A n g) →
    (IsLaurentLoop A n h ∨ IsPolynomialLoop A n h) →
    IsHomotopy A n g h H → ∀ ε : ℝ, 0 < ε →
    ∃ (d : ℕ) (a : unitInterval → ℤ → Mat A n),
      (∀ j, Continuous fun t => a t j) ∧
      IsHomotopy A n g h (fun t => laurentValue A n d (a t)) ∧
      ∀ t z, ‖laurentValue A n d (a t) z - H t z‖ < ε

end Specs.IndexGeometry.AN10.LaurentApprox
