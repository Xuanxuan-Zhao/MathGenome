import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms

namespace FourVolumes.EQ01.C07_06.Spec
open FourVolumes.EQ01.Forms.Spec
open scoped InnerProductSpace

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

def Lower (b : Coupling V Q) (β : ℝ) : Prop :=
  ∀ q : Q, β * ‖q‖ ≤ ‖transpose b q‖

def Lifts (b : Coupling V Q) (R : (Q →L[ℝ] ℝ) →L[ℝ] (kernel b)ᗮ) : Prop :=
  ∀ g, constraint b (R g) = g

def result : Prop :=
  ∀ {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] [CompleteSpace Q] (b : Coupling V Q),
    (∀ β : ℝ, 0 < β → (Lower b β ↔
      ∃ R, Lifts b R ∧ ‖R‖ ≤ 1 / β)) ∧
    (∀ R, Lifts b R → ∀ g v, constraint b v = g → ‖R g‖ ≤ ‖v‖) ∧
    ((∃ β : ℝ, 0 < β ∧ Lower b β) ↔ Function.Surjective (constraint b)) ∧
    (∀ β : ℝ, 0 < β → Lower b β → (transpose b).range = annihilator (kernel b)) ∧
    (Subsingleton Q → ∀ β : ℝ, 0 < β → Lower b β)

end FourVolumes.EQ01.C07_06.Spec
