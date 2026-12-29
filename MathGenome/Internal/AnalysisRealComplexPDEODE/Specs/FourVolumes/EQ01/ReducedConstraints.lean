import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.Forms
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Dual

noncomputable section
namespace FourVolumes.EQ01.ReducedConstraints.Spec
open FourVolumes.EQ01.Forms.Spec
open scoped InnerProductSpace

variable {V Q : Type*} [NormedAddCommGroup V] [NormedAddCommGroup Q]
  [InnerProductSpace ℝ V] [InnerProductSpace ℝ Q] [CompleteSpace V] [CompleteSpace Q]

abbrev nullSpace (b : Coupling V Q) := (transpose b).ker

abbrev reduced (b : Coupling V Q) : Coupling V ↥(nullSpace b)ᗮ :=
  ((ContinuousLinearMap.compL ℝ ↥(nullSpace b)ᗮ Q ℝ).flip
    (nullSpace b)ᗮ.subtypeL).comp b

def closureRange : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    (b : Coupling X Y),
  (constraint b).range.topologicalClosure = annihilator (nullSpace b)

def reduction : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    (b : Coupling X Y),
  IsClosed (Set.range (constraint b)) →
    (constraint b).range = annihilator (nullSpace b) ∧
    Function.Surjective (constraint (reduced b)) ∧ kernel (reduced b) = kernel b

def representatives : Prop :=
  ∀ {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [InnerProductSpace ℝ X] [InnerProductSpace ℝ Y] [CompleteSpace X] [CompleteSpace Y]
    (b : Coupling X Y),
  let N := nullSpace b
  ∃ e : (Y ⧸ N) ≃ₗᵢ[ℝ] ↥Nᗮ, ∀ x : Nᗮ, e.symm x = N.mkQ x

abbrev SeqSpace := lp (fun _ : ℕ => ℝ) 2

def diagonalExample : Prop :=
  ∃ (D : SeqSpace →L[ℝ] SeqSpace) (y : SeqSpace),
    (∀ x n, D x n = x n / ((n : ℝ) + 1)) ∧
    (∀ n, y n = 1 / ((n : ℝ) + 1)) ∧
    DenseRange D ∧ y ∉ Set.range D ∧ ¬ IsClosed (Set.range D)

end FourVolumes.EQ01.ReducedConstraints.Spec
