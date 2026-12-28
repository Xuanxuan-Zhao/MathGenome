import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.ConvexAnalysis.Subgradients
import MathGenome.Internal.VariationalMethods.Specs.VariationalNotes.Ch04.PerturbationModels

/-! AN-17 uses the VariationalNotes definitions directly. Energies exclude
minus infinity, while conjugates and marginal values use the full EReal. -/
namespace FourVolumeAnalysis.AN17

export VariationalNotes.ConvexAnalysis.Specs
  (Proper effectiveDomain epigraph IsConvex IsLowerSemicontinuous indicator
   toEReal biconjugate subdifferential)
export VariationalNotes.Ch04.Specs (marginal)

universe u

def Specs.conjugateType : Type (u+1) :=
  ∀ {X : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X],
    (X → WithTop ℝ) → (X →L[ℝ] ℝ) → EReal

noncomputable abbrev Specs.conjugate {X : Type u} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] (f : X → WithTop ℝ) (ξ : X →L[ℝ] ℝ) : EReal :=
  VariationalNotes.ConvexAnalysis.Specs.conjugate f ξ

/-- The formula in Theorem 2.1, including terms at infinite primal values. -/
def Specs.conjugate_eq_iSup_sub : Prop :=
  ∀ {X : Type u} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    (f : X → WithTop ℝ) (ξ : X →L[ℝ] ℝ),
    Specs.conjugate f ξ = ⨆ x : X, (ξ x : EReal) - toEReal (f x)

end FourVolumeAnalysis.AN17
