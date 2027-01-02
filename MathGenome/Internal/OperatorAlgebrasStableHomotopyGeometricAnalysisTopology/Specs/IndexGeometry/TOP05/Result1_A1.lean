import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Shift
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.LevelModel

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableModels.SuspensionGeometry.Specs
universe u
namespace IndexGeometry.TOP05.ShiftResult
open Sequential LevelSpec

/-- Projective cofibrant replacement with a level trivial fibration to the input. -/
def replacement (Q : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u})
    (q : Q ⟶ 𝟭 _) : Prop :=
  ∃ (Z : SequentialSpectrum.{u}) (h : IsInitial Z), ∀ X,
    cof seq (h.to (Q.obj X)) ∧ (fib seq ⊓ weak seq) (q.app X)

/-- Homotopy suspension is the reduced circle tensor on a cofibrant replacement.
The same stable equivalence of categories realizes forward shift and homotopy
suspension, with inverse induced by the backward shift. -/
def comparison : Prop :=
  (∃ Q q, replacement.{u} Q q) ∧
  ∃ (e : StableHomotopyCategory.{u} ≌ StableHomotopyCategory.{u})
    (B : SequentialSpectrum.{u} ⥤ SequentialSpectrum.{u}),
    Nonempty ((forwardShiftFunctor ⋙ localizeSpectrum) ≅ localizeSpectrum ⋙ e.functor) ∧
    (∀ Q q, replacement Q q →
      Nonempty ((Q ⋙ suspensionFunctor ⋙ localizeSpectrum) ≅ localizeSpectrum ⋙ e.functor)) ∧
    (∀ E, (B.obj E).obj = backwardShift E.obj) ∧
    (∀ {E F} (f : E ⟶ F) n, HEq ((B.map f).hom.level (n+1)) (f.hom.level n)) ∧
    Nonempty ((B ⋙ localizeSpectrum) ≅ localizeSpectrum ⋙ e.inverse)

end IndexGeometry.TOP05.ShiftResult
