import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Sequential

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
universe u

namespace IndexGeometry.TOP05

abbrev SequentialSpectrum : Sequential.SequentialSpectrumType := @Sequential.SequentialSpectrum
abbrev suspensionSpectrumOf : Sequential.suspensionSpectrumOfType := @Sequential.suspensionSpectrumOf
abbrev stableDiagram : Sequential.stableDiagramType := @Sequential.stableDiagram
abbrev stableGroup : Sequential.stableGroupType := @Sequential.stableGroup
abbrev stableGroupFunctor : Sequential.stableGroupFunctorType := @Sequential.stableGroupFunctor
abbrev forwardLevelShift : Sequential.forwardLevelShiftType := @Sequential.forwardLevelShift
abbrev levelShift : Sequential.levelShiftType := @Sequential.levelShift
abbrev isOmegaSpectrum : Sequential.isOmegaSpectrumType := @Sequential.isOmegaSpectrum
abbrev stableEquivalences : Sequential.stableEquivalencesType := @Sequential.stableEquivalences
abbrev StableHomotopyCategory : Sequential.StableHomotopyCategoryType := @Sequential.StableHomotopyCategory
abbrev localizeSpectrum : Sequential.localizeSpectrumType := @Sequential.localizeSpectrum

theorem suspensionSpectrumOf_zero (X : Spaces.Objects.{u}) :
    (suspensionSpectrumOf X).obj.stage 0 = X.val := rfl

theorem suspensionSpectrumOf_succ (X : Spaces.Objects.{u}) (n : ℕ) :
    (suspensionSpectrumOf X).obj.stage (n + 1) =
      suspension ((suspensionSpectrumOf X).obj.stage n) := rfl

theorem levelShift_one (E : SequentialSpectrum.{u}) :
    levelShift 1 E = forwardLevelShift E := rfl

theorem levelShift_neg_one_zero (E : SequentialSpectrum.{u}) :
    (levelShift (-1) E).obj.stage 0 = zeroSpace := rfl

theorem levelShift_neg_one_succ (E : SequentialSpectrum.{u}) (n : ℕ) :
    (levelShift (-1) E).obj.stage (n + 1) = E.obj.stage n := rfl

theorem stableGroup_colimit (E : SequentialSpectrum.{u}) (j : ℤ) :
    stableGroup E j = Limits.colimit (stableDiagram E j) := rfl

theorem stableEquivalences_iff {E F : SequentialSpectrum.{u}} (f : E ⟶ F) :
    stableEquivalences f ↔ ∀ j : ℤ, IsIso ((stableGroupFunctor j).map f) := Iff.rfl

end IndexGeometry.TOP05
