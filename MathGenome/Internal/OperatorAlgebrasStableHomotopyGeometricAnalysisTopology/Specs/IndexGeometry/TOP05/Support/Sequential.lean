import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Spaces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CWReplacement

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs
universe u

namespace IndexGeometry.TOP05.Sequential

/- Use the full subcategory with CGWH levels. The reduced suspension
is the interval quotient with both ends and the basepoint line collapsed. -/

abbrev SequentialSpectrumType := Type (u + 1)

abbrev SequentialSpectrum : SequentialSpectrumType.{u} :=
  ConvenientSpectrum

abbrev suspensionSpectrumOfType := Spaces.Objects.{u} → SequentialSpectrum.{u}

abbrev suspensionSpectrumOf : suspensionSpectrumOfType.{u} :=
  fun X => ⟨suspensionSpectrum X.val, by
    intro n
    induction n with
    | zero => exact X.property
    | succ n ih => exact suspension_isCGWH _ ih⟩

abbrev stableDiagramType := SequentialSpectrum.{u} → ℤ → ℕ ⥤ AddCommGrpCat.{u}

abbrev stableDiagram : stableDiagramType.{u} :=
  fun E => stablePiDiagram E.obj

abbrev stableGroupType := SequentialSpectrum.{u} → ℤ → AddCommGrpCat.{u}

abbrev stableGroup : stableGroupType.{u} :=
  fun E => stablePi E.obj

abbrev stableGroupFunctorType := ℤ → SequentialSpectrum.{u} ⥤ AddCommGrpCat.{u}

abbrev stableGroupFunctor : stableGroupFunctorType.{u} :=
  fun j => convenientStages.ι ⋙ stablePiFunctor j

abbrev forwardLevelShiftType := SequentialSpectrum.{u} → SequentialSpectrum.{u}

abbrev forwardLevelShift : forwardLevelShiftType.{u} :=
  fun E => ⟨forwardShift E.obj, fun n => E.property (n + 1)⟩

abbrev levelShiftType := ℤ → SequentialSpectrum.{u} → SequentialSpectrum.{u}

abbrev levelShift : levelShiftType.{u} :=
  convenientShift

abbrev isOmegaSpectrumType := SequentialSpectrum.{u} → Prop

abbrev isOmegaSpectrum : isOmegaSpectrumType.{u} :=
  fun E => JointGeometry.CWReplacement.Specs.IsOmegaSpectrum E.obj

abbrev stableEquivalencesType := MorphismProperty SequentialSpectrum.{u}

abbrev stableEquivalences : stableEquivalencesType.{u} :=
  convenientStableEquivalence

abbrev StableHomotopyCategoryType := Type (u + 1)

abbrev StableHomotopyCategory : StableHomotopyCategoryType.{u} :=
  stableCategory

abbrev localizeSpectrumType := SequentialSpectrum.{u} ⥤ StableHomotopyCategory.{u}

abbrev localizeSpectrum : localizeSpectrumType.{u} :=
  stableLocalization

end IndexGeometry.TOP05.Sequential
