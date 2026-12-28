import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.Contours
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.BanachAlgebra.ContourCalculus

noncomputable section
namespace FourVolumeAnalysis.AN09

open ExpandedFA.BanachAlgebra.ContourCalculus

/-- Finite oriented boundary data without a choice of successor permutation. -/
abbrev polygonEdges {ι : Type*} [Finite ι] (D : Set ℂ) (e : ι → C1Arc) : Prop :=
  Specs.FourVolumeAnalysis.AN09.polygonEdges D e

/-- A cycle presenting the reduced, positively oriented polygonal boundary.
The index is the existing Cycle.winding, with no index hypothesis here. -/
abbrev polygonBoundary (D : Set ℂ) (Γ : Cycle) : Prop := polygonEdges D Γ.arc

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- Normalized resolvent integral on a given cycle. -/
abbrev contourValue (Γ : Cycle) (T : A) (f : ℂ → ℂ) : A :=
  ExpandedFA.BanachAlgebra.ContourCalculus.contourValue A Γ T f

/-- Total choice of the integral using the neighborhood U. -/
abbrev holomorphicValue (T : A) (U : Set ℂ) (f : ℂ → ℂ) : A :=
  ExpandedFA.BanachAlgebra.ContourCalculus.holomorphicValue A T U f

end FourVolumeAnalysis.AN09
