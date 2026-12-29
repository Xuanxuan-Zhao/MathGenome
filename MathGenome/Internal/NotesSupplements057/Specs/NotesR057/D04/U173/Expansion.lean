import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Chains
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.WeightedStokes

/-! R057-D04-173. Expansion on the common boundary chain before subdivision. -/
namespace Specs.NotesR057.D04.U173.Expansion

open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.FourVolumeAnalysis.AN02.WeightedStokes
open Specs.NotesR057.D04.U173.Chains.Model (boundary)

/-- Openness of the ambient domain is part of IsCrForm. -/
def expansionType : Prop :=
  ∀ {d n m : ℕ} {O : Set (E n)} (P : Fin m → Piece d O) (a : Fin m → ℤ)
    (ω : FormField n d), IsCrForm (some 1) O ω →
    ∃ I : Fin m → ℝ, (∀ j, HasBulkIntegral (P j) ω (I j)) ∧
      (∑ j, (a j : ℝ) * I j) = patchChainIntegral ω (boundary P a)

end Specs.NotesR057.D04.U173.Expansion
