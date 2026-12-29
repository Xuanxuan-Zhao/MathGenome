import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Expansion
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Matching

/-! R057-D04-173. Directed Stokes for a mixed family with refined boundary. -/
open scoped Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.FourVolumeAnalysis.AN02.WeightedStokes (HasBulkIntegral)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model

namespace Specs.NotesR057.D04.U173.Directed

def directedType : Prop :=
  ∀ {d n m r : ℕ} {O : Set (E n)} (P : Fin m → Piece d O) (a : Fin m → ℤ)
    (outer : Fin r → Occurrence P), Matched P a outer →
    ∀ ω : FormField n d, IsCrForm (some 1) O ω →
      ∃ I : Fin m → ℝ, (∀ j, HasBulkIntegral (P j) ω (I j)) ∧
        (∑ j, (a j : ℝ) * I j) = patchChainIntegral ω (chain outer)

/-- Empty regions produced by subdivision contribute zero. -/
def signed_pointsType : Prop :=
  ∀ {n m r : ℕ} {O : Set (E n)} (P : Fin m → Piece 0 O) (a : Fin m → ℤ)
    (outer : Fin r → Occurrence P), Matched P a outer →
    ∀ ω : FormField n 0, IsCrForm (some 1) O ω →
      ∃ I : Fin m → ℝ, (∀ j, HasBulkIntegral (P j) ω (I j)) ∧
        (∑ j, (a j : ℝ) * I j) = ∑ i,
          let x := outer i
          let p := x.weighted
          (x.multiplicity : ℝ) * x.orientation.val *
            (if (0 : E 0) ∈ p.patch.region then
              p.weight (p.patch.map 0) * scalarCovector.symm (ω (p.patch.map 0)) else 0)

end Specs.NotesR057.D04.U173.Directed
