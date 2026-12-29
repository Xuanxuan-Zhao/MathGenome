import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Matching

/-! R057-D04-173. Cancellation before collection of repeated patches. -/
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model

namespace Specs.NotesR057.D04.U173.Cancel

def paired_zeroType : Prop :=
  ∀ {d n m : ℕ} {O : Set (E n)} {P : Fin m → Piece d O}
    (ω : FormField n d), IsCrForm (some 0) O ω →
    ∀ x y : Occurrence P, Paired x y →
    (x.multiplicity * signInt x.orientation) •
      patchIntegral x.weighted.patch x.weighted.weight ω +
    (y.multiplicity * signInt y.orientation) •
      patchIntegral y.weighted.patch y.weighted.weight ω = 0

def carried_integralType : Prop :=
  ∀ {d n m : ℕ} {O : Set (E n)} {P : Fin m → Piece d O}
    (ω : FormField n d), IsCrForm (some 0) O ω →
    ∀ x y : Occurrence P, Carried x y →
    (x.multiplicity * signInt x.orientation) •
      patchIntegral x.weighted.patch x.weighted.weight ω =
    (y.multiplicity * signInt y.orientation) •
      patchIntegral y.weighted.patch y.weighted.weight ω

def cancelType : Prop :=
  ∀ {d n m : ℕ} {O : Set (E n)} {P : Fin m → Piece d O}
    {ι : Type} [Fintype ι] {r : ℕ} (L : ι → Occurrence P)
    (outer : Fin r → Occurrence P), Accounting L outer →
    ∀ ω : FormField n d, IsCrForm (some 0) O ω →
    patchChainIntegral ω (chain L) = patchChainIntegral ω (chain outer)

end Specs.NotesR057.D04.U173.Cancel
