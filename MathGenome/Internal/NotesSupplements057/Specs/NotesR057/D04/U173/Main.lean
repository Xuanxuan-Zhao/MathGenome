import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Directed
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Geometry

/-! R057-D04-173. Mixed finite piecewise Stokes and the multiplicity-one union. -/
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.FourVolumeAnalysis.AN02.WeightedStokes (HasBulkIntegral)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model
open NotesR057.D04.U173

namespace Specs.NotesR057.D04.U173.Main

def piece_dimensionType : Prop :=
  ∀ {d n : ℕ} {O : Set (E n)} (p : MixedPiece d n O), p.admissible → d+1 ≤ n

def bulk_valueType : Prop :=
  ∀ {d n : ℕ} {O : Set (E n)} (p : Piece d O) (ω : FormField n d) (v : ℝ),
    HasBulkIntegral p ω v → MixedPiece.HasIntegral p.body (exteriorDerivative ω) v

def piecewise_stokesType : Prop :=
  ∀ {d n m r : ℕ} {O : Set (E n)} (P : Fin m → Piece d O) (a : Fin m → ℤ)
    (outer : Fin r → Occurrence P), Matched P a outer →
    ∀ ω : FormField n d, IsCrForm (some 1) O ω →
      ∃ I : Fin m → ℝ, (∀ j, HasBulkIntegral (P j) ω (I j) ∧
        MixedPiece.HasIntegral (P j).body (exteriorDerivative ω) (I j)) ∧
        (∑ j, (a j : ℝ) * I j) = patchChainIntegral ω (chain outer)

def geometric_stokesType : Prop :=
  ∀ {d n m : ℕ} {O : Set (E n)}, IsOpen O → ∀ P : Fin m → Piece d O,
  let p : Fin m → MixedPiece d n O := fun i => (P i).body
  (∀ i, (p i).admissible) →
  (∀ i j, i ≠ j → ∃ T : Set (Set (E n)), T.Countable ∧
    (∀ B ∈ T, LowerPiece d n B) ∧ (p i).carrier ∩ (p j).carrier ⊆ ⋃₀ T) →
  ∃ D : GeometricDecomposition (d+1) n O, ∃ e : Fin D.count ≃ Fin m,
    MixedDisplay p D e ∧
    (∀ x, x ∉ D.seams.carrier →
      (∑ i, (p i).carrier.indicator (fun _ => (1 : ℝ)) x) =
        D.carrier.indicator (fun _ => (1 : ℝ)) x) ∧
    (∀ η : FormField n (d+1), IsCrForm (some 0) O η →
      (∀ i, ∃ v, (p i).HasIntegral η v) ∧
      (∀ v : Fin m → ℝ, (∀ i, (p i).HasIntegral η (v i)) →
        geometricUnionIntegral D η = ∑ i, v i) ∧
      (∃! v, HasGeometricUnionIntegral D η v) ∧
      ∀ F : GeometricDecomposition (d+1) n O,
        CompatibleRegularDecompositions D.toRegularDecomposition F.toRegularDecomposition →
        geometricUnionIntegral D η = geometricUnionIntegral F η) ∧
    ∀ {r : ℕ} (outer : Fin r → Occurrence P), Matched P (fun _ => 1) outer →
    ∀ ω : FormField n d, IsCrForm (some 1) O ω →
      ∃ I : Fin m → ℝ, (∀ j, HasBulkIntegral (P j) ω (I j) ∧
        (p j).HasIntegral (exteriorDerivative ω) (I j)) ∧
        (∑ j, I j) = geometricUnionIntegral D (exteriorDerivative ω) ∧
        geometricUnionIntegral D (exteriorDerivative ω) = patchChainIntegral ω (chain outer)

end Specs.NotesR057.D04.U173.Main
