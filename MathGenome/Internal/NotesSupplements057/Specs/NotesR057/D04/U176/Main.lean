import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Directed
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U174.Volume
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.GaussDivergenceTheorem

/-! R057-D04-176. Gauss on the mixed assembly, before and after forgetting multiplicities. -/
noncomputable section
open scoped Classical
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C11.EuclideanVectorOperators.Model
open Specs.D04.C12.GaussDivergenceTheorem.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model
open NotesR057.D04.U173
open NotesR057.D04.U174

namespace Specs.NotesR057.D04.U176

def directed_gaussType : Prop :=
  ∀ {d m r : ℕ} {O : Set (E (d+1))} (P : Fin m → Piece d O) (a : Fin m → ℤ)
    (outer : Fin r → Occurrence P), Matched P a outer →
    ∀ F : E (d+1) → E (d+1), IsOpen O → CrOn 1 O F →
    ∃ I : Fin m → ℝ, (∀ j, MixedPiece.HasIntegral (P j).body (divergenceVolume F) (I j)) ∧
      (∑ j, (a j : ℝ) * I j) = patchChainIntegral (fluxForm F) (chain outer)

def riemann_gaussType : Prop :=
  ∀ {d m r : ℕ} {O : Set (E (d+1))} (P : Fin m → Piece d O)
    (outer : Fin r → Occurrence P), Matched P (fun _ => 1) outer →
    (∀ i, MixedPiece.admissible (P i).body) → (∀ i, StandardPiece (P i).body) →
    (∀ i j, i ≠ j → ∃ T : Set (Set (E (d+1))), T.Countable ∧
      (∀ B ∈ T, LowerPiece d (d+1) B) ∧
      MixedPiece.carrier (P i).body ∩ MixedPiece.carrier (P j).body ⊆ ⋃₀ T) →
    ∀ F : E (d+1) → E (d+1), IsOpen O → CrOn 1 O F →
    let U := ⋃ i, MixedPiece.carrier (P i).body
    Jordan U ∧ RegionIntegrable (fun x : U => divergence F x) ∧
      regionIntegral (fun x : U => divergence F x) =
        patchChainIntegral (fluxForm F) (chain outer)

/-- The sign belongs to the normal. Only the multiplicity remains outside. -/
def outer_fluxType : Prop :=
  ∀ {d m r : ℕ} {O : Set (E (d+1))} {P : Fin m → Piece d O}
    (outer : Fin r → Occurrence P) (F : E (d+1) → E (d+1)), IsOpen O → CrOn 1 O F →
    let p := fun i => (outer i).weighted.patch
    let w := fun i => (outer i).weighted.weight
    let v := fun i x j => fderiv ℝ (p i).map x (standardBasis d j)
    let reg := fun i => ∀ x ∈ (p i).region, Function.Injective (fderiv ℝ (p i).map x)
    ∃ ν : Fin r → E d → E (d+1),
      let f := fun i (x : (p i).region) =>
        w i ((p i).map x) * inner ℝ (F ((p i).map x)) (ν i x) * gramDensity (v i x)
      (∀ i, reg i →
        (∀ x ∈ (p i).region, ‖ν i x‖ = 1 ∧
          (∀ j, inner ℝ (ν i x) (v i x j) = 0) ∧
          0 < (outer i).orientation.val * omega (d+1) (Fin.cons (ν i x) (v i x))) ∧
        RegionIntegrable (f i) ∧
        (outer i).orientation.val * patchIntegral (p i) (w i) (fluxForm F) =
          regionIntegral (f i)) ∧
      ((∀ i, reg i) → patchChainIntegral (fluxForm F) (chain outer) =
        ∑ i, ((outer i).multiplicity : ℝ) * regionIntegral (f i))

/-- A compatible normal determines the positive density and is unique. -/
def normal_uniqueType : Prop :=
  ∀ {d : ℕ} (v : Fin d → E (d+1)) (s : ℝ), (s = 1 ∨ s = -1) →
    ∀ ν : E (d+1), ‖ν‖ = 1 → (∀ i, inner ℝ ν (v i) = 0) →
    0 < s * omega (d+1) (Fin.cons ν v) →
    0 < gramDensity v ∧
    ∀ μ : E (d+1), ‖μ‖ = 1 → (∀ i, inner ℝ μ (v i) = 0) →
      0 < s * omega (d+1) (Fin.cons μ v) → μ = ν

def endpoint_fluxType : Prop :=
  ∀ {m r : ℕ} {O : Set (E 1)} {P : Fin m → Piece 0 O}
    (outer : Fin r → Occurrence P) (F : E 1 → E 1),
    (∀ v : Fin 0 → E 1, gramDensity v = 1) ∧
    patchChainIntegral (fluxForm F) (chain outer) = ∑ i,
      let b := outer i
      let x := b.weighted.patch.map 0
      if (0 : E 0) ∈ b.weighted.patch.region then
        (b.multiplicity : ℝ) * b.weighted.weight x * F x 0 * b.orientation.val else 0

end Specs.NotesR057.D04.U176
