import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Directed
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U174.Volume
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.GreenCirculationAndFlux

/-! R057-D04-174. Green formulas for a single mixed boundary display. -/
noncomputable section
open Set
open scoped Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C02.DerivativeBridge.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C12.GreenCirculationAndFlux.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.FourVolumeAnalysis.AN02.WeightedStokes (HasBulkIntegral)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model
open NotesR057.D04.U173
open NotesR057.D04.U174

namespace Specs.NotesR057.D04.U174.Main

def mixed_greenType : Prop :=
  ∀ {m r : ℕ} {O : Set (E 2)} (B : Fin m → Piece 1 O) (a : Fin m → ℤ)
    (outer : Fin r → Occurrence B), Matched B a outer →
    ∀ P Q : E 2 → ℝ, IsOpen O → CrOn 1 O P → CrOn 1 O Q →
    ∃ I J : Fin m → ℝ,
      (∀ j, HasBulkIntegral (B j) (circulationForm P Q) (I j) ∧
        HasBulkIntegral (B j) (planarFluxForm P Q) (J j) ∧
        MixedPiece.HasIntegral (B j).body (fun x => circulationDensity P Q x • omega 2) (I j) ∧
        MixedPiece.HasIntegral (B j).body (fun x => divergenceDensity P Q x • omega 2) (J j)) ∧
      (∑ j, (a j : ℝ) * I j) = patchChainIntegral (circulationForm P Q) (chain outer) ∧
      (∑ j, (a j : ℝ) * J j) = patchChainIntegral (planarFluxForm P Q) (chain outer)

def riemann_greenType : Prop :=
  ∀ {m r : ℕ} {O : Set (E 2)} (B : Fin m → Piece 1 O)
    (outer : Fin r → Occurrence B), Matched B (fun _ => 1) outer →
    (∀ i, MixedPiece.admissible (B i).body) → (∀ i, StandardPiece (B i).body) →
    (∀ i j, i ≠ j → ∃ T : Set (Set (E 2)), T.Countable ∧
      (∀ S ∈ T, LowerPiece 1 2 S) ∧
      MixedPiece.carrier (B i).body ∩ MixedPiece.carrier (B j).body ⊆ ⋃₀ T) →
    ∀ P Q : E 2 → ℝ, IsOpen O → CrOn 1 O P → CrOn 1 O Q →
    let K := ⋃ i, MixedPiece.carrier (B i).body
    Jordan K ∧
    RegionIntegrable (fun x : K => circulationDensity P Q x) ∧
    RegionIntegrable (fun x : K => divergenceDensity P Q x) ∧
    regionIntegral (fun x : K => circulationDensity P Q x) =
      patchChainIntegral (circulationForm P Q) (chain outer) ∧
    regionIntegral (fun x : K => divergenceDensity P Q x) =
      patchChainIntegral (planarFluxForm P Q) (chain outer)

/-- The orientation sign directs the velocity, independently of multiplicity. -/
def outer_linesType : Prop :=
  ∀ {m r : ℕ} {O : Set (E 2)} {B : Fin m → Piece 1 O}
    (outer : Fin r → Occurrence B) (P Q : E 2 → ℝ),
    IsOpen O → CrOn 1 O P → CrOn 1 O Q →
    IsCrForm (some 1) O (circulationForm P Q) ∧ IsCrForm (some 1) O (planarFluxForm P Q) ∧
    (∀ ω : FormField 2 1, IsCrForm (some 1) O ω →
      patchChainIntegral ω (chain outer) = (∑ i,
        let t := outer i
        (t.multiplicity : ℝ) * t.orientation.val *
          patchIntegral t.weighted.patch t.weighted.weight ω) ∧
      ∀ i, let p := (outer i).weighted
           RegionIntegrable (fun u : p.patch.region => weightedCoefficient p.patch p.weight ω u)) ∧
    ∀ i (u : E 1),
      let t := outer i
      let p := t.weighted
      let x := p.patch.map u
      let v := t.orientation.val • fderiv ℝ p.patch.map u (standardBasis 1 0)
      let a := (t.multiplicity : ℝ)
      let W := a * t.orientation.val * weightedCoefficient p.patch p.weight (circulationForm P Q) u
      let F := a * t.orientation.val * weightedCoefficient p.patch p.weight (planarFluxForm P Q) u
      W = a * p.weight x * (P x * v 0 + Q x * v 1) ∧
      F = a * p.weight x * ((P x * rightUnitNormal v 0 + Q x * rightUnitNormal v 1) * ‖v‖) ∧
      (v = 0 → W = 0 ∧ F = 0 ∧ rightUnitNormal v = 0)

/-- The right normal and the positively directed tangent form the outward-first
orthonormal frame. Any outward unit normal inducing this direction agrees. -/
def positive_frameType : Prop :=
  ∀ v : E 2, v ≠ 0 →
    let τ := ‖v‖⁻¹ • v
    let n := rightUnitNormal v
    ‖τ‖ = 1 ∧ ‖n‖ = 1 ∧ inner ℝ n τ = 0 ∧ 0 < omega 2 ![n,τ] ∧
    ∀ ν : E 2, ‖ν‖ = 1 → inner ℝ ν τ = 0 → 0 < omega 2 ![ν,τ] → ν = n

end Specs.NotesR057.D04.U174.Main
