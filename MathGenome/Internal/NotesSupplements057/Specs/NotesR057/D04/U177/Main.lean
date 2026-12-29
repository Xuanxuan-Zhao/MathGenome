import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Main
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U177.Arcs

/-! R057-D04-177. Mixed curl flux and the directed outer boundary. -/
noncomputable section
open Set
open scoped RealInnerProductSpace Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C06.DarbouxIntegral.Model (carrier intervalBox scalarPoint)
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C09.PathsLength.Model
open Specs.D04.C09.LineIntegrals.Model
open Specs.D04.C10.AreaIntegral.Model (fluxIntegral)
open Specs.D04.C10.SurfaceAssembly.Model
open Specs.D04.C11.EuclideanVectorOperators.Model
open Specs.D04.C12.ClassicalSurfaceStokes.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model
open NotesR057.D04.U173

namespace Specs.NotesR057.D04.U177.Main
variable {O : Set (E 3)}

/-- Only a manifold requires extra data. A cell carries its parametrized orientation. -/
def NormalData : MixedPiece 1 3 O → Type
  | .inl _ => Unit
  | .inr M => {N : UnitNormalField M.carrier // NormalCompatible N M.orientation}

def curlFlux (F : E 3 → E 3) : (p : MixedPiece 1 3 O) → NormalData p → ℝ
  | .inl c, _ => fluxIntegral (cube 2) (cellExtension c) (fun x => curl F x)
  | .inr M, N => surfaceFlux N.val (fun x : M.carrier => curl F x)

def workDensity (F : E 3 → E 3) (p : WeightedPatch 1 O) (u : p.patch.region) : ℝ :=
  p.weight (p.patch.map u) * ⟪F (p.patch.map u), fderiv ℝ p.patch.map u (standardBasis 1 0)⟫

def directedType : Prop :=
  ∀ {O : Set (E 3)} {m r} (P : Fin m → Piece 1 O)
    (N : ∀ j, NormalData (P j).body) (a : Fin m → ℤ) (outer : Fin r → Occurrence P),
    Matched P a outer → ∀ F : E 3 → E 3, IsOpen O → CrOn 1 O F →
    (∀ i, RegionIntegrable (workDensity F (outer i).weighted)) ∧
    (∑ j, (a j : ℝ) * curlFlux F (P j).body (N j)) =
      patchChainIntegral (alpha F) (chain outer) ∧
    patchChainIntegral (alpha F) (chain outer) =
      ∑ i, ((outer i).multiplicity * signInt (outer i).orientation) •
        regionIntegral (workDensity F (outer i).weighted)

def geometricType : Prop :=
  ∀ {O : Set (E 3)} {m} (P : Fin m → Piece 1 O), IsOpen O →
  let p : Fin m → MixedPiece 1 3 O := fun i => (P i).body
  (∀ i, (p i).admissible) →
  (∀ i j, i ≠ j → ∃ T : Set (Set (E 3)), T.Countable ∧
    (∀ B ∈ T, LowerPiece 1 3 B) ∧ (p i).carrier ∩ (p j).carrier ⊆ ⋃₀ T) →
  ∃ D : GeometricDecomposition 2 3 O, (∃ e, MixedDisplay p D e) ∧
    ∀ (N : ∀ j, NormalData (p j)) {r} (outer : Fin r → Occurrence P),
      Matched P (fun _ => 1) outer → ∀ F : E 3 → E 3, CrOn 1 O F →
      (∑ j, curlFlux F (p j) (N j)) = geometricUnionIntegral D (exteriorDerivative (alpha F)) ∧
      geometricUnionIntegral D (exteriorDerivative (alpha F)) =
        patchChainIntegral (alpha F) (chain outer)

/-- Each path has one signed coefficient before arbitrary joint refinement. -/
def pathsType : Prop :=
  ∀ {O : Set (E 3)} {m r} (P : Fin m → Piece 1 O)
    (N : ∀ j, NormalData (P j).body) (a : Fin m → ℤ) (outer : Fin r → Occurrence P),
    Matched P a outer → ∀ F : E 3 → E 3, IsOpen O → CrOn 1 O F →
    ∀ {q} {s t : Fin q → ℝ} {γ : ∀ j, IntervalPath 3 (s j) (t j)}
      (d : ∀ j, PiecewiseC1Data (γ j)) (w : Fin q → E 3 → ℝ)
      (z : Fin q → ℤ) (L : ∀ j, Fin (d j).partition.n → Occurrence P),
    (∀ j, ContinuousOn (w j) O) →
    (∀ j i, let l := (d j).partition.point i.castSucc
            let u := (d j).partition.point i.succ
            let p := (L j i).weighted
            p.patch.region = carrier (intervalBox l u
              ((d j).partition.strictMono (Fin.castSucc_lt_succ (i := i))).le) ∧
            EqOn (γ j) (p.patch.map ∘ scalarPoint) (Icc l u) ∧
            EqOn p.weight (w j) (γ j '' Icc l u)) →
    (∀ j i, (L j i).multiplicity * signInt (L j i).orientation = z j) →
    Refinement (fun x : (j : Fin q) × Fin (d j).partition.n => L x.1 x.2) outer →
    ∃ h : ∀ j, WorkIntegrable (d j) (fun x => w j x • F x),
      (∑ j, (a j : ℝ) * curlFlux F (P j).body (N j)) =
        ∑ j, z j • workLineIntegral (d j) (fun x => w j x • F x) (h j)

def tangentType : Prop := Specs.D04.C12.ClassicalSurfaceStokes.boundary_tangent_crossType

end Specs.NotesR057.D04.U177.Main
