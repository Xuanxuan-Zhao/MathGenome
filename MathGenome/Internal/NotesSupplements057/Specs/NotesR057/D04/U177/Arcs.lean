import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Refine
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C12.ClassicalSurfaceStokes

/-! R057-D04-177. Interval representatives of directed boundary work. -/
noncomputable section
open Set
open scoped Classical
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C02.DerivativeInterfaces.Model
open Specs.D04.C06.DarbouxIntegral.Model (carrier intervalBox scalarPoint)
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C09.PathsLength.Model
open Specs.D04.C09.LineIntegrals.Model
open Specs.D04.C13.OrientedEuclideanDictionary.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model

namespace Specs.NotesR057.D04.U177.Arcs

def intervalType : Prop :=
  ∀ {O : Set (E 3)} (F : E 3 → E 3), IsOpen O → CrOn 1 O F →
    ∀ (p : Patch 1 O) (w : E 3 → ℝ), ContinuousOn w O →
    ∀ {a b : ℝ} (hab : a ≤ b), p.region = carrier (intervalBox a b hab) →
    RegionIntegrable (fun x : p.region => weightedCoefficient p w (alpha F) x) ∧
    ∃ γ : IntervalPath 3 a b, γ.toFun = p.map ∘ scalarPoint ∧ PiecewiseC1 γ ∧
      ∀ d : PiecewiseC1Data γ, ∃ h : WorkIntegrable d (fun x => w x • F x),
        patchIntegral p w (alpha F) = workLineIntegral d (fun x => w x • F x) h

def piecesType : Prop :=
  ∀ {O : Set (E 3)} (F : E 3 → E 3), IsOpen O → CrOn 1 O F →
    ∀ {a b : ℝ} {γ : IntervalPath 3 a b} (d : PiecewiseC1Data γ)
      (w : E 3 → ℝ), ContinuousOn w O →
    ∀ (p : Fin d.partition.n → WeightedPatch 1 O),
    (∀ i, let l := d.partition.point i.castSucc
          let r := d.partition.point i.succ
          (p i).patch.region = carrier (intervalBox l r
            (d.partition.strictMono (Fin.castSucc_lt_succ (i := i))).le) ∧
          EqOn γ ((p i).patch.map ∘ scalarPoint) (Icc l r) ∧
          EqOn (p i).weight w (γ '' Icc l r)) →
    ∃ h : WorkIntegrable d (fun x => w x • F x),
      (∑ i, patchIntegral (p i).patch (p i).weight (alpha F)) =
        workLineIntegral d (fun x => w x • F x) h

/-- A whole path can be recognized before splitting into Jordan sets.
The refined list may use different signs after reversing parameters. -/
def refinedType : Prop :=
  ∀ {O : Set (E 3)} (F : E 3 → E 3), IsOpen O → CrOn 1 O F →
    ∀ {a b : ℝ} {γ : IntervalPath 3 a b} (d : PiecewiseC1Data γ)
      (w : E 3 → ℝ), ContinuousOn w O →
    ∀ {m} {P : Fin m → Piece 1 O} (L : Fin d.partition.n → Occurrence P) (z : ℤ),
    (∀ i, let l := d.partition.point i.castSucc
          let r := d.partition.point i.succ
          let p := (L i).weighted
          p.patch.region = carrier (intervalBox l r
            (d.partition.strictMono (Fin.castSucc_lt_succ (i := i))).le) ∧
          EqOn γ (p.patch.map ∘ scalarPoint) (Icc l r) ∧
          EqOn p.weight w (γ '' Icc l r)) →
    (∀ i, (L i).multiplicity * signInt (L i).orientation = z) →
    ∀ {ι : Type} [Fintype ι] {R : ι → Occurrence P}, Refinement L R →
    ∃ h : WorkIntegrable d (fun x => w x • F x),
      patchChainIntegral (alpha F) (chain R) = z • workLineIntegral d (fun x => w x • F x) h

end Specs.NotesR057.D04.U177.Arcs
