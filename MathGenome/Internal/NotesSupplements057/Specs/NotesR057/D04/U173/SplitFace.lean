import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Refine
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D04.U173.Cancel

/-! R057-D04-173. One face against two, with arbitrary external occurrences. -/
noncomputable section
open Set
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C06.JordanRegions.Model
open Specs.D04.C06.NullCovers.Model (ContentZero)
open Specs.D04.C06.DarbouxIntegral.Model (Box carrier content)
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C14.OrientationsAndChartSigns.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteManifoldBoundaryAssembly.Model
open Specs.D04.C15.FinitePiecewiseStokes.Model (plainPatch)
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model (Piece)
open Specs.NotesR057.D04.U173.Chains.Model
open Specs.NotesR057.D04.U173.Matching.Model

namespace Specs.NotesR057.D04.U173.SplitFace
namespace Model
variable {d n m : ℕ} {O : Set (E n)} {P : Fin m → Piece d O}

def Split (x : Occurrence P) (y : Fin 2 → Occurrence P)
    (S : Fin 2 → Set (E d)) (hj : ∀ i, Jordan (S i))
    (hs : ∀ i, S i ⊆ x.weighted.patch.region) : Prop :=
  let parts := fun i => { x with weighted := restrictWeighted x.weighted (S i) (hj i) (hs i) }
  (∀ i, Paired (parts i) (y i)) ∧
  ∀ {r} (outer : Fin r → Occurrence P),
    let L := Sum.elim outer (Sum.elim (fun _ : Fin 1 => x) y)
    let R := Sum.elim outer (Sum.elim parts y)
    Refinement L R ∧ (∃ a : Accounting R outer, a.pairCount = 2) ∧
    ∀ ω : FormField n d, IsCrForm (some 0) O ω →
      patchChainIntegral ω (chain L) = patchChainIntegral ω (chain outer)

def endpoint (b : Bool) : E 1 := faceInsertion (k := 0) 0 b 0

def halves (i : Fin 2) : Set (E 1) :=
  {u | (i.val : ℝ) / 2 ≤ u 0 ∧ u 0 ≤ ((i.val : ℝ) + 1) / 2}

end Model
open Model

def splitType : Prop :=
  ∀ {d n m} {O : Set (E n)} {P : Fin m → Piece d O}
    (x : Occurrence P) (y : Fin 2 → Occurrence P),
    (P x.owner.1).body.isRight = false →
    ∀ (S : Fin 2 → Set (E d)) (hj : ∀ i, Jordan (S i))
      (hs : ∀ i, S i ⊆ x.weighted.patch.region),
    x.weighted.patch.region = ⋃ i, S i →
    (∀ i j, i ≠ j → ContentZero (S i ∩ S j)) →
    ∀ δ : Fin 2 → ℤ,
    (∀ i, Transport (restrictWeighted x.weighted (S i) (hj i) (hs i)) (y i).weighted (δ i)) →
    (∀ i, (y i).multiplicity * signInt (y i).orientation =
      -(x.multiplicity * signInt x.orientation) * δ i) →
    Split x y S hj hs

/-- Applies to any oriented regular chart patch, in particular for the
outward-first orientation of an intrinsic boundary. The patch p itself
represents the cell face by equality on the cube (CellDisplay). -/
def adjacentType : Prop :=
  ∀ {n} {B : Set (E n)} (o : PositiveManifoldOrientation 1 1 B)
    (p : Patch 1 (univ : Set (E n))) (s : PointSign),
    RegularPiece o p s → p.region = cube 1 →
    p.map (endpoint true) ≠ p.map (endpoint false) →
    ∀ z : E n, ∃ (b : Bool) (c : Cell 1 2 (univ : Set (E n))) (t : PointSign)
      (hj : ∀ i, Jordan (halves i)) (hs : ∀ i, halves i ⊆ p.region)
      (f : E n →L[ℝ] ℝ),
      let q := fun i => restrictPatch p (halves i) (hj i) (hs i)
      let ω := exteriorDerivative (fun x => scalarCovector (V := E n) (f x))
      let A := t.val * patchIntegral p (fun _ => 1) ω
      let D := ∑ i, s.val * patchIntegral (q i) (fun _ => 1) ω
      t.val = (-1 : ℝ)^1 * (if b then 1 else -1) ∧ t.val = -s.val ∧
      (∀ x : cube 2, (c.toFun x).val =
        p.map (WithLp.toLp 2 (fun _ => x.val 0)) + (x.val 1 - if b then 1 else 0) • z) ∧
      EqOn p.map (cellExtension (cellFace c 1 b)) (cube 1) ∧
      p.region = ⋃ i, halves i ∧
      (∀ i j, i ≠ j → ContentZero (halves i ∩ halves j)) ∧
      (∀ i, RegularPiece o (q i) s) ∧
      (∀ {m} {P : Fin m → Piece 1 (univ : Set (E n))} (a w : Owner P),
        (P a.1).body.isRight = false → (P w.1).body.isRight = true →
        Refinement (P := P) (fun _ : Fin 1 => ⟨w, 1, s, plainPatch p⟩)
          (fun i : Fin 2 => ⟨w, 1, s, plainPatch (q i)⟩) ∧
        Split (P := P) ⟨a, 1, t, plainPatch p⟩
          (fun i => ⟨w, 1, s, plainPatch (q i)⟩) halves hj hs) ∧
      IsCrForm (some 0) univ ω ∧
      f (p.map (endpoint true)) ≠ f (p.map (endpoint false)) ∧
      A ≠ 0 ∧ D ≠ 0 ∧ A + D = 0

end Specs.NotesR057.D04.U173.SplitFace
