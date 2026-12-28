import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.WeightedStokes
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C15.FiniteGeometricUnionIntegral
import MathGenome.Internal.MultivariableAnalysis.Specs.D04.C06.MeasureBridge

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.GeometricStokes
open Set MeasureTheory
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteGeometricUnionIntegral.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model
open Specs.D04.C15.FiniteManifoldBoundaryAssembly.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model
open Specs.FourVolumeAnalysis.AN02.WeightedStokes

variable {d k n : ℕ} {O : Set (E n)}

def carrier (P : Piece d O) : Set (E n) :=
  Sum.elim (fun c => cellExtension c '' cube (d+1)) (fun M => M.carrier) P.body

/-- A cell may have identifications on the exceptional set.
There is no rank assumption on its parametrization. -/
def Single (P : Piece d O) (Z : Set (E n)) : Prop :=
  Sum.elim (fun c => InjOn (cellExtension c) (cube (d+1) \ cellExtension c ⁻¹' Z))
    (fun _ => True) P.body

/-- Integrate on the actual remaining parameter set with Lebesgue volume.
The original patch integral uses the D04 Jordan convention. -/
def cut (P : Patch k O) (Z : Set (E n)) (w : E n → ℝ) (η : FormField n k) :=
  ∫ x, (P.region \ P.map ⁻¹' Z).indicator (weightedCoefficient P w η) x

/-- Evaluate each oriented piece off Z. All subordinate signed partitions
and all chart representatives are allowed, with existence required. -/
def OnComplement (P : Piece d O) (Z : Set (E n)) (η : FormField n (d+1)) (v : ℝ) : Prop :=
  Sum.elim (fun c : Cell 1 (d+1) O =>
    (∫ x, (cube (d+1) \ cellExtension c ⁻¹' Z).indicator (cellCoefficient c η) x) = v)
    (fun M : CompactManifold d n O =>
      let T := SignedChartPartition M.orientation
        (topSupport (ambientRestriction (r := 1) (M := M.carrier) η))
      Nonempty T ∧ ∀ Q : T,
        let C := ∀ i, ChartPatch (O := O) (Q.chart i) (Q.weight i)
        Nonempty C ∧ ∀ L : C, (∑ i, (Q.sign i).val *
          cut (L i).patch Z (Q.weight i) η) = v) P.body

def patch_deletionType : Prop :=
  ∀ {k n : ℕ} {O : Set (E n)} (P : Patch k O) (s : AmbientSeams k n)
    (w : E n → ℝ) (η : FormField n k), ContinuousOn w O → IsCrForm (some 0) O η →
    Integrable ((P.region \ P.map ⁻¹' s.carrier).indicator (weightedCoefficient P w η)) volume ∧
    cut P s.carrier w η = patchIntegral P w η

/-- On the disjoint union off the common faces and lower pieces,
each point has exactly one owner and a single parameter on a cell.
Face deletion has its own strict dimension bound. -/
def geometricType : Prop :=
  ∀ {d n : ℕ} {A : Family d n} {B : Outer d A.domain} (D : Assembly A B)
    (s : AmbientSeams (d+1) n), (∀ j, A.weight j = 1) →
    (∀ j, Single (A.piece j) s.carrier) →
    (∀ i j, i ≠ j → carrier (A.piece i) ∩ carrier (A.piece j) ⊆ s.carrier) →
    ∀ ω : FormField n d, IsCrForm (some 1) A.domain ω →
    let U := ⋃ j, carrier (A.piece j)
    (∀ x ∈ U \ s.carrier, ∃! j, x ∈ carrier (A.piece j) ∧
      Sum.elim (fun c => ∃! u ∈ cube (d+1), cellExtension c u = x)
        (fun _ => True) (A.piece j).body) ∧
    ∃ I : Fin A.count → ℝ, (∀ j, HasBulkIntegral (A.piece j) ω (I j) ∧
      OnComplement (A.piece j) s.carrier (exteriorDerivative ω) (I j)) ∧
      (∑ j, I j) = (∑ t : Fin B.count, faceIntegral (faceAt A (D.index (.inl t))) ω) ∧
      (∑ j, I j) = (∑ t, faceIntegral (B.face t) ω) ∧
      ∀ z : AmbientSeams d n, (∑ j, I j) =
        ∑ t, (B.face t).sign.val * cut (B.face t).patch z.carrier (fun _ => 1) ω

def endpointsType : Prop :=
  ∀ {n : ℕ} {O : Set (E n)} (B : Outer 0 O) (ω : FormField n 0),
    (∑ t, faceIntegral (B.face t) ω) =
    ∑ t, (B.face t).sign.val * ω ((B.face t).patch.map 0) (fun i => Fin.elim0 i)
end Specs.FourVolumeAnalysis.AN02.GeometricStokes
