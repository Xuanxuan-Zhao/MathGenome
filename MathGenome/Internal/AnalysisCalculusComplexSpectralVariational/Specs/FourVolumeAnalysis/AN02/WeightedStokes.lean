import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.FaceExpansion
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.FaceMatch

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.WeightedStokes
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.GeneralizedStokes.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model

variable {d n : ℕ} {O : Set (E n)}

def faceIntegral (F : Face d O) (ω : FormField n d) : ℝ :=
  F.sign.val * patchIntegral F.patch (fun _ => 1) ω

/-- The integral of dω on a piece, using the D04 integral for its body. -/
def HasBulkIntegral (P : Piece d O) (ω : FormField n d) (r : ℝ) : Prop :=
  Sum.elim (fun c : Cell 1 (d+1) O =>
    Specs.D04.C06.DarbouxIntegral.Model.Integrable
      (cellCoefficient c (exteriorDerivative ω)) (cubeBox (d+1)) ∧
    cellIntegral c (exteriorDerivative ω) = r)
    (fun M : Specs.D04.C15.FiniteManifoldBoundaryAssembly.Model.CompactManifold d n O =>
      HasPositiveIntegral M.orientation
        (tangentRestriction 1 (d+1) M.carrier (exteriorDerivative ω)) r) P.body

def weightedType : Prop :=
  ∀ {d n : ℕ} {A : Family d n} {B : Outer d A.domain} (D : Assembly A B)
    (ω : FormField n d), IsCrForm (some 1) A.domain ω →
    ∃ I : Fin A.count → ℝ, (∀ j, HasBulkIntegral (A.piece j) ω (I j)) ∧
      (∑ j, A.weight j * I j) =
        (∑ t : Fin B.count, weightAt A (D.index (.inl t)) *
          faceIntegral (faceAt A (D.index (.inl t))) ω) ∧
      (∑ j, A.weight j * I j) = ∑ t, B.weight t * faceIntegral (B.face t) ω

def unweightedType : Prop :=
  ∀ {d n : ℕ} {A : Family d n} {B : Outer d A.domain} (D : Assembly A B),
    (∀ j, A.weight j = 1) → ∀ ω : FormField n d, IsCrForm (some 1) A.domain ω →
    ∃ I : Fin A.count → ℝ, (∀ j, HasBulkIntegral (A.piece j) ω (I j)) ∧
      (∑ j, I j) =
        (∑ t : Fin B.count, faceIntegral (faceAt A (D.index (.inl t))) ω) ∧
      (∑ j, I j) = ∑ t, faceIntegral (B.face t) ω

end Specs.FourVolumeAnalysis.AN02.WeightedStokes
