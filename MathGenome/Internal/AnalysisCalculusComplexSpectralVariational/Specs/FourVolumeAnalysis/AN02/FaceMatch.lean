import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.PieceFaces

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.FaceMatch
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model

def endpointType : Prop :=
  ∀ {n : ℕ} {O : Set (E n)} (P : Face 0 O) (ω : FormField n 0),
    P.sign.val * patchIntegral P.patch (fun _ => 1) ω =
      P.sign.val * ω (P.patch.map 0) 0

def directed_integralType : Prop :=
  ∀ {d n : ℕ} {O : Set (E n)} {a : ℝ} {P Q : Face d O},
    Directed a P Q → ∀ ω : FormField n d, IsCrForm (some 1) O ω →
    P.sign.val * patchIntegral P.patch (fun _ => 1) ω =
      a * (Q.sign.val * patchIntegral Q.patch (fun _ => 1) ω)

def face_cancelType : Prop :=
  ∀ {d n : ℕ} {O : Set (E n)} {P Q : Face d O},
    Directed (-1) P Q → ∀ ω : FormField n d, IsCrForm (some 1) O ω →
    P.sign.val * patchIntegral P.patch (fun _ => 1) ω +
      Q.sign.val * patchIntegral Q.patch (fun _ => 1) ω = 0

end Specs.FourVolumeAnalysis.AN02.FaceMatch
