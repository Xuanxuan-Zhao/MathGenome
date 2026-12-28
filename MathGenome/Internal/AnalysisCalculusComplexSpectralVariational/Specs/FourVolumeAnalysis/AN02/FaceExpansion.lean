import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.PieceFaces

noncomputable section
namespace Specs.FourVolumeAnalysis.AN02.FaceExpansion
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C13.ExteriorDerivative.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.GeneralizedStokes.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open Specs.D04.C15.FiniteManifoldBoundaryAssembly.Model
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model

def face_integrableType : Prop :=
  ∀ {d n : ℕ} {O : Set (E n)} (F : Face d O) (ω : FormField n d),
    IsCrForm (some 1) O ω →
    Specs.D04.C06.JordanRegions.Model.RegionIntegrable
      (fun x : F.patch.region => weightedCoefficient F.patch (fun _ => 1) ω x)

def point_faceType : Prop :=
  ∀ {n : ℕ} {O : Set (E n)} (F : Face 0 O) (ω : FormField n 0),
    F.sign.val * patchIntegral F.patch (fun _ => 1) ω =
      F.sign.val * ω (F.patch.map 0) (fun i => Fin.elim0 i)

def manifold_expansionType : Prop :=
  ∀ {d n m : ℕ} {O : Set (E n)} (M : CompactManifold d n O)
    (F : Fin m → Face d O), ManifoldDisplay M F →
    ∀ ω : FormField n d, IsCrForm (some 1) O ω →
    HasPositiveIntegral M.orientation
      (tangentRestriction 1 (d+1) M.carrier (exteriorDerivative ω))
      (∑ t, (F t).sign.val * patchIntegral (F t).patch (fun _ => 1) ω)

def cell_expansionType : Prop :=
  ∀ {d n m : ℕ} {O : Set (E n)} (c : Cell 1 (d+1) O)
    (F : Fin m → Face d O), CellDisplay c F →
    ∀ ω : FormField n d, IsCrForm (some 1) O ω →
    Specs.D04.C06.DarbouxIntegral.Model.Integrable
      (cellCoefficient c (exteriorDerivative ω)) (cubeBox (d+1)) ∧
    cellIntegral c (exteriorDerivative ω) =
      ∑ t, (F t).sign.val * patchIntegral (F t).patch (fun _ => 1) ω

end Specs.FourVolumeAnalysis.AN02.FaceExpansion
