import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.FaceMatch
import MathGenome.Internal.MultivariableAnalysis.D04.C15.FiniteGeometricPatchIntegrals

noncomputable section
namespace FourVolumeAnalysis.AN02.FaceMatch
open Specs.FourVolumeAnalysis.AN02.FaceMatch
open Specs.FourVolumeAnalysis.AN02.PieceFaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model

theorem endpoint : endpointType := by
  intro n O P ω
  change P.sign.val * D04.JordanRegions.regionIntegral (fun x : P.patch.region => weightedCoefficient P.patch (fun _ => 1) ω x) = _
  rw [((D04.JordanRegions.zero_dimension P.patch.region).2.2 _).2, dite_eq_left (P.point rfl)]
  unfold weightedCoefficient
  rw [one_mul]
  congr 1
  unfold Specs.D04.C15.FiniteGeometricPatchIntegrals.Model.coefficient
    Specs.D04.C13.PullbackCalculus.Model.pullback
  rw [AlternatingMap.compLinearMap_apply]
  exact congrArg (ω (P.patch.map 0)) (Subsingleton.elim _ _)

theorem directed_integral : directed_integralType := by
  intro d n O a P Q h ω hω
  unfold Specs.FourVolumeAnalysis.AN02.PieceFaces.Model.Directed at h
  split at h
  · subst d
    rw [endpoint P ω, endpoint Q ω, h.1, h.2, mul_assoc]
  · obtain ⟨δ, e, hm, hs⟩ := h
    have hc : IsCrForm (some 0) O ω :=
      ⟨hω.1, fun I => ((D04.crOn_iff_contDiffOn 1 O _ hω.1).mp (hω.2 I)).continuousOn⟩
    rw [D04.GeometricPatches.local_reparametrization P.patch Q.patch δ.val δ.property
      e hm ω hc (fun _ => 1) continuousOn_const, ← mul_assoc, hs, mul_assoc]

theorem face_cancel : face_cancelType := by
  intro d n O P Q h ω hω
  rw [directed_integral h ω hω, neg_one_mul, neg_add_cancel]

end FourVolumeAnalysis.AN02.FaceMatch
