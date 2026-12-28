import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.FaceExpansion
import MathGenome.Internal.MultivariableAnalysis.D04.C15.FiniteManifoldBoundaryAssembly
import MathGenome.Internal.MultivariableAnalysis.D04.C15.CellStokesC1

noncomputable section
namespace FourVolumeAnalysis.AN02.FaceExpansion
open Specs.FourVolumeAnalysis.AN02.FaceExpansion
open Specs.D04.C01.EuclideanInterfaces.Model
open Specs.D04.C13.NormalizedFormsAndWedge.Model
open Specs.D04.C14.EmbeddedManifoldCharts.Model
open Specs.D04.C15.CellsChainsAndIntegrals.Model
open Specs.D04.C15.GeneralizedStokes.Model
open Specs.D04.C15.OrientedManifoldAndDensityIntegrals.Model
open Specs.D04.C15.FiniteGeometricPatchIntegrals.Model
open D04.ManifoldBoundaryAssembly

theorem face_integrable : face_integrableType := by
  intro d n O F ω h
  exact D04.GeometricPatches.weighted_integrable F.patch ω
    (D04.LocalStokes.form_C0 O ω h) _ continuousOn_const

theorem point_face : point_faceType := by
  intro n O F ω
  let f := fun x => ω x (fun i => Fin.elim0 i)
  have he : (fun y => scalarCovector (V := E n) (f y)) = ω := by
    funext y
    change scalarCovector (V := E n) (ω y (fun i => Fin.elim0 i)) = ω y
    rw [Subsingleton.elim (fun i : Fin 0 => (Fin.elim0 i : E n)) 0]
    exact scalarCovector.apply_symm_apply (ω y)
  have hp := D04.GeometricPatches.patch_zero_dimension F.patch (fun _ => 1) f
  rw [he, ite_eq_left (F.point rfl), one_mul] at hp
  exact congrArg (F.sign.val * ·) hp

theorem manifold_expansion : manifold_expansionType := by
  intro d n m O M F display ω h
  cases d with
  | zero =>
    obtain ⟨o, hout, e, he⟩ := display
    obtain ⟨I, hI, hb⟩ := signed_point_stokes M o hout ω h
    let : Fintype (intrinsicBoundary 1 1 M.carrier) := Fintype.ofEquiv _ e
    have hv := hb.2.2.2
    unfold zeroIntegral at hv
    rw [finsum_eq_sum_of_fintype, ← e.sum_comp] at hv
    rw [← hv] at hI
    convert hI using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [point_face, (he i).1, (he i).2]
    congr 1
    change ω (e i).val _ = ω (e i).val _
    exact congrArg (ω (e i).val) (Subsingleton.elim _ _)
  | succ d =>
    obtain ⟨o, hout, hr, Z, hz, hs, hp, hc⟩ := display
    obtain ⟨o', hout', I, hI, hb⟩ := D04Stokes.ambient_stokes_compact
      M.orientation M.compact O ω M.subset_domain h
    rw [outward_orientation_unique M.orientation o' o hout' hout] at hb
    have hv := D04Stokes.positive_integral_unique o _ hb
      (regular_display_integral o (boundary_compact M) (fun _ hx => M.subset_domain hx.1)
        (fun i => (F i).patch) (fun i => (F i).sign) hr Z hz hs hp hc ω
        (D04.LocalStokes.form_C0 O ω h))
    rw [hv] at hI
    exact hI

theorem cell_expansion : cell_expansionType := by
  intro d n m O c F display ω h
  obtain ⟨e, he⟩ := display
  refine ⟨D04.Cells.cellCoefficient_integrable c _ (D04.exteriorDerivative_continuous O ω h), ?_⟩
  have h0 := D04.LocalStokes.form_C0 O ω h
  have face (i : Fin (d+1)) (b : Bool) :
      patchIntegral (F (e (i,b))).patch (fun _ => 1) ω = cellIntegral (cellFace c i b) ω := by
    obtain ⟨P, hP, hm, hi⟩ := D04.GeometricPatches.cell_patch_exists (cellFace c i b)
    rw [← hi ω h0]
    apply D04.GeometricPatches.representative_independent _ _ ((he i b).1.trans hP.symm)
      _ ω h0 _ continuousOn_const
    rw [hm, (he i b).1]
    exact (he i b).2.1
  rw [D04.Cells.cell_stokes_c1 c O ω h (fun x => (c.toFun x).property),
    D04.Cells.boundaryIntegral_eq_sum, ← e.sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Fintype.sum_bool, face, (he i true).2.2, (he i false).2.2, ↓reduceIte,
    Bool.false_eq_true]
  ring

end FourVolumeAnalysis.AN02.FaceExpansion
