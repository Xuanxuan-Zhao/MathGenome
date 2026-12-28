import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.D01_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN04.RadialParseval

noncomputable section
open MeasureTheory Filter
open ExpandedFA.PartIV.HardyDisk hiding Disk Circle disk

namespace FourVolumeAnalysis.AN04.D01_03
open HardySpec

theorem coefficients : D01_03Spec.coefficients := RadialParseval.membership

theorem boundaryModel : D01_03Spec.boundaryModel := by
  obtain ⟨E, hEval, hi, hrange, hnorm, hcoeff⟩ := RadialParseval.model
  obtain ⟨U, hU⟩ := boundary_unitary
  let A := LinearEquiv.ofInjective E hi
  refine ⟨boundary_closed, LinearMap.range E, A.symm.trans U.toLinearEquiv, hrange, ?_⟩
  intro f
  let b := A.symm f
  have he : E b = f.val := LinearEquiv.ofInjective_symm_apply E f
  dsimp only
  have hb : ((A.symm.trans U.toLinearEquiv) f).val = boundary b := hU b
  rw [hb, ← he]
  refine ⟨(boundary_norm b).trans (hnorm b).symm, ?_, ?_, ?_⟩
  · intro a ha
    have eq : a = fun n => b n := funext fun n => (hcoeff b a ha n).symm
    rw [eq]
    exact boundary_series b
  · obtain ⟨u, hu, ht⟩ := radial_convergence b
    refine ⟨u, ?_, ht⟩
    intro r h0 h1
    filter_upwards [hu r h0 h1] with t ht'
    let z : Disk := ⟨(r : ℂ) * η t, radial_point_mem_disk h0 h1 t⟩
    exact ht'.trans ((hEval b z).symm.trans (zeroExtend_apply (E b) z).symm)
  · intro z
    exact (hEval b z).trans (poisson_evaluation b z z.property).symm

end FourVolumeAnalysis.AN04.D01_03
