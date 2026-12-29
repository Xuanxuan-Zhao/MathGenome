import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.FiberVolume
import Mathlib.Analysis.Normed.Affine.MazurUlam

noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped InnerProductSpace ENNReal
namespace JointExpansions.AN16.FiberVolume

private theorem splitVolume {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] (V : Submodule ℝ H) :
    MeasurePreserving (fun p : V × Vᗮ => p.1.val + p.2.val)
      ((volume : Measure V).prod (volume : Measure Vᗮ)) volume :=
  V.orthogonalDecomposition.symm.measurePreserving.comp (WithLp.volume_preserving_toLp V Vᗮ)

theorem addition : Expected.addition := by
  intro n V
  exact splitVolume V

theorem iterateSplit : Expected.iterateSplit := by
  intro H _ _ _ _ _ V A B _ _ μ ν _ _ a b ha hb
  exact (splitVolume V).comp (ha.prod hb)

theorem zeroVolume : Expected.zeroVolume := by
  intro H _ _ _ _ _ h
  let : IsEmpty (Fin (Module.finrank ℝ H)) := by rw [h]; infer_instance
  let e := (stdOrthonormalBasis ℝ H).repr.symm
  rw [← e.measurePreserving.map_eq, volume_euclideanSpace_eq_dirac,
    Measure.map_dirac, map_zero]

theorem unitLine : Expected.unitLine := by
  intro n v
  exact LinearIsometryEquiv.measurePreserving _

theorem directionSplit : Expected.directionSplit := by
  intro n v
  have h : MeasurePreserving (fun p : ℝ × perp v => p.1 • (v : E n) + p.2.val)
      (offsetVolume.prod (subspaceVolume (perp v))) (euclideanVolume n) :=
    by
      have hu := unitLine v
      unfold offsetVolume at hu
      exact (addition (Submodule.span ℝ {(v : E n)})).comp
        (hu.prod (MeasurePreserving.id (volume : Measure (perp v))))
  refine ⟨h, ?_⟩
  unfold subspaceVolume offsetVolume at *
  simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, add_comm] using
    h.comp (Measure.measurePreserving_swap (μ := (volume : Measure (perp v))) (ν := (volume : Measure ℝ)))

theorem fubini : Expected.fubini := by
  intro H _ _ _ _ _ V F _ _ _ f hf
  have h := splitVolume V
  have hi := h.integrable_comp_of_integrable hf
  have hm := hf.aestronglyMeasurable
  rw [← h.map_eq] at hm ⊢
  rw [integral_map h.measurable.aemeasurable hm]
  exact integral_prod _ hi

theorem tonelli : Expected.tonelli := by
  intro H _ _ _ _ _ V f hf
  have h := splitVolume V
  have hm := hf.comp_quasiMeasurePreserving h.quasiMeasurePreserving
  rw [← h.map_eq] at hf ⊢
  rw [lintegral_map' hf h.measurable.aemeasurable]
  exact lintegral_prod _ hm

theorem fiberIsometry : Expected.fiberIsometry := by
  intro n m V W e
  have h := (measurePreserving_add_right volume (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving
  simp only [Function.comp_def, IsometryEquiv.toRealLinearIsometryEquiv_apply,
    sub_add_cancel] at h
  exact h

end JointExpansions.AN16.FiberVolume
