import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Coding.Readings
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineFinite

open MeasureTheory
open OrdinaryV89
open AffineRecords AffineModelSpec AffineFieldsSpec AffineReadingFieldSpec

namespace ShiftLimits.Coding.Readings

theorem finiteReadings : ReadingsSpec.finiteReadingsStatement := by
  classical
  intro k v A V B ε hV hbound hε
  obtain ⟨q, s, decoder, hdecoder, hbounded, herror⟩ :=
    AffineFinite.finiteReadings A V B ε hV hbound hε
  let index := s.equivFin
  have hreading (i : Fin s.card) : IsFiniteReading A (index.symm i).val.val :=
    (index.symm i).val.property
  choose a b W hb hW hfinite heq using hreading
  let reindex (x : ℝ × Phases k × ZMod q.val × (Fin s.card → ℂ)) :
      ℝ × Phases k × ZMod q.val × (s → ℂ) :=
    (x.1, x.2.1, x.2.2.1, fun G => x.2.2.2 (index G))
  have hreindex : Measurable reindex :=
    measurable_fst.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.fst.prodMk
      (Measurable.of_eval fun G => (measurable_pi_apply (index G)).comp
        measurable_snd.snd.snd)))
  let coords (y : PositiveRecord k) :=
    (A.prefixModel.u y, y.val.2.2.1, ProfiniteInt.residue q.val (A.prefixModel.z y),
      fun i => W i (shiftAt A (b i) (A.prefixModel.D (a i) y)))
  have hcoords (y : PositiveRecord k) :
      reindex (coords y) =
        (A.prefixModel.u y, y.val.2.2.1, ProfiniteInt.residue q.val (A.prefixModel.z y),
          fun G : s => G.val.val y) := by
    have hr (G : s) :
        W (index G) (shiftAt A (b (index G)) (A.prefixModel.D (a (index G)) y)) =
          G.val.val y := by
      simpa only [index.symm_apply_apply] using (congrFun (heq (index G)) y).symm
    simp only [reindex, coords, hr]
  have hcoords_meas : Measurable[completedSpace A] coords := by
    have hbase : (inferInstance : MeasurableSpace (PositiveRecord k)) ≤ completedSpace A :=
      fun _ h => h.nullMeasurableSet
    have hu := A.prefixModel.measurable_u.mono hbase le_rfl
    have hphase : Measurable (fun y : PositiveRecord k => y.val.2.2.1) :=
      measurable_subtype_coe.snd.snd.fst
    have hz := ((ProfiniteInt.continuous_residue q.val).measurable.comp
      A.prefixModel.measurable_z).mono hbase le_rfl
    have hread (i : Fin s.card) :
        Measurable[completedSpace A] (fun y => W i (shiftAt A (b i) (A.prefixModel.D (a i) y))) := by
      have hnull : NullMeasurable (W i) (reference A) :=
        (hW i).mono (AffineFields.dilationInvariantUnder_le_completedSpace A Set.univ) le_rfl
      have hmap := (AffineReference.shift_nonsingular A (b i)).quasiMeasurePreserving.comp
        (AffineReference.dilation_nonsingular A (a i))
      exact hnull.comp_quasiMeasurePreserving hmap
    let _ : MeasurableSpace (PositiveRecord k) := completedSpace A
    exact hu.prodMk ((hphase.mono hbase le_rfl).prodMk (hz.prodMk (Measurable.of_eval hread)))
  refine ⟨q, s.card, a, b, W, decoder ∘ reindex, fun i => ⟨hb i, hW i, hfinite i⟩,
    hdecoder.comp hreindex, (hdecoder.comp hreindex).comp hcoords_meas, ?_, ?_⟩
  · intro y
    simpa only [Function.comp_apply, ← hcoords y] using hbounded y
  · change (∫ y, |V y - decoder (reindex (coords y))| ^ 2 ∂A.prefixModel.M B) < ε
    simpa only [hcoords] using herror

end ShiftLimits.Coding.Readings
