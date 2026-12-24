import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCover
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LChooseRow
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LExtraTime
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import Mathlib.Data.Fintype.EquivFin

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LChooseRow
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LExtraTime
open Filter Function MeasureTheory Set
open scoped ENNReal

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.LCompetition

theorem competitionCover_conditional
    (chooseRow : LChooseRow.chooseRecordRow_type)
    (extraTime : LExtraTime.firstEntryExtraTime_type) :
    LCover.competitionCover_type := by
  classical
  intro c Γ E μ U r α ν hreg hΓ hr hE hα hν m h hh
  obtain ⟨hne, hcompact, hfull, _⟩ :=
    entrySupportCircle hreg.1.1 hE hr hα hν
  let W := LEntries.entrySupport ν
  have hrows (w : W) := chooseRow hreg hΓ hr hE hα hν m h hh w.1 w.2
  choose x s ξ β p T ρ g hrow using hrows
  let B (w : W) := Base.disk w.1 (s w / 2)
  obtain ⟨I, hI⟩ := hcompact.elim_finite_subcover B (fun _ => Metric.isOpen_ball) (by
    intro w hw
    refine mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (half_pos ?_)⟩
    obtain ⟨_, _, _, _, _, hs, _⟩ := (hrow ⟨w, hw⟩).1
    exact hs)
  have hIne : I.Nonempty := by
    obtain ⟨w, hw⟩ := hne
    obtain ⟨v, hv, _⟩ := mem_iUnion₂.mp (hI hw)
    exact ⟨v, hv⟩
  let center (i : Fin I.card) : W := (I.equivFin.symm i).1
  let F : CompetitionFamily c U r α E ν h Γ m :=
    { M := I.card
      positive := Finset.card_pos.mpr hIne
      w := fun i => (center i).1
      s := fun i => s (center i)
      ξ := fun i => ξ (center i)
      β := fun i => β (center i)
      p := fun i => p (center i)
      T := fun i => T (center i)
      x := fun i => x (center i)
      ρ := fun i => ρ (center i)
      g := fun i => g (center i)
      row := fun i => (hrow (center i)).1
      covers := by
        intro w hw
        obtain ⟨v, hv, hwv⟩ := mem_iUnion₂.mp (hI hw)
        refine mem_iUnion.mpr ⟨I.equivFin ⟨v, hv⟩, ?_⟩
        change w ∈ B (center (I.equivFin ⟨v, hv⟩))
        simpa only [center, Equiv.symm_apply_apply] using hwv }
  have hdata (i : Fin F.M) : 0 < F.s i ∧ F.T i ∈ Scales.effectiveTimes c U r := by
    obtain ⟨_, _, _, _, _, hs, _, _, _, hT, _⟩ := F.row i
    exact ⟨hs, hT⟩
  have hneFin : (Finset.univ : Finset (Fin F.M)).Nonempty :=
    ⟨⟨0, F.positive⟩, Finset.mem_univ _⟩
  have hsmin : 0 < competitionMinScale F :=
    (Finset.lt_inf'_iff hneFin).mpr fun i _ => (hdata i).1
  have hTmax : competitionMaxTime F ∈ Scales.effectiveTimes c U r := by
    choose d hd hbound using fun i => (hdata i).2
    let dmin := Finset.univ.inf' hneFin d
    have hdmin : 0 < dmin := (Finset.lt_inf'_iff hneFin).mpr fun i _ => hd i
    refine ⟨dmin, hdmin, ?_⟩
    filter_upwards [Filter.eventually_all.mpr hbound] with n hn
    obtain ⟨i, hi, hmax⟩ := Finset.exists_mem_eq_sup Finset.univ hneFin (fun i => F.T i n)
    change ENNReal.ofReal (dmin * r n) ≤ Exp.b c (Finset.univ.sup fun i => F.T i n)
    rw [hmax]
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Finset.inf'_le d hi) (hr.1 n).le)).trans (hn i)
  have hhpos : 0 < (h : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hh)
  obtain ⟨δ, hδ, horbit⟩ :=
    extraTime hreg hΓ hr hE hα hν _ hTmax _ (div_pos hsmin hhpos)
  let O : Set ℂ := (⋃ i, competitionBall F i) ∩ {z | Metric.infDist z W < δ}
  have hO : IsOpen O :=
    (isOpen_iUnion fun _ => Metric.isOpen_ball).inter
      (isOpen_lt (Metric.continuous_infDist_pt W) continuous_const)
  have hOsub : W ⊆ O := fun z hz =>
    ⟨F.covers hz, by
      change Metric.infDist z W < δ
      simpa only [Metric.infDist_zero_of_mem hz] using hδ⟩
  have hpreimage (n : ℕ) :
      {x ∈ E | LEntries.rescaledFirstEntry c r α n x ∈ O} = competitionSource F δ n := by
    ext x
    exact and_assoc.symm
  have hmeas (n : ℕ) : MeasurableSet (competitionSource F δ n) := by
    rw [← hpreimage n]
    exact hE.2.1.inter ((measurableFirstEntry c r α n).2 hO.measurableSet)
  have hlim := entryOpenProportion hE.2.1 hν O hO
  simp only [hpreimage] at hlim
  have hmass : 1 ≤ (ν : Measure ℂ) O := hfull.symm.le.trans (measure_mono hOsub)
  have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by norm_num
  have harea := eventually_lt_of_lt_liminf (hhalf.trans_le (hmass.trans hlim))
  have hEfin : Base.planeArea E ≠ ∞ := (hE.1.measure_lt_top (μ := Base.planeArea)).ne
  refine ⟨F, δ, fun i => ⟨(center i).2, (hrow (center i)).2⟩,
    hsmin, hTmax, hδ, hmeas, ?_⟩
  filter_upwards [harea, horbit] with n hn hOrbit
  refine ⟨?_, fun x hx => ⟨hx.1.2, hOrbit x hx.1.1 hx.2⟩⟩
  have hmul := (ENNReal.le_div_iff_mul_le (Or.inl hE.2.2.1.ne')
    (Or.inl hEfin)).mp hn.le
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using hmul

end YeChenExp

theorem _root_.«YeChenExp».«competitionCover» : _root_.«Specs».«YeChenExp».«LCover».«competitionCover_type» :=
  @_root_.«YeChenExp».«competitionCover_conditional» (@_root_.«YeChenExp».«chooseRecordRow») (@_root_.«YeChenExp».«firstEntryExtraTime»)
