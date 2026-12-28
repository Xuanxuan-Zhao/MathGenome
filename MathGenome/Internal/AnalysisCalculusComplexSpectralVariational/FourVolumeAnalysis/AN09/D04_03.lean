import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealHolder
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.BasisTrace
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealTruncation

namespace FourVolumeAnalysis.AN09
open Filter ExpandedFA.CompactSpectral
open FourVolumeAnalysis.AN09.Specs (schattenNormValue)

private theorem traceLimit {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →L[ℂ] H) (F : ℕ → H →L[ℂ] H)
    (g : ℕ → ℝ) (hg : Tendsto g atTop (nhds 0))
    (hf : ∀ n, MemSchatten 1 (F n))
    (he : ∀ n, MemSchatten 1 (T - F n) ∧ schattenNorm 1 (T - F n) ≤ g n) :
    Tendsto (fun n => idealTrace (F n)) atTop (nhds (idealTrace T)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hg
  have h := (idealTrace_add (T - F n) (F n) (he n).1 (hf n)).2
  rw [sub_add_cancel] at h
  rw [norm_sub_rev, h, add_sub_cancel_right]
  exact (idealTrace_bound _ (he n).1).trans (he n).2

theorem idealTrace_conjugate : Specs.idealTrace_conjugate := by
  intro H K _ _ _ _ _ _ A B p q hpq ha hb
  have hab : 1 / (1 : ℝ) = 1 / p + 1 / q := (div_one _).trans hpq
  have hba := hab.trans (add_comm _ _)
  refine ⟨(schattenHolder B A le_rfl hba hb ha).1,
    (schattenHolder A B le_rfl hab ha hb).1, ?_⟩
  have hc : IsCompactOperator A := ha.2.1
  obtain ⟨S⟩ := SingularExpansion.compact_singular_system ℂ H K A
    ((isCompactOperator_iff_isCompact_closure_image_closedBall A.toLinearMap zero_lt_one).mp hc)
  choose t ht using fun n => singularSeq_truncation A hc n S
  let F := fun n => SingularApproximation.Spec.TruncationValue A S (t n)
  obtain ⟨hr, _, hs⟩ := idealTruncation A hc S t
    (fun n => ⟨(ht n).1, (ht n).2.1, (ht n).2.2.1⟩)
  obtain ⟨he, hl⟩ := hs p ha
  have hf (n : ℕ) : MemSchatten 1 (F n) :=
    memSchatten_finiteRank _ _
      ((Module.rank_lt_aleph0_iff (R := ℂ) (M := (F n).range)).mp
        ((hr n).1.trans Cardinal.natCast_lt_aleph0)) le_rfl
  have cyc (n : ℕ) := idealTrace_cyclic (F n) B (.inl (hf n))
  have left := traceLimit (B.comp A) (fun n => B.comp (F n))
    (fun n => schattenNormValue q B * schattenNormValue p (A - F n))
    (by simpa only [mul_zero] using hl.const_mul (schattenNormValue q B))
    (fun n => (cyc n).1) (fun n => by
      rw [← ContinuousLinearMap.comp_sub]
      exact schattenHolder B (A - F n) le_rfl hba hb (he n))
  have right := traceLimit (A.comp B) (fun n => (F n).comp B)
    (fun n => schattenNormValue p (A - F n) * schattenNormValue q B)
    (by simpa only [zero_mul] using hl.mul_const (schattenNormValue q B))
    (fun n => (cyc n).2.1) (fun n => by
      rw [← ContinuousLinearMap.sub_comp]
      exact schattenHolder (A - F n) B le_rfl hab (he n) hb)
  exact tendsto_nhds_unique (left.congr' (Eventually.of_forall fun n => (cyc n).2.2)) right

theorem productHolderAndTrace : Specs.productHolderAndTrace :=
  ⟨schattenHolder, schattenHolderLeftInfty, schattenHolderRightInfty,
    schattenHolderInfty, @idealTrace_basis, @idealTrace_bound,
    idealTrace_conjugate, @idealTrace_cyclic⟩

end FourVolumeAnalysis.AN09
