import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealTruncation
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_01

namespace FourVolumeAnalysis.AN09
open Filter ExpandedFA.CompactSpectral SingularApproximation
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem shiftError (A : H →L[ℂ] K) (ha : IsCompactOperator A)
    (S : SingularExpansion.Spec.SingularSystem ℂ H K A)
    (m : ℕ) (s : Finset S.Index) (hc : s.card ≤ m)
    (hf : s.card = m ∨ ∀ j, j ∈ s)
    (ho : ∀ i ∈ s, ∀ j, j ∉ s → S.sigma j ≤ S.sigma i)
    (he : IsCompactOperator (A - truncation A S s)) (n : ℕ) :
    Specs.singularSeqValue (A - truncation A S s) n = Specs.singularSeqValue A (n+m) := by
  classical
  rw [singularSeq_best _ he]
  apply le_antisymm
  · obtain ⟨t, ht, _, _, _, hd, _⟩ := singularSeq_truncation A ha (n+m) S
    change ‖A - truncation A S t‖ = _ at hd
    by_cases hst : s ⊆ t
    · have hcard : (t \ s).card ≤ n := by
        rcases hf with h | h
        · rw [Finset.card_sdiff_of_subset hst, h]
          omega
        · rw [Finset.sdiff_eq_empty_iff_subset.mpr (show t ⊆ s from fun j _ => h j)]
          simp
      have hr := truncation_rank_le ℂ H K A S (t \ s)
      apply (approximationNumber_le_error ℂ H K _ (truncation A S (t \ s)) (n+1)
        (hr.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hcard))).trans
      rw [sub_sub, add_comm, show truncation A S (t \ s) + truncation A S s =
        truncation A S t from Finset.sum_sdiff hst]
      exact hd.le
    · obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp hst
      apply (approximationNumber_le_error ℂ H K _ 0 (n+1) (by simp)).trans
      rw [sub_zero, ← hd]
      exact truncation_error_le A S s (norm_nonneg _) fun j hj =>
        (ho i hi j hj).trans (omitted_value_le_error ℂ H K A S t i hit)
  · rw [singularSeq_best A ha]
    apply le_approximationNumber ℂ H K _ (n+1) (Nat.succ_pos n)
    intro G hg
    rw [Nat.cast_succ, ← Cardinal.succ_natCast, Order.lt_succ_iff] at hg
    rw [sub_sub, add_comm (truncation A S s) G]
    apply approximationNumber_le_error
    refine (LinearMap.rank_add_le G.toLinearMap (truncation A S s).toLinearMap).trans_lt ?_
    refine (add_le_add hg (truncation_rank_le ℂ H K A S s)).trans_lt ?_
    rw [← Nat.cast_add]
    exact_mod_cast Nat.lt_succ_of_le (Nat.add_le_add_left hc n)

theorem idealTruncation : Specs.idealTruncation := by
  intro H K _ _ _ _ _ _ A ha S q hq F
  have hr (m : ℕ) : (F m).toLinearMap.rank < ((m+1 : ℕ) : Cardinal) :=
    (truncation_rank_le ℂ H K A S (q m)).trans_lt (by
      exact_mod_cast Nat.lt_succ_of_le (hq m).1)
  have he (m : ℕ) : IsCompactOperator (A - F m) := by
    let : FiniteDimensional ℂ (F m).range :=
      (Module.rank_lt_aleph0_iff (R := ℂ) (M := (F m).range)).mp
        ((hr m).trans Cardinal.natCast_lt_aleph0)
    exact ha.sub ((isCompactOperator_of_locallyCompactSpace_dom (F m).rangeRestrict).clm_comp
      (F m).range.subtypeL)
  have hs (m n : ℕ) : Specs.singularSeqValue (A - F m) n = Specs.singularSeqValue A (n+m) :=
    shiftError A ha S m (q m) (hq m).1 (hq m).2.1 (hq m).2.2 (he m) n
  refine ⟨fun m => ⟨hr m, he m, hs m, ?_⟩, ?_, ?_⟩
  · intro x
    change HasSum _ (A x - truncation A S (q m) x)
    rw [truncation_apply]
    exact (q m).hasSum_iff_compl.mp (S.expansion x)
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    have hn (m : ℕ) : ‖F m - A‖ = Specs.singularSeqValue A m := by
      rw [norm_sub_rev, ← singularSeq_zero _ (he m), hs, zero_add]
    simp only [hn]
    exact (singularSeq_properties A ha).2.2.1
  · intro p hp
    obtain ⟨hp, _, ht⟩ := hp
    constructor
    · intro m
      refine ⟨hp, he m, ?_⟩
      simp only [hs]
      exact (summable_nat_add_iff m).mpr ht
    · have hpos : 0 < 1 / p := one_div_pos.mpr (zero_lt_one.trans_le hp)
      have hlim := ((Real.continuous_rpow_const hpos.le).tendsto 0).comp
        (tendsto_sum_nat_add (fun n => Specs.singularSeqValue A n ^ p))
      simp only [Specs.schattenNormValue, hs]
      simpa only [Function.comp_def, Real.zero_rpow hpos.ne'] using hlim

end FourVolumeAnalysis.AN09
