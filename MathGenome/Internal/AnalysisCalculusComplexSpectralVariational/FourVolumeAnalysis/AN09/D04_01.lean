import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D04_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.SingularPairs

namespace FourVolumeAnalysis.AN09
open ContinuousLinearMap Filter ExpandedFA.CompactSpectral SingularApproximation

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

omit [CompleteSpace H] [CompleteSpace K] in
private theorem ballCompact (A : H →L[ℂ] K) (h : IsCompactOperator A) :
    ExpandedFA.Compactness.DefinitionsSpec.IsCompactLinearMapValue A.toLinearMap :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall A.toLinearMap zero_lt_one).mp h

theorem singularSeq_best : Specs.singularSeq_best := by
  intro H K _ _ _ _ _ _ A h n
  exact (best_approximation ℂ H K A (ballCompact A h) (n+1) (Nat.succ_pos n)).1

theorem singularSeq_truncation : Specs.singularSeq_truncation := by
  intro H K _ _ _ _ _ _ A h n S
  obtain ⟨q, hc, he, ho, hr, hd, _, hf⟩ :=
    (best_approximation ℂ H K A (ballCompact A h) (n+1) (Nat.succ_pos n)).2 S
  exact ⟨q, Nat.le_of_lt_succ hc, he, ho, hr, hd, hf⟩

theorem singularSeq_zero : Specs.singularSeq_zero := by
  intro H K _ _ _ _ _ _ A h
  obtain ⟨S⟩ := SingularExpansion.compact_singular_system ℂ H K A (ballCompact A h)
  obtain ⟨q, hc, _, _, _, hd, _⟩ := singularSeq_truncation A h 0 S
  rw [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)] at hd
  simpa [Spec.TruncationValue] using hd.symm

theorem singularSeq_ideal : Specs.singularSeq_ideal := by
  intro H K _ _ _ _ _ _ X Y _ _ _ _ _ _ A B C h n
  exact singularValue_ideal ℂ H K X Y A B C (ballCompact A h) (n+1) (Nat.succ_pos n)

private theorem diffBound (A D : H →L[ℂ] K) (ha : IsCompactOperator A)
    (hd : IsCompactOperator D) (n : ℕ) :
    Specs.singularSeqValue A n - Specs.singularSeqValue D n ≤ ‖A - D‖ := by
  rw [singularSeq_best A ha, singularSeq_best D hd, sub_le_comm]
  apply le_approximationNumber ℂ H K D (n+1) (Nat.succ_pos n)
  intro F hr
  rw [sub_le_iff_le_add']
  exact (approximationNumber_le_error ℂ H K A F _ hr).trans (norm_sub_le_norm_sub_add_norm_sub A D F)

theorem singularSeq_lipschitz : Specs.singularSeq_lipschitz := by
  intro H K _ _ _ _ _ _ A D ha hd n
  refine abs_sub_le_iff.mpr ⟨diffBound A D ha hd n, ?_⟩
  rw [norm_sub_rev]
  exact diffBound D A hd ha n

private theorem adjointTest (F : H →L[ℂ] K) {n : ℕ}
    (hr : F.toLinearMap.rank < (n : Cardinal)) :
    IsCompactOperator (adjoint F) ∧ (adjoint F).toLinearMap.rank < (n : Cardinal) := by
  let : FiniteDimensional ℂ F.range :=
    (Module.rank_lt_aleph0_iff (R := ℂ) (M := F.range)).mp
      (hr.trans Cardinal.natCast_lt_aleph0)
  have he : adjoint F = F.rangeRestrict.adjoint.comp F.range.subtypeL.adjoint := by
    rw [← ContinuousLinearMap.adjoint_comp]
    rfl
  rw [he]
  refine ⟨(isCompactOperator_of_locallyCompactSpace_rng F.rangeRestrict.adjoint).comp_clm _, ?_⟩
  exact rank_comp_lt (ContinuousLinearMap.id ℂ F.range) F.rangeRestrict.adjoint
    F.range.subtypeL.adjoint ((LinearMap.rank_le_domain _).trans_lt hr)

private theorem adjointBound (A : H →L[ℂ] K) (h : IsCompactOperator A)
    (ha : IsCompactOperator (adjoint A)) (n : ℕ) :
    Specs.singularSeqValue (adjoint A) n ≤ Specs.singularSeqValue A n := by
  rw [singularSeq_best A h, singularSeq_best _ ha]
  apply le_approximationNumber ℂ H K A (n+1) (Nat.succ_pos n)
  intro F hr
  have ht := approximationNumber_le_error ℂ K H (adjoint A) (adjoint F) _ (adjointTest F hr).2
  rwa [← map_sub, adjoint.norm_map] at ht

theorem singularSeq_adjoint : Specs.singularSeq_adjoint := by
  intro H K _ _ _ _ _ _ A h
  obtain ⟨S⟩ := SingularExpansion.compact_singular_system ℂ H K A (ballCompact A h)
  have approx (n : ℕ) : ∃ F : H →L[ℂ] K, IsCompactOperator (adjoint F) ∧
      ‖F - A‖ = Specs.singularSeqValue A n := by
    obtain ⟨q, _, _, _, hr, hd, _⟩ := singularSeq_truncation A h n S
    exact ⟨_, (adjointTest _ hr).1, (norm_sub_rev _ _).trans hd⟩
  choose F hc he using approx
  have ht : Tendsto F atTop (nhds A) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [he]
    exact (singularSeq_properties A h).2.2.1
  have ha : IsCompactOperator (adjoint A) :=
    isCompactOperator_of_tendsto (adjoint.continuous.tendsto A |>.comp ht)
      (Eventually.of_forall hc)
  refine ⟨ha, funext fun n => le_antisymm (adjointBound A h ha n) ?_⟩
  simpa only [adjoint_adjoint] using adjointBound (adjoint A) ha (by simpa) n

end FourVolumeAnalysis.AN09
