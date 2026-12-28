import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.IdealCompactness
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D04_01

namespace FourVolumeAnalysis.AN09
open ContinuousLinearMap Module Filter ExpandedFA.CompactSpectral.SingularApproximation
open scoped InnerProductSpace

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private theorem largeSpace (B : H →L[ℂ] K) {d : ℝ} (hd : 0 < d)
    (h : ∀ (E : Submodule ℂ H) [FiniteDimensional ℂ E], d < ‖B - B.comp E.starProjection‖)
    (n : ℕ) : ∃ E : Submodule ℂ H, FiniteDimensional ℂ E ∧ n ≤ finrank ℂ E ∧
      ∀ x ∈ E, d * ‖x‖ ≤ ‖B x‖ := by
  induction n with
  | zero => exact ⟨⊥, inferInstance, Nat.zero_le _, by simp⟩
  | succ n ih =>
    obtain ⟨E, hE, hn, he⟩ := ih
    let D := E ⊔ E.map ((adjoint B).comp B).toLinearMap
    have : FiniteDimensional ℂ D := by unfold D; infer_instance
    obtain ⟨u, hu, hub⟩ : ∃ u ∈ Dᗮ, d * ‖u‖ < ‖B u‖ := by
      by_contra! hf
      apply (h D).not_ge
      apply opNorm_le_bound _ hd.le
      intro x
      rw [sub_apply, comp_apply, ← map_sub]
      refine (hf _ (D.sub_starProjection_mem_orthogonal x)).trans ?_
      rw [← D.starProjection_orthogonal_val]
      exact mul_le_mul_of_nonneg_left (Dᗮ.norm_starProjection_apply_le x) hd.le
    have orth := (D.mem_orthogonal u).mp hu
    have hne : u ∉ E := by
      intro hx
      have hz := inner_self_eq_zero.mp (orth u (Submodule.mem_sup_left hx))
      simp [hz] at hub
    let V := E ⊔ Submodule.span ℂ {u}
    have : FiniteDimensional ℂ V := by unfold V; infer_instance
    have hlt : E < V := lt_of_le_not_ge le_sup_left fun hh =>
      hne (hh (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton u))))
    refine ⟨V, inferInstance, Nat.succ_le_of_lt (hn.trans_lt
      (Submodule.finrank_lt_finrank_of_lt hlt)), ?_⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
    have h1 : inner ℂ x (a • u) = 0 := by
      rw [inner_smul_right, orth x (Submodule.mem_sup_left hx), mul_zero]
    have h2 : inner ℂ (B x) (B (a • u)) = 0 := by
      rw [map_smul, inner_smul_right, ← adjoint_inner_left,
        orth (adjoint B (B x)) (Submodule.mem_sup_right (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)), mul_zero]
    have ha : d * ‖a • u‖ ≤ ‖B (a • u)‖ := by
      rw [map_smul, norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hub.le (norm_nonneg _)
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [map_add, mul_pow, sq ‖x + a • u‖, sq ‖B x + B (a • u)‖, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h1,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h2, mul_add,
      ← sq, ← sq, ← sq, ← sq,
      ← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (by positivity) (he x hx) _)
      (pow_le_pow_left₀ (by positivity) ha _)

private theorem singularLower (T : H →L[ℂ] K) (ht : IsCompactOperator T)
    (E : Submodule ℂ H) [FiniteDimensional ℂ E] {d : ℝ}
    (he : ∀ x ∈ E, d * ‖x‖ ≤ ‖T x‖) (i : ℕ) (hi : i < finrank ℂ E) :
    d ≤ Specs.singularSeqValue T i := by
  rw [singularSeq_best T ht]
  apply le_approximationNumber ℂ H K T _ (Nat.succ_pos i)
  intro F hr
  have : FiniteDimensional ℂ F.range :=
    (Module.rank_lt_aleph0_iff (R := ℂ) (M := F.range)).mp
      (hr.trans Cardinal.natCast_lt_aleph0)
  have small : finrank ℂ F.range < i + 1 := by
    have hh : (finrank ℂ F.range : Cardinal) < ((i+1 : ℕ) : Cardinal) := by
      rw [finrank_eq_rank]
      exact hr
    exact_mod_cast hh
  let f := F.rangeRestrict.toLinearMap.comp E.subtype
  by_contra! h
  have inj : Function.Injective f := by
    apply (injective_iff_map_eq_zero f).mpr
    intro x hx
    have hf : F x = 0 := congrArg Subtype.val hx
    have hl := (T - F).le_opNorm x
    rw [sub_apply, hf, sub_zero] at hl
    by_contra hn
    exact (he x x.property).not_gt (hl.trans_lt
      (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (show (x : H) ≠ 0 from
        fun e => hn (Subtype.ext e)))))
  exact small.not_ge (hi.trans_le (LinearMap.finrank_le_finrank_of_injective inj))

private theorem compressionBound (B : H →L[ℂ] K) (E : Submodule ℂ H)
    [FiniteDimensional ℂ E] {q C : ℝ} (hq : 0 < q)
    (hb : Specs.schattenNormValue q (B.comp E.starProjection) ≤ C) :
    IsCompactOperator (B.comp E.starProjection) ∧
    ∀ m : ℕ, ∑ i ∈ Finset.range m,
      Specs.singularSeqValue (B.comp E.starProjection) i ^ q ≤ C ^ q := by
  let T := B.comp E.starProjection
  have ht : IsCompactOperator T :=
    (isCompactOperator_of_locallyCompactSpace_rng (B.comp E.subtypeL)).comp_clm
      E.orthogonalProjectionOnto
  have : FiniteDimensional ℂ T.range := by
    apply Submodule.finiteDimensional_of_le (S₂ := E.map B.toLinearMap)
    rintro _ ⟨x,rfl⟩
    exact ⟨_, E.starProjection_apply_mem x, rfl⟩
  obtain ⟨hn, _, _, hz, _⟩ := singularSeq_properties T ht
  have hs : Summable (fun i => Specs.singularSeqValue T i ^ q) := by
    apply summable_of_ne_finset_zero (s := Finset.range (finrank ℂ T.range))
    intro i hi
    have hle := Nat.le_of_not_gt (mt Finset.mem_range.mpr hi)
    rw [(hz i).mpr, Real.zero_rpow hq.ne']
    change Module.rank ℂ T.range < _
    rw [← finrank_eq_rank]
    exact_mod_cast Nat.lt_succ_of_le hle
  have hp (i) := Real.rpow_nonneg (hn i) q
  have hp' : 0 ≤ ∑' i, Specs.singularSeqValue T i ^ q := tsum_nonneg hp
  change (∑' i, Specs.singularSeqValue T i ^ q) ^ (1 / q) ≤ C at hb
  rw [one_div] at hb
  have hl := Real.rpow_le_rpow (Real.rpow_nonneg hp' _) hb hq.le
  rw [Real.rpow_inv_rpow hp' hq.ne'] at hl
  exact ⟨ht, fun m => (hs.sum_le_tsum _ (fun i _ => hp i)).trans hl⟩

private theorem approximate (B : H →L[ℂ] K) {q C : ℝ} (hq : 0 < q)
    (hb : ∀ (E : Submodule ℂ H) [FiniteDimensional ℂ E],
      Specs.schattenNormValue q (B.comp E.starProjection) ≤ C)
    (d : ℝ) (hd : 0 < d) :
    ∃ T : H →L[ℂ] K, ‖T - B‖ ≤ d ∧ IsCompactOperator T ∧
      ∀ m : ℕ, ∑ i ∈ Finset.range m, Specs.singularSeqValue T i ^ q ≤ C ^ q := by
  by_contra hn
  have far (E : Submodule ℂ H) [FiniteDimensional ℂ E] :
      d < ‖B - B.comp E.starProjection‖ := by
    rw [norm_sub_rev]
    exact lt_of_not_ge fun h => hn ⟨_, h, compressionBound B E hq (hb E)⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (C ^ q / d ^ q)
  obtain ⟨E, hE, hdim, he⟩ := largeSpace B hd far m
  obtain ⟨ht, hsum⟩ := compressionBound B E hq (hb E)
  apply ((div_lt_iff₀ (Real.rpow_pos_of_pos hd q)).mp hm).not_ge
  calc
    (m : ℝ) * d ^ q = ∑ _i ∈ Finset.range m, d ^ q := by simp
    _ ≤ _ := by
      refine le_trans (Finset.sum_le_sum ?_) (hsum m)
      intro i hi
      apply Real.rpow_le_rpow hd.le _ hq.le
      apply singularLower _ ht E _ i ((Finset.mem_range.mp hi).trans_le hdim)
      intro x hx
      rw [comp_apply, Submodule.starProjection_eq_self_iff.mpr hx]
      exact he x hx

theorem idealCompactness : Specs.idealCompactness := by
  intro H K _ _ _ _ _ _ B q C hq hc hb
  have hpos : 0 < q := zero_lt_one.trans_le hq
  choose T herr ht hs using fun n : ℕ =>
    approximate B hpos hb (1 / ((n : ℝ) + 1)) (by positivity)
  have hlim : Tendsto (fun n => ‖T n - B‖) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) herr
  have hB : IsCompactOperator B := isCompactOperator_of_tendsto
    (tendsto_iff_norm_sub_tendsto_zero.mpr hlim) (Eventually.of_forall ht)
  have hsing (i : ℕ) : Tendsto (fun n => Specs.singularSeqValue (T n) i)
      atTop (nhds (Specs.singularSeqValue B i)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => norm_nonneg _) (fun n => by
        rw [Real.norm_eq_abs]
        exact singularSeq_lipschitz _ _ (ht n) hB i)
  have hbound (m : ℕ) : ∑ i ∈ Finset.range m, Specs.singularSeqValue B i ^ q ≤ C ^ q := by
    exact le_of_tendsto (tendsto_finsetSum (Finset.range m)
      (fun i _ => (hsing i).rpow_const (Or.inr hpos.le))) (Eventually.of_forall fun n => hs n m)
  have hp (i) := Real.rpow_nonneg ((singularSeq_properties B hB).1 i) q
  have summ := summable_of_sum_range_le hp hbound
  refine ⟨⟨hq, hB, summ⟩, ?_⟩
  change (∑' i, Specs.singularSeqValue B i ^ q) ^ (1 / q) ≤ C
  rw [one_div]
  exact (Real.rpow_le_rpow (tsum_nonneg hp) (summ.tsum_le_of_sum_range_le hbound)
    (inv_nonneg.mpr hpos.le)).trans_eq (Real.rpow_rpow_inv hc hpos.ne')

end FourVolumeAnalysis.AN09
