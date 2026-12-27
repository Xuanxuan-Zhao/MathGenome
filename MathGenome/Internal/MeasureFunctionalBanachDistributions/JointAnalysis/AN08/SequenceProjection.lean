import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.SequenceProjection
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_CANONICAL
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.NoCzeroWuc
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C15SubsetProjections
import Mathlib.Analysis.Normed.Module.HahnBanach

noncomputable section
open Function Filter Topology
open scoped ENNReal
open ExpandedFA.P1 ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.SequenceProjection

variable {𝕜 E : Type u} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Fact (1 ≤ p)] in
private theorem disjointSum {I : ℕ → Set ℕ} (hI : Pairwise (Disjoint on I))
    (x : ℕ → SequenceLp 𝕜 p) (hx : ∀ j n, n ∉ I j → x j n = 0)
    (s : Finset ℕ) (n j : ℕ) (hj : j ∈ s) (hn : n ∈ I j) :
    (∑ i ∈ s, x i) n = x j n := by
  rw [lp.coeFn_sum, Finset.sum_apply]
  exact Finset.sum_eq_single_of_mem j hj fun i _ hi =>
    hx i n (fun h => Set.disjoint_left.mp (hI hi) h hn)

omit [Fact (1 ≤ p)] in
private theorem powerSum {I : ℕ → Set ℕ} (hI : Pairwise (Disjoint on I))
    (x : ℕ → SequenceLp 𝕜 p) (hx : ∀ j n, n ∉ I j → x j n = 0)
    (s : Finset ℕ) (hp : 0 < p.toReal) :
    ‖∑ i ∈ s, x i‖ ^ p.toReal = ∑ i ∈ s, ‖x i‖ ^ p.toReal := by
  apply (lp.hasSum_norm hp _).unique
  refine (hasSum_sum (s := s) (fun i _ => lp.hasSum_norm hp (x i))).congr_fun ?_
  intro n
  symm
  by_cases h : ∃ j ∈ s, n ∈ I j
  · obtain ⟨j,hj,hn⟩ := h
    rw [disjointSum hI x hx s n j hj hn]
    apply Finset.sum_eq_single_of_mem j hj
    intro i _ hi
    rw [hx i n (fun h => Set.disjoint_left.mp (hI hi) h hn), norm_zero, Real.zero_rpow hp.ne']
  · push Not at h
    have hz : (∑ i ∈ s, x i) n = 0 := by
      rw [lp.coeFn_sum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun i hi => hx i n (h i hi)
    rw [hz, norm_zero, Real.zero_rpow hp.ne']
    exact Finset.sum_eq_zero fun i hi => by rw [hx i n (h i hi), norm_zero, Real.zero_rpow hp.ne']

private theorem compare {I K : ℕ → Set ℕ} (hI : Pairwise (Disjoint on I))
    (hK : Pairwise (Disjoint on K))
    (x y : ℕ → SequenceLp 𝕜 p) (hx : ∀ j n, n ∉ I j → x j n = 0)
    (hy : ∀ j n, n ∉ K j → y j n = 0)
    (s : Finset ℕ) (h : ∀ j, ‖x j‖ ≤ ‖y j‖) :
    ‖∑ i ∈ s, x i‖ ≤ ‖∑ i ∈ s, y i‖ := by
  by_cases hp : p = ∞
  · subst p
    apply lp.norm_le_of_forall_le (norm_nonneg _)
    intro n
    by_cases hn : ∃ j ∈ s, n ∈ I j
    · obtain ⟨j,hj,hn⟩ := hn
      rw [disjointSum hI x hx s n j hj hn]
      refine (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _).trans ((h j).trans ?_)
      apply lp.norm_le_of_forall_le (norm_nonneg _)
      intro m
      by_cases hm : m ∈ K j
      · rw [← disjointSum hK y hy s m j hj hm]
        exact lp.norm_apply_le_norm ENNReal.top_ne_zero _ _
      · rw [hy j m hm, norm_zero]
        exact norm_nonneg _
    · push Not at hn
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_zero (fun i hi => hx i n (hn i hi)),
        norm_zero]
      exact norm_nonneg _
  · have ht := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    rw [← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) ht,
      powerSum hI x hx s ht, powerSum hK y hy s ht]
    exact Finset.sum_le_sum fun j _ => Real.rpow_le_rpow (norm_nonneg _) (h j) ht.le

variable [CompleteSpace E]

/-- Transfer normalized disjoint vectors to another disjoint family.
Each summand first restricts the input, then applies a norming functional
and multiplies by the target vector. The finite comparison bounds all
partial sums uniformly. Approximating by finitely many coordinates makes
the remaining block sums small, even for the supremum norm. -/
private theorem transport
    (J : E →ₗᵢ[𝕜] SequenceLp 𝕜 p)
    (sel : ∀ D : Set ℕ, ∃ P : E →L[𝕜] E, ∀ x n, J (P x) n = D.indicator (J x) n)
    (e : ℕ → E) (he : ∀ i n, n ≠ i → J (e i) n = 0)
    (dense : ∀ x : E, HasSum (fun n => J x n • e n) x)
    (w v : ℕ → E) (I K : ℕ → Set ℕ)
    (hI : Pairwise (Disjoint on I)) (hK : Pairwise (Disjoint on K))
    (hw : ∀ i, ‖w i‖ = 1) (hv : ∀ i, ‖v i‖ = 1)
    (sw : ∀ i n, n ∉ I i → J (w i) n = 0)
    (sv : ∀ i n, n ∉ K i → J (v i) n = 0) :
    ∃ T : E →L[𝕜] E, (∀ i, T (w i) = v i) ∧ ∀ x, ‖T x‖ ≤ ‖x‖ := by
  classical
  choose P hP using fun i => sel (I i)
  choose g hg hgw using fun i => exists_dual_vector 𝕜 (w i) (by rw [hw]; exact one_ne_zero)
  let B (i : ℕ) := ((g i).comp (P i)).smulRight (v i)
  have bound (x : E) (s : Finset ℕ) : ‖∑ i ∈ s, B i x‖ ≤ ‖x‖ := by
    rw [← J.norm_map (∑ i ∈ s, B i x), map_sum, ← J.norm_map x]
    have hs (i n) (hn : n ∉ I i) : J (P i x) n = 0 := by simp [hP, hn]
    refine (compare hK hI (fun i => J (B i x)) (fun i => J (P i x)) ?_ hs s ?_).trans ?_
    · intro i n hn
      change J (g i (P i x) • v i) n = 0
      rw [map_smul, lp.coeFn_smul, Pi.smul_apply, sv i n hn, smul_zero]
    · intro i
      rw [J.norm_map, J.norm_map]
      change ‖g i (P i x) • v i‖ ≤ _
      rw [norm_smul, hv, mul_one]
      simpa only [hg, one_mul] using (g i).le_opNorm (P i x)
    · apply lp.norm_mono (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      intro n
      by_cases h : ∃ i ∈ s, n ∈ I i
      · obtain ⟨i, hi, hn⟩ := h
        rw [disjointSum hI _ hs s n i hi hn, hP, Set.indicator_of_mem hn]
      · push Not at h
        rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_zero (fun i hi => hs i n (h i hi)),
          norm_zero]
        exact norm_nonneg _
  have vanish (i : ℕ) (x : E) (h : ∀ n ∈ I i, J x n = 0) : B i x = 0 := by
    have hz : P i x = 0 := by
      apply J.injective
      rw [map_zero]
      apply lp.ext
      funext n
      by_cases hn : n ∈ I i <;> simp [hP, hn, h]
    change g i (P i x) • v i = 0
    rw [hz, map_zero, zero_smul]
  have owner (n : ℕ) : ∃ j, ∀ i, n ∈ I i → i = j := by
    by_cases h : ∃ i, n ∈ I i
    · obtain ⟨j,hj⟩ := h
      exact ⟨j, fun i hi => Classical.byContradiction fun hij => Set.disjoint_left.mp (hI hij) hi hj⟩
    · exact ⟨0, fun i hi => (h ⟨i,hi⟩).elim⟩
  choose a ha using owner
  have summ (x : E) : Summable (fun i => B i x) := by
    refine summable_iff_vanishing_norm.mpr fun ε hε => ?_
    obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp (dense x) ε hε).exists
    let y := ∑ n ∈ s, J x n • e n
    have close : ‖x - y‖ < ε := by rw [norm_sub_rev, ← dist_eq_norm]; exact hs
    refine ⟨s.image a, fun t ht => ?_⟩
    have eq : ∑ i ∈ t, B i x = ∑ i ∈ t, B i (x - y) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hy : B i y = 0 := by
        unfold y
        rw [map_sum]
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [map_smul, vanish i (e n) ?_, smul_zero]
        intro m hm
        apply he n m
        rintro rfl
        exact Finset.disjoint_left.mp ht hi (Finset.mem_image.mpr ⟨m, hn, (ha m i hm).symm⟩)
      rw [map_sub, hy, sub_zero]
    rw [eq]
    exact (bound _ _).trans_lt close
  let L : E →ₗ[𝕜] E :=
    { toFun := fun x => ∑' i, B i x
      map_add' := by
        intro x y
        simp only [map_add]
        exact (summ x).tsum_add (summ y)
      map_smul' := by
        intro c x
        simp only [map_smul, RingHom.id_apply]
        exact ((summ x).hasSum.const_smul c).tsum_eq }
  have hL (x : E) : ‖L x‖ ≤ ‖x‖ :=
    le_of_tendsto (summ x).hasSum.norm (Eventually.of_forall (bound x))
  refine ⟨L.mkContinuous 1 (by simpa using hL), ?_, hL⟩
  intro j
  change ∑' i, B i (w j) = v j
  rw [tsum_eq_single j (fun i hi => vanish i _ fun n hn =>
    sw j n fun h => Set.disjoint_left.mp (hI hi) hn h)]
  have fix : P j (w j) = w j := by
    apply J.injective
    apply lp.ext
    funext n
    rw [hP]
    by_cases hn : n ∈ I j
    · exact Set.indicator_of_mem hn _
    · rw [Set.indicator_of_notMem hn, sw j n hn]
  change g j (P j (w j)) • v j = v j
  rw [fix, hgw, hw, RCLike.ofReal_one, one_smul]

/-- Transfer in both directions. The composite fixes the coordinate vectors,
hence the whole space by unconditional expansion. This forces synthesis to
preserve norms and gives a projection by reversing the composition. -/
private theorem blocks
    (J : E →ₗᵢ[𝕜] SequenceLp 𝕜 p)
    (sel : ∀ D : Set ℕ, ∃ P : E →L[𝕜] E, ∀ x n, J (P x) n = D.indicator (J x) n)
    (e : ℕ → E) (he : ∀ i n, n ≠ i → J (e i) n = 0)
    (dense : ∀ x : E, HasSum (fun n => J x n • e n) x)
    (ne : ∀ i, ‖e i‖ = 1)
    (v : ℕ → E) (I : ℕ → Set ℕ) (hI : Pairwise (Disjoint on I))
    (hv : ∀ i, ‖v i‖ = 1) (sv : ∀ i n, n ∉ I i → J (v i) n = 0) :
    Spec.Conclusion 𝕜 E e v := by
  let K (i : ℕ) : Set ℕ := {i}
  have hK : Pairwise (Disjoint on K) := fun i j hij => Set.disjoint_singleton.mpr hij
  obtain ⟨T,hT,bT⟩ := transport J sel e he dense e v K I hK hI ne hv he sv
  obtain ⟨A,hA,bA⟩ := transport J sel e he dense v e I K hI hK hv ne sv he
  have inv (x : E) : A (T x) = x := by
    apply HasSum.unique _ (dense x)
    refine (((dense x).map T T.continuous).map A A.continuous).congr_fun ?_
    intro n
    simp only [comp_apply, map_smul, hT, hA]
  let S : E →ₗᵢ[𝕜] E :=
    { toLinearMap := T.toLinearMap
      norm_map' := fun x => (bT x).antisymm (by simpa only [inv] using bA (T x)) }
  let Q := S.toContinuousLinearMap.comp A
  refine ⟨S, A, hT, A.opNorm_le_bound zero_le_one (by simpa using bA), inv,
    ?_, Q, rfl, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      let M := Submodule.span 𝕜 (Set.range v)
      apply M.isClosed_topologicalClosure.mem_of_tendsto ((dense x).map T T.continuous)
      refine Eventually.of_forall fun s => ?_
      apply M.le_topologicalClosure
      apply Submodule.sum_mem
      intro n _
      rw [comp_apply, map_smul, hT]
      exact M.smul_mem _ (Submodule.subset_span (Set.mem_range_self n))
    · apply Submodule.topologicalClosure_minimal _ _ S.isometry.isClosedEmbedding.isClosed_range
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact ⟨e j,hT j⟩
  · apply Q.opNorm_le_bound zero_le_one
    intro x
    change ‖S (A x)‖ ≤ _
    rw [S.norm_map, one_mul]
    exact bA x
  · intro x
    change T (A (T (A x))) = T (A x)
    rw [inv]
  · apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨A x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨T x, congrArg T (inv x)⟩

theorem lpBlocks : Spec.lpBlocks.{u} := by
  intro F _ q _ hq v I hI hv sv
  obtain ⟨_,ne,sel⟩ := Canonical.lpBasis F q hq
  refine blocks (LinearIsometry.id : SequenceLp F q →ₗᵢ[F] SequenceLp F q)
    ?_ _ ?_ (C15SubsetProjections.canonical_lp_unconditional_expansion F q hq)
    ne v I hI hv sv
  · intro D
    obtain ⟨P,_,hP⟩ := sel D
    exact ⟨P,hP⟩
  · intro i n hn
    exact lp.single_apply_ne q i 1 hn

theorem c0Blocks : Spec.c0Blocks.{u} := by
  intro F _ v I hI hv sv
  obtain ⟨_,ne,sel⟩ := Canonical.c0Basis F
  refine blocks (sequenceC0Submodule F).subtypeₗᵢ ?_ _ ?_
    (C15SubsetProjections.canonical_c0_unconditional_expansion F) ne v I hI hv sv
  · intro D
    obtain ⟨P,_,hP⟩ := sel D
    exact ⟨P,hP⟩
  · intro i n hn
    exact lp.single_apply_ne ∞ i 1 hn

end JointAnalysis.AN08.SequenceProjection
