import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.SingularPairs
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.IdealDefs
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.C03_05
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.CompactSpectral.SingularApproximation

namespace FourVolumeAnalysis.AN09
open ContinuousLinearMap Module.End Filter ExpandedFA.CompactSpectral

private theorem compactBall {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (A : H →L[ℂ] K) (h : IsCompactOperator A) :
    ExpandedFA.Compactness.DefinitionsSpec.IsCompactLinearMapValue A.toLinearMap :=
  (isCompactOperator_iff_isCompact_closure_image_closedBall A.toLinearMap zero_lt_one).mp h

theorem singularSeq_properties : Specs.singularSeq_properties := by
  intro H K _ _ _ _ _ _ A h
  obtain ⟨hn, ha, ht, hz, hp⟩ :=
    SingularApproximation.singular_sequence_properties ℂ H K A (compactBall A h)
  exact ⟨fun n => hn (n+1) (Nat.succ_pos n), ha, ht.comp (tendsto_add_atTop_nat 1),
    fun n => hz (n+1) (Nat.succ_pos n), fun n => hp (n+1) (Nat.succ_pos n)⟩

theorem sqrtGram_eigenspace : Specs.sqrtGram_eigenspace := by
  intro H K _ _ _ _ _ _ A s hs
  let B := CFC.sqrt ((adjoint A).comp A)
  obtain ⟨hp, hsq, _⟩ := positiveSquareRoot _ (isPositive_adjoint_comp_self A)
  have sq (x : H) : B (B x) = adjoint A (A x) := by
    change (B * B) x = _
    rw [← pow_two, show B ^ 2 = _ from hsq]
    rfl
  ext x
  rw [mem_eigenspace_iff, mem_eigenspace_iff]
  change B x = (s : ℂ) • x ↔ adjoint A (A x) = _
  rw [← sq, Complex.ofReal_pow, pow_two, ← smul_smul]
  constructor
  · intro hx
    rw [hx, map_smul, hx]
  · intro hx
    let y := B x - (s : ℂ) • x
    have hy : B y = -(s : ℂ) • y := by
      unfold y
      rw [map_sub, map_smul, hx, neg_smul, smul_sub, neg_sub]
    apply sub_eq_zero.mp
    change y = 0
    by_contra hn
    have h : 0 ≤ (inner ℂ y (B y)).re := hp.re_inner_nonneg_right y
    rw [hy, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
    have hh : 0 ≤ -s * ‖y‖ ^ 2 := by
      simpa [pow_two, Complex.mul_re] using h
    exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos (neg_neg_of_pos hs)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn)))

theorem singularSeq_multiplicity : Specs.singularSeq_multiplicity := by
  intro H K _ _ _ _ _ _ A h s hs
  obtain ⟨hd, he, hf, hc⟩ :=
    SingularApproximation.singular_spectral_multiplicity ℂ H K A (compactBall A h) s hs
  have hi : Nat.succ '' {n | singularSeq A n = s} =
      {n : ℕ | 0 < n ∧ SingularApproximation.Spec.SingularValueValue A n = s} := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      simp only [Set.mem_image, Set.mem_ofPred_eq, Nat.succ.injEq, exists_eq_right,
        Nat.succ_pos, true_and]
      rfl
  dsimp only
  rw [hasEigenvalue_iff, sqrtGram_eigenspace A s hs, ← hasEigenvalue_iff]
  rw [← hi] at hf hc
  rw [Set.ncard_image_of_injective _ Nat.succ_injective] at hc
  refine ⟨hd, he.trans ⟨?_, ?_⟩, hf.of_finite_image Nat.succ_injective.injOn, hc⟩
  · rintro ⟨_ | n, hn, hval⟩
    · exact (lt_irrefl _ hn).elim
    · exact ⟨n, hval⟩
  · rintro ⟨n, hn⟩
    exact ⟨n+1, Nat.succ_pos _, hn⟩

private theorem matchPositive {ι : Type} (f : ℕ → ℝ) (g : ι → ℝ) (hg : ∀ i, 0 < g i)
    (h : ∀ s, 0 < s → {n | f n = s}.Finite ∧ {i | g i = s}.Finite ∧
      {n | f n = s}.ncard = {i | g i = s}.ncard) :
    ∃ e : {n // 0 < f n} ≃ ι, ∀ n, g (e n) = f n := by
  classical
  let F : {n // 0 < f n} → ℝ := fun n => f n
  have aux (s : ℝ) : Nonempty ({n // F n = s} ≃ {i // g i = s}) := by
    by_cases hs : 0 < s
    · obtain ⟨hf, hgf, hc⟩ := h s hs
      let _ : Fintype {n // f n = s} := hf.fintype
      let _ : Fintype {i // g i = s} := hgf.fintype
      have e : {n // F n = s} ≃ {n // f n = s} :=
        Equiv.subtypeSubtypeEquivSubtype (p := fun n => 0 < f n) (q := fun n => f n = s)
          (fun he => he.symm ▸ hs)
      refine ⟨e.trans (Fintype.equivOfCardEq ?_)⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact hc
    · have : IsEmpty {n // F n = s} := ⟨fun n => hs (n.property ▸ n.val.property)⟩
      have : IsEmpty {i // g i = s} := ⟨fun i => hs (i.property ▸ hg i.val)⟩
      exact ⟨Equiv.equivOfIsEmpty _ _⟩
  let e := fun s => Classical.choice (aux s)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

theorem singularPairs : Specs.singularPairs := by
  intro H K _ _ _ _ _ _ A h
  obtain ⟨S⟩ := SingularExpansion.compact_singular_system ℂ H K A (compactBall A h)
  have counts (s : ℝ) (hs : 0 < s) :
      {n | Specs.singularSeqValue A n = s}.Finite ∧ {i | S.sigma i = s}.Finite ∧
      {n | Specs.singularSeqValue A n = s}.ncard = {i | S.sigma i = s}.ncard := by
    obtain ⟨_, _, hf, hc⟩ := singularSeq_multiplicity A h s hs
    refine ⟨hf, S.finite_multiplicity s hs, hc.trans ?_⟩
    rw [sqrtGram_eigenspace A s hs]
    exact SingularApproximation.gram_eigenspace_multiplicity A S hs
  obtain ⟨e, he⟩ := matchPositive (Specs.singularSeqValue A) S.sigma S.positive counts
  refine ⟨S.rightVector ∘ e, S.leftVector ∘ e, S.right_orthonormal.comp e e.injective,
    S.left_orthonormal.comp e e.injective, ?_, ?_, ?_⟩
  · intro j
    have hj := S.map_right (e j)
    rw [he] at hj
    exact hj
  · intro j
    have hj := S.adjoint_left (e j)
    rw [he] at hj
    exact hj
  · intro x
    have hx := e.hasSum_iff.mpr (S.expansion x)
    simp only [Function.comp_def, he] at hx
    exact hx

end FourVolumeAnalysis.AN09
