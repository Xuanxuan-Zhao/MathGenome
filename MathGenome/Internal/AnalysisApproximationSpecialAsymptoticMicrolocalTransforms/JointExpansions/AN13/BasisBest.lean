import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.CoefficientRanks
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.FiniteProjection

namespace JointExpansions.AN13
open Finset
universe u v w
variable {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
  [NormedAddCommGroup H] [InnerProductSpace 𝕂 H]
  {b : HilbertBasis ι 𝕂 H} {f : H} {c : ℕ → ℝ}

private theorem posSupport {α : Type*} (a : α → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Function.support (fun i => a i ^ 2) ⊆ {i | 0 < a i} := by
  intro i hi
  exact (ha i).lt_of_ne fun h0 => hi (by simp [← h0])

private theorem rankedParseval (hc : IsCoeffRearrangement b f c) :
    HasSum (fun m => c m ^ 2) (‖f‖ ^ 2) := by
  obtain ⟨_,hn,_,e,he⟩ := hc
  have h : HasSum (fun i => coeffModulus b f i ^ 2) (‖f‖ ^ 2) := by
    simpa [coeffModulus, Specs.JointExpansions.AN13.coeffModulus] using
      lp.hasSum_norm (by norm_num) (b.repr f)
  apply (hasSum_subtype_iff_of_support_subset (posSupport c hn)).mp
  have hh := (hasSum_subtype_iff_of_support_subset
    (posSupport (coeffModulus b f) (fun _ => norm_nonneg _))).mpr h
  simpa only [Function.comp_def, he] using! (e.hasSum_iff.mpr hh)

private theorem selectRanks (hc : IsCoeffRearrangement b f c) (n : ℕ)
    (e : {m // 0 < c m} ≃ {i // 0 < coeffModulus b f i})
    (he : ∀ m, c m.val = coeffModulus b f (e m).val) :
    ∃ s : Finset ι, s.card ≤ n ∧
      (∀ i, i ∈ s ↔ ∃ m : {m // 0 < c m}, m.val ≤ n ∧ (e m).val = i) ∧
      ∑ i ∈ s, coeffModulus b f i ^ 2 = ∑ m ∈ Icc 1 n, c m ^ 2 := by
  classical
  let t := (Icc 1 n).subtype (fun m => 0 < c m)
  let j : {m // 0 < c m} ↪ ι := ⟨fun m => (e m).val, Subtype.val_injective.comp e.injective⟩
  refine ⟨t.map j, ?_, ?_, ?_⟩
  · unfold t
    rw [card_map, card_subtype]
    exact (card_filter_le _ _).trans (by simp)
  · intro i
    rw [mem_map]
    apply exists_congr
    intro m
    have hm : 1 ≤ m.val := Nat.pos_of_ne_zero fun h =>
      m.property.ne' (by rw [h,hc.1])
    simp only [t, mem_subtype, mem_Icc, hm, true_and, j, Function.Embedding.coeFn_mk]
  · rw [sum_map]
    calc
      _ = ∑ m ∈ t, c m.val ^ 2 := sum_congr rfl fun m _ => by rw [he]; rfl
      _ = ∑ m ∈ Icc 1 n with 0 < c m, c m ^ 2 :=
        sum_subtype_eq_sum_filter (fun m => c m ^ 2)
      _ = _ := by
        apply sum_subset (filter_subset _ _)
        intro m hm h
        have hz := le_antisymm (le_of_not_gt (fun hp => h (mem_filter.mpr ⟨hm,hp⟩))) (hc.2.1 m)
        simp [hz]

variable [CompleteSpace H]

private theorem optimalRanks (hc : IsCoeffRearrangement b f c) (n : ℕ)
    (s : Finset ι) (hs : s.card ≤ n)
    (he : ∑ i ∈ s, coeffModulus b f i ^ 2 = ∑ m ∈ Icc 1 n, c m ^ 2) :
    IsBest f (termSet b n) (∑ i ∈ s, b.repr f i • b i) ∧
    termError b n f ^ 2 = ‖f‖ ^ 2 - ∑ m ∈ Icc 1 n, c m ^ 2 := by
  let p (t : Finset ι) := ∑ i ∈ t, b.repr f i • b i
  have proj (t : Finset ι) :
      IsBest f (Submodule.span 𝕂 (b '' (t : Set ι)) : Set H) (p t) ∧
      ‖f - p t‖ ^ 2 = ‖f‖ ^ 2 - ∑ i ∈ t, coeffModulus b f i ^ 2 := by
    have h := finiteProjection 𝕂 H b b.orthonormal t f
    simp only [p, coeffModulus, Specs.JointExpansions.AN13.coeffModulus,
      HilbertBasis.repr_apply_apply]
    exact ⟨h.1,h.2.2⟩
  have hbest : IsBest f (termSet b n) (p s) := by
    apply (isBest_iff ..).mpr
    refine ⟨⟨s, hs, (proj s).1.1⟩, ?_⟩
    rintro g ⟨t, ht, hg⟩
    apply le_trans _ (((isBest_iff ..).mp (proj t).1).2 g hg)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [(proj s).2, (proj t).2, he]
    exact sub_le_sub_left (sum_coeffModulus_sq_le hc n t ht) _
  refine ⟨hbest, ?_⟩
  rw [termError, ← hbest.2, (proj s).2, he]

theorem basisBest :
  ∀ {ι : Type u} {𝕂 : Type v} {H : Type w} [RCLike 𝕂]
    [NormedAddCommGroup H] [InnerProductSpace 𝕂 H] [CompleteSpace H] [Countable ι]
    (b : HilbertBasis ι 𝕂 H) (f : H) (c : ℕ → ℝ), IsCoeffRearrangement b f c →
    ∀ n : ℕ,
      HasSum (fun k : ℕ => c (k + (n + 1)) ^ 2) (termError b n f ^ 2) ∧
      termError b n f = Real.sqrt (∑' k : ℕ, c (k + (n + 1)) ^ 2) ∧
      ∀ e : {m // 0 < c m} ≃ {i // 0 < coeffModulus b f i},
        (∀ m, c m.val = coeffModulus b f (e m).val) →
        ∃ s : Finset ι, s.card ≤ n ∧
          (∀ i, i ∈ s ↔ ∃ m : {m // 0 < c m}, m.val ≤ n ∧ (e m).val = i) ∧
          IsBest f (termSet b n) (∑ i ∈ s, b.repr f i • b i) := by
  intro ι 𝕂 H _ _ _ _ _ b f c hc n
  obtain ⟨e,he⟩ := hc.2.2.2
  obtain ⟨s,hs,_,hE⟩ := selectRanks hc n e he
  have hsq := (optimalRanks hc n s hs hE).2
  have tail : HasSum (fun k : ℕ => c (k + (n + 1)) ^ 2) (termError b n f ^ 2) := by
    apply (hasSum_nat_add_iff (f := fun m => c m ^ 2) (n+1)).mpr
    have pref : ∑ m ∈ Icc 1 n, c m ^ 2 = ∑ m ∈ range (n+1), c m ^ 2 := by
      apply sum_subset
      · intro m hm
        exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hm).2)
      · intro m hm hn
        simp only [mem_range] at hm
        simp only [mem_Icc] at hn
        have hz : m = 0 := by omega
        simp [hz,hc.1]
    rw [hsq, pref, sub_add_cancel]
    exact rankedParseval hc
  refine ⟨tail, ?_, ?_⟩
  · rw [tail.tsum_eq, Real.sqrt_sq (show 0 ≤ termError b n f from Metric.infDist_nonneg)]
  · intro d hd
    obtain ⟨t,ht,hm,hT⟩ := selectRanks hc n d hd
    exact ⟨t,ht,hm,(optimalRanks hc n t ht hT).1⟩

end JointExpansions.AN13
