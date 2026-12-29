import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.OrderedTerms
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C04_02
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open D13Unified Ch07.EvolutionMatrix Ch07.LinearSystemExistence Filter Set
open scoped Matrix.Norms.Operator Topology
namespace FourVolumes.EQ02.OrderedTerms

abbrev orderedTerm := @FourVolumes.EQ02.orderedTerm

private lemma powerFTC {J : Set ℝ} (hJ : OrdConnected J)
    {b F : ℝ → ℝ} (hb : ContinuousOn b J) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    (c C : ℝ) (hc : c*c = 1) (h0 : F s = 0)
    (hd : ∀ r ∈ J, HasDerivWithinAt F (c * b r) J r) (m : ℕ) :
    (∫ r in s..t, b r * (C * (F r ^ m / m.factorial))) =
      c * (C * (F t ^ (m+1) / (m+1).factorial)) := by
  have hF : ContinuousOn F J := fun r hr => (hd r hr).continuousWithinAt
  have h := integral_eq_sub_on_interval hJ
    (g := fun r => b r * (C * (F r ^ m / m.factorial)))
    (x := fun r => c * (C * (F r ^ (m+1) / (m+1).factorial)))
    (continuousOn_const.mul (continuousOn_const.mul ((hF.pow _).div_const _)))
    (hb.mul (continuousOn_const.mul ((hF.pow m).div_const (m.factorial : ℝ))))
    (fun r hr => by
      convert ((((hd r hr).pow (m+1)).div_const ((m+1).factorial : ℝ)).const_mul C).const_mul c using 1
      simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hf : (m.factorial : ℝ) ≠ 0 := by positivity
      field_simp
      linear_combination - C * F r ^ m * b r * hc) hs ht
  simpa [h0] using h

private lemma step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s t C : ℝ} {b : ℝ → ℝ} {g : ℝ → E} (m : ℕ)
    (hb : ContinuousOn b (uIcc s t))
    (hg : ∀ r ∈ uIcc s t, ‖g r‖ ≤ b r *
      (C * ((∫ x in min s r..max s r, b x) ^ m / m.factorial))) :
    ‖∫ r in s..t, g r‖ ≤ C * ((∫ x in min s t..max s t, b x) ^ (m+1) / (m+1).factorial) := by
  let F := fun r => ∫ x in s..r, b x
  have hd : ∀ r ∈ uIcc s t, HasDerivWithinAt F (b r) (uIcc s t) r :=
    fun _ hr => hasDerivWithinAt_integral_on_interval ordConnected_Icc hb left_mem_uIcc hr
  have hf : ContinuousOn F (uIcc s t) := fun _ hr => (hd _ hr).continuousWithinAt
  rcases le_total s t with h|h
  · rw [min_eq_left h, max_eq_right h]
    have e := powerFTC ordConnected_Icc hb left_mem_uIcc right_mem_uIcc 1 C
      (by simp) (F := F) (by simp [F]) (fun r hr => by rw [one_mul]; exact hd r hr) m
    rw [one_mul] at e
    refine le_trans ?_ e.le
    apply intervalIntegral.norm_integral_le_of_norm_le h
    · apply Eventually.of_forall
      intro r hr
      simpa only [min_eq_left hr.1.le, max_eq_right hr.1.le, F] using
        hg r (by rw [uIcc_of_le h]; exact ⟨hr.1.le, hr.2⟩)
    · exact (hb.mul (continuousOn_const.mul ((hf.pow m).div_const _))).intervalIntegrable
  · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, norm_neg]
    have e := powerFTC ordConnected_Icc hb left_mem_uIcc right_mem_uIcc (-1) C
      (by simp) (F := fun r => -F r) (by simp [F]) (fun r hr => by rw [neg_one_mul]; exact (hd r hr).neg) m
    rw [intervalIntegral.integral_symm, neg_one_mul, neg_inj,
      show -F t = ∫ x in t..s, b x from (intervalIntegral.integral_symm _ _).symm] at e
    refine le_trans ?_ e.le
    apply intervalIntegral.norm_integral_le_of_norm_le h
    · apply Eventually.of_forall
      intro r hr
      have q := hg r (by rw [uIcc_of_ge h]; exact ⟨hr.1.le, hr.2⟩)
      rw [min_eq_right hr.2, max_eq_left hr.2, intervalIntegral.integral_symm] at q
      exact q
    · exact ((hb.mul (continuousOn_const.mul ((hf.neg.pow m).div_const _))).intervalIntegrable).symm

variable {𝕂 : Type} [RCLike 𝕂] {n : ℕ} {I : TimeInterval}
  {A : ℝ → Matrix (Fin n) (Fin n) 𝕂} {s t : ℝ}

theorem continuous_term (hA : ContinuousOn A I.carrier) (hs : s ∈ I.carrier) (m : ℕ) :
    ContinuousOn (fun r => orderedTerm A m r s) I.carrier := by
  induction m with
  | zero => simpa [orderedTerm, FourVolumes.EQ02.orderedTerm] using
      (continuousOn_const (s := I.carrier) (c := (1 : Matrix (Fin n) (Fin n) 𝕂)))
  | succ m ih =>
    intro r hr
    simp only [orderedTerm, FourVolumes.EQ02.orderedTerm]
    exact (hasDerivWithinAt_integral_on_interval I.ordConnected (hA.mul ih) hs hr).continuousWithinAt

private lemma mapped_bound {E : Type*} [NormedRing E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : Matrix (Fin n) (Fin n) 𝕂 →L[ℝ] E)
    (h1 : ‖T 1‖ ≤ 1) (hm : ∀ X Y, T (X * Y) = T X * T Y)
    (hA : ContinuousOn A I.carrier) (hs : s ∈ I.carrier) (m : ℕ) (ht : t ∈ I.carrier) :
    ‖T (orderedTerm A m t s)‖ ≤
      (∫ r in min s t..max s t, ‖T (A r)‖) ^ m / m.factorial := by
  induction m generalizing t with
  | zero => simpa [orderedTerm, FourVolumes.EQ02.orderedTerm] using h1
  | succ m ih =>
    have sub := I.ordConnected.uIcc_subset hs ht
    change ‖T (∫ r in s..t, A r * orderedTerm A m r s)‖ ≤ _
    erw [← T.intervalIntegral_comp_comm (μ := MeasureTheory.volume) (f := fun r => A r * orderedTerm A m r s) (((hA.mul (continuous_term hA hs m)).mono sub).intervalIntegrable),
      ← one_mul ((∫ r in min s t..max s t, ‖T (A r)‖) ^ (m+1) / (m+1).factorial)]
    apply step m ((T.continuous.comp_continuousOn (hA.mono sub)).norm)
    intro r hr
    simp only [Function.comp_apply, one_mul]
    erw [hm (A r) (orderedTerm A m r s)]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih (sub hr)) (norm_nonneg _))

theorem term_bound : OrderedTypes.term_bound := by
  intro 𝕂 _ n E _ _ e I A hA m s hs t ht
  let := e.toLinearEquiv.finiteDimensional
  let := FiniteDimensional.complete ℝ E
  exact mapped_bound (matrixOperatorInMap e)
    (by rw [matrixOperatorInMap_apply, matrixOperatorIn_one]; exact ContinuousLinearMap.norm_id_le)
    (matrixOperatorIn_mul e) hA hs m ht

private lemma integral_U (hA : ContinuousOn A I.carrier) (hs : s ∈ I.carrier)
    (ht : t ∈ I.carrier) :
    U I A t s = 1 + ∫ r in s..t, A r * U I A r s := by
  have hu := continuousOn_U I A s hs hA
  have h := integral_eq_sub_on_interval I.ordConnected hu (hA.mul hu)
    (hasDerivWithinAt_U I A s hs hA) hs ht
  simp only [Pi.mul_apply, U_self I A s hs hA] at h
  rw [h, add_sub_cancel]

private lemma remainder_step (hA : ContinuousOn A I.carrier) (hs : s ∈ I.carrier)
    (ht : t ∈ I.carrier) (m : ℕ) :
    U I A t s - (∑ j ∈ Finset.range (m+1), orderedTerm A j t s) =
      ∫ r in s..t, A r * (U I A r s - ∑ j ∈ Finset.range m, orderedTerm A j r s) := by
  have sub := I.ordConnected.uIcc_subset hs ht
  have hi (j : ℕ) := ((hA.mul (continuous_term hA hs j)).mono sub).intervalIntegrable (μ := MeasureTheory.volume)
  have hc : ContinuousOn (fun r => ∑ i ∈ Finset.range m, A r * orderedTerm A i r s) I.carrier :=
    continuousOn_finsetSum _ (fun i _ => hA.mul (continuous_term hA hs i))
  simp only [mul_sub, Finset.mul_sum]
  erw [intervalIntegral.integral_sub (μ := MeasureTheory.volume)
    (((hA.mul (continuousOn_U I A s hs hA)).mono sub).intervalIntegrable)
    ((hc.mono sub).intervalIntegrable), intervalIntegral.integral_finsetSum (s := Finset.range m)
      (f := fun i r => A r * orderedTerm A i r s) (μ := MeasureTheory.volume) (fun i _ => hi i),
    integral_U hA hs ht, Finset.sum_range_succ']
  simp only [Pi.mul_apply, orderedTerm, FourVolumes.EQ02.orderedTerm]
  abel_nf

private lemma remainder_bound (hA : ContinuousOn A I.carrier) (hs : s ∈ I.carrier)
    (ht : t ∈ I.carrier) {C : ℝ} (hC : ∀ r ∈ uIcc s t, ‖U I A r s‖ ≤ C) (m : ℕ) :
    ‖U I A t s - ∑ j ∈ Finset.range m, orderedTerm A j t s‖ ≤
      C * ((∫ r in min s t..max s t, ‖A r‖) ^ m / m.factorial) := by
  induction m generalizing t with
  | zero => simpa using hC t right_mem_uIcc
  | succ m ih =>
    rw [remainder_step hA hs ht m]
    have sub := I.ordConnected.uIcc_subset hs ht
    apply step m (hA.norm.mono sub)
    intro r hr
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ih (sub hr) ?_) (norm_nonneg _))
    exact fun x hx => hC x (uIcc_subset_uIcc_left hr hx)

theorem uniform_sum : OrderedTypes.uniform_sum := by
  intro 𝕂 _ n I A hA a ha b hb
  let B := ∫ r in a..b, ‖A r‖
  have sub := I.ordConnected.out ha hb
  have mono {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      (∫ r in min s t..max s t, ‖A r‖) ≤ B :=
    intervalIntegral.integral_mono_interval (le_min hs.1 ht.1) (min_le_max)
      (max_le hs.2 ht.2) (Eventually.of_forall fun _ => norm_nonneg _)
      (hA.norm.mono (I.ordConnected.uIcc_subset ha hb)).intervalIntegrable
  have lim : Tendsto (fun m : ℕ => Real.exp B * (B ^ m / m.factorial)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      ((Real.summable_pow_div_factorial B).tendsto_atTop_zero.const_mul (Real.exp B))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [lim.eventually (gt_mem_nhds hε)] with m hm
  rintro ⟨t,s⟩ ⟨ht,hs⟩
  change s ∈ Icc a b at hs
  change t ∈ Icc a b at ht
  have hC : ∀ r ∈ uIcc s t, ‖U I A r s‖ ≤ Real.exp B := by
    intro r hr
    have hr' := ordConnected_Icc.uIcc_subset hs ht hr
    exact ((Ch07.EvolutionMatrix.evolution 𝕂 n I A s (sub hs) hA).2.2.2.1 r (sub hr')).trans
      (Real.exp_le_exp.mpr (mono hs hr'))
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ((remainder_bound hA (sub hs) (sub ht) hC m).trans ?_) hm
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (intervalIntegral.integral_nonneg min_le_max (fun _ _ => norm_nonneg _))
      (mono hs ht) m) (by positivity)) (Real.exp_pos B).le

theorem series : OrderedTypes.series := by
  intro 𝕂 _ n I A hA s hs t ht
  refine ⟨?_, integral_U hA hs ht⟩
  have hsum : Summable (fun m => orderedTerm A m t s) := by
    apply Summable.of_norm_bounded
      (Real.summable_pow_div_factorial (∫ r in min s t..max s t, ‖A r‖))
    intro m
    exact mapped_bound (ContinuousLinearMap.id ℝ _) matrix_norm_one_le
      (fun _ _ => rfl) hA hs m ht
  have sub := I.ordConnected.uIcc_subset hs ht
  apply hsum.hasSum_iff_tendsto_nat.mpr
  exact (uniform_sum I A hA (min s t) (sub (left_mem_Icc.mpr min_le_max)) (max s t)
    (sub (right_mem_Icc.mpr min_le_max))).tendsto_at (x := (t,s)) ⟨right_mem_uIcc, left_mem_uIcc⟩

end FourVolumes.EQ02.OrderedTerms
