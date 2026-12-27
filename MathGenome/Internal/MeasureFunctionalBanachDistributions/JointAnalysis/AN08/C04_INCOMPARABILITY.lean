import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C04_INCOMPARABILITY
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_SATURATION
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C04_PITT
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.C01SequenceSpaces

open scoped ENNReal
open ExpandedFA.P1.C01SequenceSpaces
universe u
namespace JointAnalysis.AN08.Incomparability
open Spec
variable {K E F : Type u} [RCLike K] [NormedAddCommGroup E] [NormedSpace K E]
    [NormedAddCommGroup F] [NormedSpace K F]

private theorem separated {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : SequenceLp K p →L[K] E) (g : E → ℕ → K)
    (hg : ∀ x y n, ‖g x n - g y n‖ ≤ ‖x - y‖)
    (ht : ∀ x n, g (T x) n = x n) : ¬ IsCompactOperator T := by
  intro hc
  let e := fun n : ℕ => lp.single (E := fun _ : ℕ => K) p n 1
  have hp : 0 < p := zero_lt_one.trans_le Fact.out
  obtain ⟨s,hs,hsub⟩ := hc.image_closedBall_subset_compact 1
  have hmem (n : ℕ) : T (e n) ∈ s := by
    apply hsub
    exact ⟨e n, by simp [Metric.mem_closedBall, e, lp.norm_single hp], rfl⟩
  obtain ⟨a,_,φ,hφ,hlim⟩ := hs.tendsto_subseq hmem
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq 1 zero_lt_one
  have h := hN N le_rfl (N+1) (Nat.le_succ _)
  rw [dist_eq_norm] at h
  have hlt := lt_of_le_of_lt (hg (T (e (φ N))) (T (e (φ (N+1)))) (φ N)) h
  rw [ht, ht, lp.single_apply_self, lp.single_apply_ne _ _ _
    (hφ (Nat.lt_succ_self N)).ne, sub_zero, norm_one] at hlt
  exact lt_irrefl _ hlt

private theorem throughCopy {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (h : q < p) (hp : p ≠ ∞) (i : Embeds K E (SequenceLp K q))
    (T : SequenceLp K p →L[K] E) : IsCompactOperator T := by
  obtain ⟨Y,hY,⟨J⟩⟩ := i
  have hc := Pitt.compact K p q h hp (Y.subtypeL.comp (J.toContinuousLinearMap.comp T))
  have hc' : IsCompactOperator (fun x => J (T x)) :=
    hc.codRestrict (fun x => (J (T x)).property) hY
  simpa only [Function.comp_def, J.symm_apply_apply] using
    hc'.continuous_comp J.symm.continuous

private theorem reverseCopy (sat : Saturation.Spec.ComplementedCopies K F)
    (inf : ¬ FiniteDimensional K E) (i : Embeds K E F) : Embeds K F E := by
  obtain ⟨Y,hY,⟨J⟩⟩ := i
  have hInf : ¬ FiniteDimensional K Y :=
    fun _ => inf (FiniteDimensional.of_injective J.toLinearEquiv.toLinearMap J.injective)
  obtain ⟨Z,A,_,hle,hZ,_⟩ := sat Y hY hInf 1 zero_lt_one
  let W := Z.comap Y.subtype
  let B : W ≃L[K] Z :=
    { toLinearEquiv := Submodule.comapSubtypeEquivOfLe hle
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨W.comap J.toLinearEquiv.toLinearMap, ?_,
    ⟨(A.trans B.symm).trans (J.ofSubmodule' W).symm⟩⟩
  exact hZ.preimage (continuous_subtype_val.comp J.continuous)

private theorem noncompactId (K : Type u) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ IsCompactOperator (ContinuousLinearMap.id K (SequenceLp K p)) := by
  refine separated _ (fun x n => x n) ?_ (fun _ _ => rfl)
  exact fun x y n => lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' (x - y) n

private theorem infiniteLp (K : Type u) [RCLike K] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ¬ FiniteDimensional K (SequenceLp K p) := by
  intro h
  let := FiniteDimensional.proper K (SequenceLp K p)
  exact noncompactId K p (isCompactOperator_of_locallyCompactSpace_dom _)

private theorem orderedPair (K : Type u) [RCLike K] (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp : p ≠ ∞) (h : q < p) :
    ¬ Embeds K (SequenceLp K p) (SequenceLp K q) ∧
    ¬ Embeds K (SequenceLp K q) (SequenceLp K p) := by
  have hn : ¬ Embeds K (SequenceLp K p) (SequenceLp K q) :=
    fun i => noncompactId K p (throughCopy h hp i _)
  exact ⟨hn, fun i => hn (reverseCopy (Saturation.lpSaturation K p hp) (infiniteLp K q) i)⟩

theorem lpPair : Spec.lpPair.{u} := by
  intro K _ p q _ _ hp hq h
  rcases lt_or_gt_of_ne h with lt | gt
  · exact (orderedPair K q p hq lt).symm
  · exact orderedPair K p q hp gt

/-- A finite larger exponent gives a bounded map into c₀ preserving all unit
vectors. Pitt applied to its composite rules out a copy even at p = 1. -/
theorem c0Pair : Spec.c0Pair.{u} := by
  intro K _ p _ hp
  obtain ⟨r,hpr,hr⟩ := exists_between (lt_top_iff_ne_top.mpr hp)
  let : Fact (1 ≤ r) := ⟨le_trans (Fact.out : 1 ≤ p) hpr.le⟩
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  let T : SequenceLp K r →L[K] SequenceC0 K :=
    (lpToC0 K r hr.ne).mkContinuous 1 (by
      intro x
      rw [one_mul]
      exact lp.norm_le_of_forall_le (norm_nonneg x) (lp.norm_apply_le_norm hr0 x))
  have hn : ¬ Embeds K (SequenceC0 K) (SequenceLp K p) := by
    intro i
    refine separated T (fun x n => x.val n) ?_ (fun _ _ => rfl) (throughCopy hpr hr.ne i T)
    exact fun x y n => lp.norm_apply_le_norm ENNReal.top_ne_zero (x.val - y.val) n
  exact ⟨hn, fun i => hn (reverseCopy (Saturation.c0Saturation K) (infiniteLp K p) i)⟩

end JointAnalysis.AN08.Incomparability
