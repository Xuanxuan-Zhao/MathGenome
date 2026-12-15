import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApComplete
import Mathlib.Analysis.Normed.Group.Completeness
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

open Filter MeasureTheory UniformSpace
open scoped ENNReal Topology

namespace OrdinaryV89.ApComplete

section Lp

theorem lpComplete : Specs.OrdinaryV89.ApComplete.lpCompleteType := by
  intro X E _ _ _ μ p hp
  infer_instance

private theorem lpAbsoluteTails {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d : ℕ → X → E}
    (hd : ∀ j, MemLp (d j) p μ) (hs : ∑' j, eLpNorm (d j) p μ ≠ ∞) :
    let tail := fun (n : ℕ) (x : X) => ∑' j : ℕ, ‖d (j + n) x‖
    (∀ n, MemLp (tail n) p μ) ∧
      Tendsto (fun n => eLpNorm (tail n) p μ) atTop (𝓝 0) := by
  dsimp only
  -- Sum the absolute values in real-valued Lp and identify their tails pointwise.
  let a : ℕ → Lp ℝ p μ := fun j => (hd j).norm.toLp _
  have ha (j : ℕ) : ⇑(a j) =ᵐ[μ] fun x => ‖d j x‖ := (hd j).norm.coeFn_toLp
  have haNorm (j : ℕ) : ‖a j‖ₑ = eLpNorm (d j) p μ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (ha j), eLpNorm_norm _ (hd j).aestronglyMeasurable]
  have haSum : Summable (fun j => ‖a j‖) :=
    tsum_enorm_ne_top_iff_summable_norm.mp (by simpa only [haNorm] using hs)
  have htail (n : ℕ) :
      ⇑(∑' j : ℕ, a (j + n)) =ᵐ[μ] fun x => ∑' j : ℕ, ‖d (j + n) x‖ := by
    have hshift : Summable (fun j : ℕ => ‖a (j + n)‖) :=
      (summable_nat_add_iff n).2 haSum
    refine (Lp.coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hshift)).trans ?_
    filter_upwards [ae_all_iff.2 fun j : ℕ => ha (j + n)] with x hx
    simp only [hx]
  refine ⟨fun n => (Lp.memLp _).ae_eq (htail n), ?_⟩
  have haTendsto : Tendsto (fun n : ℕ => ∑' j : ℕ, a (j + n)) atTop (𝓝 0) := by
    have h := haSum.of_norm.tendsto_sum_tsum_nat
    have heq (n : ℕ) : (∑' j : ℕ, a (j + n)) = (∑' j, a j) - ∑ j ∈ Finset.range n, a j :=
      eq_sub_of_add_eq (by rw [add_comm, haSum.of_norm.sum_add_tsum_nat_add n])
    have hc : Tendsto (fun _ : ℕ => ∑' j, a j) atTop (𝓝 (∑' j, a j)) :=
      tendsto_const_nhds
    simpa only [heq, sub_self] using hc.sub h
  have h := (continuous_enorm.tendsto (0 : Lp ℝ p μ)).comp haTendsto
  simpa only [Function.comp_def, enorm_zero, Lp.enorm_def, eLpNorm_congr_ae (htail _)] using h

theorem lpFinite : Specs.OrdinaryV89.ApComplete.lpFiniteType := by
  intro X E _ _ _ μ p hp _ f hf
  obtain ⟨σ, hσ, hd⟩ := Metric.exists_subseq_summable_dist_of_cauchySeq f hf
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hf
  let d : ℕ → X → E := fun j x => f (σ (j + 1)) x - f (σ j) x
  let D : ℕ → Lp E p μ := fun j => f (σ (j + 1)) - f (σ j)
  have hD (j : ℕ) : ⇑(D j) =ᵐ[μ] d j := Lp.coeFn_sub _ _
  have hDNorm : Summable (fun j => ‖D j‖) := by
    simpa only [dist_eq_norm] using hd
  have hDEnorm := tsum_enorm_ne_top_iff_summable_norm.mpr hDNorm
  have hnorm (j : ℕ) : eLpNorm (d j) p μ = ‖D j‖ₑ := by
    rw [Lp.enorm_def, eLpNorm_congr_ae (hD j)]
  have hdEnorm : ∑' j, eLpNorm (d j) p μ ≠ ∞ := by
    simpa only [hnorm] using hDEnorm
  obtain ⟨htailMem, htailLim⟩ := lpAbsoluteTails (fun j => (Lp.memLp (D j)).ae_eq (hD j)) hdEnorm
  refine ⟨σ, g, hσ, hd, hg, ?_, htailMem, htailLim⟩
  have hsum : (∑' j, D j) = g - f (σ 0) := by
    apply tendsto_nhds_unique hDNorm.of_norm.tendsto_sum_tsum_nat
    have htel (n : ℕ) : (∑ j ∈ Finset.range n, D j) = f (σ n) - f (σ 0) :=
      Finset.sum_range_sub (f ∘ σ) n
    simpa only [htel, Function.comp_def] using
      (hg.comp hσ.tendsto_atTop).sub_const (f (σ 0))
  have hpoint := Lp.hasSum_coeFn_tsum hDEnorm
  rw [hsum] at hpoint
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top hp.out hdEnorm, hpoint,
    Lp.coeFn_sub g (f (σ 0)), ae_all_iff.2 hD] with x hx hs hgsub hDx
  refine ⟨hx, fun n => ?_⟩
  have ht : HasSum (fun j => d j x) (g x - f (σ 0) x) := by
    simpa only [hDx, hgsub, Pi.sub_apply] using hs
  change HasSum (fun j => d (j + n) x) (g x - f (σ n) x)
  apply (hasSum_nat_add_iff (f := fun j => d j x) n).2
  rw [show (∑ j ∈ Finset.range n, d j x) = f (σ n) x - f (σ 0) x from
    Finset.sum_range_sub (fun j => f (σ j) x) n, sub_add_sub_cancel]
  exact ht

theorem lpInfinity : Specs.OrdinaryV89.ApComplete.lpInfinityType := by
  intro X E _ _ _ μ f hf
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hf
  -- Intersect the countably many conull essential-supremum bounds.
  have bound (n : ℕ) : ∀ᵐ x ∂μ, dist (g x) (f n x) ≤ dist g (f n) := by
    have hm := (Lp.memLp g).sub (Lp.memLp (f n))
    filter_upwards [ae_le_eLpNormEssSup (f := ⇑g - ⇑(f n)) (μ := μ)] with x hx
    rw [← eLpNorm_exponent_top hm.aestronglyMeasurable] at hx
    rw [dist_eq_norm, Lp.dist_def]
    simpa using ENNReal.toReal_mono hm.eLpNorm_lt_top.ne hx
  obtain ⟨N, hsub, hN, hNnull⟩ :=
    exists_measurable_superset_of_null (ae_iff.1 (ae_all_iff.2 bound))
  refine ⟨g, N, hg, hN, hNnull, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 hg ε hε] with n hn x hx
  have hx' : ∀ k, dist (g x) (f k x) ≤ dist g (f k) := by
    by_contra h
    exact hx (hsub h)
  exact (hx' n).trans_lt (by rwa [dist_comm])

end Lp

section Hilbert

theorem hilbertCompletion :
    Specs.OrdinaryV89.ApComplete.hilbertCompletionType := by
  intro 𝕜 E _ _ _
  exact ⟨inferInstance, Completion.denseRange_coe, Completion.inner_coe⟩

theorem hilbertRepresentatives :
    Specs.OrdinaryV89.ApComplete.hilbertRepresentativesType := by
  intro E _
  have he : Isometry ((↑) : E → Completion E) := Completion.coe_isometry
  have hc (u : ℕ → E) : CauchySeq (fun n => (u n : Completion E)) ↔ CauchySeq u := by
    simp only [Metric.cauchySeq_iff, he.dist_eq]
  refine ⟨fun u hu => cauchySeq_tendsto_of_complete ((hc u).mpr hu), ?_, ?_⟩
  · intro x
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe x)
    choose u hu using hv
    have ht : Tendsto (fun n => (u n : Completion E)) atTop (𝓝 x) := by
      simpa only [hu] using hlim
    exact ⟨u, (hc u).mp ht.cauchySeq, ht⟩
  · intro u v x y hx hy
    have h := hx.dist hy
    simp only [he.dist_eq, dist_eq_norm] at h
    constructor
    · rintro rfl
      simpa using h
    · intro hzero
      exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique h hzero))

theorem hilbertInnerLimit :
    Specs.OrdinaryV89.ApComplete.hilbertInnerLimitType := by
  intro 𝕜 E _ _ _ u v x y hx hy
  simpa only [Completion.inner_coe] using (hx.inner (𝕜 := 𝕜) hy)

end Hilbert

end OrdinaryV89.ApComplete
