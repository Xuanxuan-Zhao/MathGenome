import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.SubspaceBlocks
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_BLOCK
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_PERTURB
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_GLIDING
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.UnconditionalC0Obstruction

open Filter Topology ExpandedFA.P1 UnconditionalC0Obstruction
open C15PartialSums.Spec (basisConstant)
namespace JointAnalysis.AN08.Bases
universe v w

theorem weakNullProjections : Spec.weakNullProjectionsType.{v,w} := by
  intro 𝕜 E _ _ _ _ e h z hz N
  obtain ⟨b, _, _, hp⟩ := continuousBasis h
  simpa only [hp, Spec.initialSumValue, C15Basis.rawPartialSum] using
    initial_projections_tendsto_zero b z (fun i => hz (b.coord i)) N

variable {𝕜 : Type v} {E : Type w} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

private theorem inverseError (U : E ≃L[𝕜] E) {δ : ℝ}
    (hb : ‖U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ ≤ δ)
    (hi : ‖U.symm.toContinuousLinearMap‖ ≤ (1 - δ)⁻¹) :
    ‖U.symm.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E‖ ≤ δ / (1 - δ) := by
  rw [norm_sub_rev, div_eq_mul_inv]
  have he : ContinuousLinearMap.id 𝕜 E - U.symm.toContinuousLinearMap =
      (U.toContinuousLinearMap - ContinuousLinearMap.id 𝕜 E).comp U.symm.toContinuousLinearMap := by
    ext x
    simp
  rw [he]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul hb hi (norm_nonneg _) ((norm_nonneg _).trans hb))

private theorem smallBudget (K : ℝ) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < a / 2 ∧ d < ε ∧
      2 * K * (d / (a / 2)) < min (1 / 2) (ε / 2) := by
  have ht : Tendsto (fun d : ℝ => 2 * K * (d / (a / 2))) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (h.div_const (a / 2)).const_mul (2 * K)
  have h₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := self_mem_nhdsWithin
  have h₂ : ∀ᶠ d : ℝ in 𝓝[>] 0, d < a / 2 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos ha))
  have h₃ : ∀ᶠ d : ℝ in 𝓝[>] 0, d < ε := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)
  exact (h₁.and (h₂.and (h₃.and (ht.eventually
    (gt_mem_nhds (lt_min (by norm_num) (half_pos hε))))))).exists

private theorem blockTolerances [CompleteSpace E] {e : ℕ → E}
    (h : IsSchauderBasis (𝕜 := 𝕜) e) {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ η : ℕ → ℝ, (∀ j, 0 < η j) ∧ ∀ (m : ℕ → ℕ) (z u : ℕ → E),
      m 0 = 0 → StrictMono m → (∀ j, a ≤ ‖z j‖) → (∀ j, ‖z j - u j‖ < η j) →
      (∀ j, ∃ c : ℕ → 𝕜, u j = ∑ i ∈ Finset.Ico (m j) (m (j+1)), c i • e i) →
      Spec.blockApproximation (𝕜 := 𝕜) e z u ε := by
  obtain ⟨P, hp, _⟩ := projectionBounds h
  obtain ⟨d, hd, hda, hde, hsmall⟩ := smallBudget (basisConstant P) ha hε
  let η := fun j : ℕ => d / 2 / 2 ^ j
  have hs : HasSum η d := hasSum_geometric_two' d
  have hpos (j) : 0 < η j := by unfold η; positivity
  refine ⟨η, hpos, ?_⟩
  intro m z u hzero hm hz herr hrep
  have hu (j) : a / 2 ≤ ‖u j‖ := by
    have hj := (hs.summable.le_tsum j (fun i _ => (hpos i).le)).trans_eq hs.tsum_eq
    linarith [norm_sub_norm_le (z j) (u j), hz j, herr j]
  have hn (j) : u j ≠ 0 := norm_pos_iff.mp ((half_pos ha).trans_le (hu j))
  have he := Summable.of_nonneg_of_le (fun j => norm_nonneg (z j - u j))
    (fun j => (herr j).le) hs.summable
  have ht := (he.tsum_le_tsum (fun j => (herr j).le) hs.summable).trans_eq hs.tsum_eq
  obtain ⟨⟨hb, hk⟩, _⟩ := blockBasicity h (basisConstant P) hp.norm_bound m hzero hm u hn hrep
  obtain ⟨T, hT, _⟩ := projectionBounds hb
  have hK : basisConstant T ≤ basisConstant P := by
    apply ciSup_le
    intro n
    apply (T n).opNorm_le_bound hp.nonneg
    intro x
    rw [hT.agrees]
    exact hk n x
  let r := fun j => ‖z j - u j‖ / ‖u j‖
  have hr (j) : r j ≤ η j / (a / 2) :=
    div_le_div₀ (hpos j).le (herr j).le (half_pos ha) (hu j)
  have hr0 (j) : 0 ≤ r j := div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hs' := hs.div_const (a / 2)
  have hsum := Summable.of_nonneg_of_le hr0 hr hs'.summable
  have htotal := (hsum.tsum_le_tsum hr hs'.summable).trans_eq hs'.tsum_eq
  let δ := 2 * basisConstant T * ∑' j, r j
  have hδ : δ < min (1 / 2) (ε / 2) :=
    lt_of_le_of_lt (mul_le_mul (mul_le_mul_of_nonneg_left hK (by norm_num : (0 : ℝ) ≤ 2))
      htotal (tsum_nonneg hr0) (mul_nonneg (by norm_num) hp.nonneg)) hsmall
  obtain ⟨hhalf, heps⟩ := lt_min_iff.mp hδ
  have hlt : δ < 1 := by linarith
  obtain ⟨hz', heq, U, hU, hdist, hinv, _⟩ :=
    quantitativePerturbation (y := z) hb T hT.agrees hsum hlt
  refine ⟨⟨m, hzero, hm, fun j => ⟨hn j, hrep j⟩⟩, he, ht.trans_lt hde, hb,
    hz', heq, U, hU, hdist.trans_lt (show δ < ε by linarith), ?_⟩
  apply (inverseError U (δ := δ) hdist hinv).trans_lt
  rw [div_lt_iff₀ (by linarith : 0 < 1 - δ)]
  nlinarith

theorem gliding : Spec.glidingType.{v,w} := by
  intro 𝕜 E _ _ _ _ e h z hl hz ε hε
  obtain ⟨a, ha, hlow⟩ := hl
  obtain ⟨η, hη, hfinish⟩ := blockTolerances h ha hε
  obtain ⟨b, hb, _, hp⟩ := continuousBasis h
  have hc (i : ℕ) : Tendsto (fun j => b.coord i (z j)) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => b.proj (i+1) (z j)) atTop (𝓝 0) := by
      simp only [hp]
      exact hz (i+1)
    simpa only [Function.comp_def, coord_initial_projection, ite_eq_left (Nat.lt_succ_self i),
      map_zero] using ((b.coord i).continuous.tendsto 0).comp ht
  obtain ⟨s, m, hs, hm, hzero, herr⟩ := coordinate_null_block_approximation b z hc η hη
  let u := fun j => ∑ i ∈ Finset.Ico (m j) (m (j+1)), b.coord i (z (s j)) • b i
  refine ⟨s, u, hs, hfinish m (z ∘ s) u hzero hm (fun j => hlow (s j)) herr ?_⟩
  intro j
  refine ⟨fun i => b.coord i (z (s j)), ?_⟩
  rw [← hb]

theorem glidingSubspace : Spec.glidingSubspaceType.{v,w} := by
  intro 𝕜 E _ _ _ _ e h Y hy hd ε hε
  obtain ⟨η, hη, hfinish⟩ := blockTolerances h zero_lt_one hε
  obtain ⟨m, z, u, hzero, hm, hall⟩ := subspaceBlocks h Y hy hd η hη
  refine ⟨z, u, fun j => ⟨(hall j).1, (hall j).2.1, (hall j).2.2.1⟩,
    hfinish m z u hzero hm (fun j => (hall j).2.1.ge) ?_ (fun j => (hall j).2.2.2.2)⟩
  intro j
  rw [norm_sub_rev]
  exact (hall j).2.2.2.1

end JointAnalysis.AN08.Bases
