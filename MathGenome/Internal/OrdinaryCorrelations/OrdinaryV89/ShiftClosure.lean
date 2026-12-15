import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ShiftClosure

open Filter Set
open scoped BigOperators Topology ENat ENNReal NNReal

namespace OrdinaryV89.ShiftClosure

noncomputable section

namespace Implementation

abbrev Word := ShiftClosure.Word
abbrev leftShift := ShiftClosure.leftShift
abbrev wordDistance := ShiftClosure.wordDistance
abbrev PrefixCover := ShiftClosure.PrefixCover
abbrev HasSubexponentialPrefixCovers := ShiftClosure.HasSubexponentialPrefixCovers
abbrev ClosedWords := ShiftClosure.ClosedWords

end Implementation

private def weight (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ (j + 1)

private lemma weight_nonneg (j : ℕ) : 0 ≤ weight j := by unfold weight; positivity
private lemma weight_pos (j : ℕ) : 0 < weight j := by unfold weight; positivity

private lemma weight_summable : Summable weight := by
  change Summable (fun j : ℕ => (1 / 2 : ℝ) ^ (j + 1))
  simpa only [pow_succ] using summable_geometric_two.mul_right (1 / 2)

private lemma weight_sum : ∑' j, weight j = 1 := by
  simp only [weight, pow_succ, tsum_mul_right, tsum_geometric_two]
  norm_num

private lemma letter_dist_le (x y : K) : ‖(x : ℂ) - (y : ℂ)‖ ≤ 2 :=
  (norm_sub_le _ _).trans (by
    have hx : ‖(x : ℂ)‖ ≤ 1 := x.property
    have hy : ‖(y : ℂ)‖ ≤ 1 := y.property
    linarith)

private lemma word_summable (x y : Word) :
    Summable (fun j => weight j * ‖(x j : ℂ) - (y j : ℂ)‖) :=
  Summable.of_nonneg_of_le
    (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _))
    (fun j => mul_le_mul_of_nonneg_left (letter_dist_le (x j) (y j)) (weight_nonneg j))
    (weight_summable.mul_right 2)

private lemma weighted_letter_le (x y : Word) (j : ℕ) :
    weight j * ‖(x j : ℂ) - (y j : ℂ)‖ ≤ wordDistance x y :=
  (word_summable x y).le_tsum j fun k _ => mul_nonneg (weight_nonneg k) (norm_nonneg _)

private lemma wordDistance_le_of_prefix (x y : Word) (n : ℕ) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j < n, ‖(x j : ℂ) - (y j : ℂ)‖ ≤ r) :
    wordDistance x y ≤ r + 2 * (1 / 2 : ℝ)^n := by
  change (∑' j, weight j * ‖(x j : ℂ) - (y j : ℂ)‖) ≤ _
  rw [← (word_summable x y).sum_add_tsum_nat_add n]
  apply add_le_add
  · calc
      _ ≤ ∑ j ∈ Finset.range n, weight j * r :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left (h j (Finset.mem_range.mp hj)) (weight_nonneg j)
      _ ≤ ∑' j, weight j * r :=
        (weight_summable.mul_right r).sum_le_tsum _ fun j _ => mul_nonneg (weight_nonneg j) hr
      _ = r := by rw [tsum_mul_right, weight_sum, one_mul]
  · let a : ℝ := 2 * (1 / 2 : ℝ)^n
    have hs := (summable_nat_add_iff n).mpr (word_summable x y)
    calc
      _ ≤ ∑' j, weight j * a := by
        refine hs.tsum_le_tsum (fun j => ?_) (weight_summable.mul_right a)
        calc
          _ ≤ weight (j + n) * 2 :=
            mul_le_mul_of_nonneg_left (letter_dist_le _ _) (weight_nonneg _)
          _ = weight j * a := by
            dsimp [a, weight]
            rw [show j + n + 1 = (j + 1) + n by omega, pow_add]
            ring
      _ = _ := by rw [tsum_mul_right, weight_sum, one_mul]

private lemma exists_small_tail {r : ℝ} (hr : 0 < r) :
    ∃ n : ℕ, 2 * (1 / 2 : ℝ)^n < r := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul (2 : ℝ)
  rw [mul_zero] at h
  exact (h.eventually_lt_const hr).exists

@[instance_reducible] private def rawWordMetric : MetricSpace Word where
  dist := wordDistance
  dist_self x := by simp [wordDistance]
  dist_comm x y := by simp only [wordDistance, norm_sub_rev]
  dist_triangle x y z := by
    change (∑' j, weight j * ‖(x j : ℂ) - (z j : ℂ)‖) ≤
      (∑' j, weight j * ‖(x j : ℂ) - (y j : ℂ)‖) +
      (∑' j, weight j * ‖(y j : ℂ) - (z j : ℂ)‖)
    rw [← (word_summable x y).tsum_add (word_summable y z)]
    refine (word_summable x z).tsum_le_tsum (fun j => ?_)
      ((word_summable x y).add (word_summable y z))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (norm_sub_le_norm_sub_add_norm_sub (x j : ℂ) (y j : ℂ) (z j : ℂ)) (weight_nonneg j)
  eq_of_dist_eq_zero {x y} h := by
    funext j
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have hb := weighted_letter_le x y j
    change wordDistance x y = 0 at h
    rw [h] at hb
    exact le_antisymm (nonpos_of_mul_nonpos_right hb (weight_pos j)) (norm_nonneg _)

private theorem rawWordMetric_topology :
    (inferInstance : TopologicalSpace Word) =
      rawWordMetric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  apply le_antisymm
  · apply (@continuous_id_iff_le Word _ rawWordMetric.toUniformSpace.toTopologicalSpace).mp
    apply (@Metric.continuous_iff' Word Word rawWordMetric.toPseudoMetricSpace inferInstance id).mpr
    intro x ε hε
    obtain ⟨n, hn⟩ := exists_small_tail (show 0 < ε / 2 by positivity)
    have hnhood : ((↑(Finset.range n) : Set ℕ).pi fun j => Metric.ball (x j) (ε / 2)) ∈ 𝓝 x :=
      set_pi_mem_nhds (Finset.range n).finite_toSet fun j _ => Metric.ball_mem_nhds _ (by positivity)
    filter_upwards [hnhood] with y hy
    change wordDistance y x < ε
    refine (wordDistance_le_of_prefix y x n (r := ε / 2) (by positivity) ?_).trans_lt (by linarith)
    intro j hj
    have hmem := Metric.mem_ball.mp (hy j (Finset.mem_range.mpr hj))
    exact (show ‖(y j : ℂ) - (x j : ℂ)‖ < ε / 2 from
      by simpa only [Subtype.dist_eq, dist_eq_norm] using hmem).le
  · apply (@continuous_id_iff_le Word rawWordMetric.toUniformSpace.toTopologicalSpace _).mp
    apply @continuous_pi Word ℕ (fun _ => K) rawWordMetric.toUniformSpace.toTopologicalSpace _ id
    intro j
    apply (@Metric.continuous_iff Word K rawWordMetric.toPseudoMetricSpace _ (fun x => x j)).mpr
    intro x ε hε
    refine ⟨weight j * ε, mul_pos (weight_pos j) hε, fun y hy => ?_⟩
    change dist (y j : ℂ) (x j : ℂ) < ε
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left ((weighted_letter_le y x j).trans_lt hy) (weight_nonneg j)

/-- The ambient word metric, with the product topology definitionally. -/
instance wordMetric : MetricSpace Word :=
  rawWordMetric.replaceTopology rawWordMetric_topology

@[simp] theorem dist_word (x y : Word) : dist x y = wordDistance x y := rfl


private instance diskCompact : CompactSpace K := by
  apply isCompact_iff_compactSpace.mp
  convert isCompact_closedBall (0 : ℂ) 1 using 1
  ext z
  simp [K, Metric.mem_closedBall, dist_eq_norm]

instance closedWordsCompact (S : Set Word) : CompactSpace (ClosedWords S) :=
  isCompact_iff_compactSpace.mp isClosed_closure.isCompact

theorem closedWords_nonempty {S : Set Word} (hS : S.Nonempty) :
    Nonempty (ClosedWords S) :=
  hS.mono subset_closure |>.to_subtype

theorem continuous_leftShift : Continuous leftShift :=
  continuous_pi fun j => continuous_apply (j + 1)

/-- The restriction of the left shift to the closure of its stable family. -/
def closureShift {S : Set Word} (hS : MapsTo leftShift S S) : ClosedWords S → ClosedWords S :=
  fun x => ⟨leftShift x.val, hS.closure continuous_leftShift x.property⟩

theorem continuous_closureShift {S : Set Word} (hS : MapsTo leftShift S S) :
    Continuous (closureShift hS) :=
  (continuous_leftShift.comp continuous_subtype_val).subtype_mk _

@[simp] theorem closureShift_iterate_apply {S : Set Word} (hS : MapsTo leftShift S S)
    (x : ClosedWords S) (i j : ℕ) :
    ((closureShift hS)^[i] x).val j = x.val (j + i) := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change ((closureShift hS)^[i] x).val (j + 1) = _
    rw [ih, show j + 1 + i = j + i.succ by omega]

theorem continuous_letter (j : ℕ) : Continuous (fun x : Word => (x j : ℂ)) :=
  continuous_subtype_val.comp (continuous_apply j)

/-- The zeroth coordinate of a word in the closure, as a continuous observable. -/
def firstCoordinate (S : Set Word) : C(ClosedWords S, ℂ) :=
  ⟨fun x => (x.val 0 : ℂ), (continuous_letter 0).comp continuous_subtype_val⟩

theorem PrefixCover.closure {S : Set Word} {r : ℝ} {n : ℕ} {C : Finset (Fin n → ℂ)}
    (hC : PrefixCover S r n C) : PrefixCover (closure S) r n C := by
  let B (c : Fin n → ℂ) : Set Word :=
    ⋂ j : Fin n, {x | ‖(x j : ℂ) - c j‖ ≤ r}
  have closedB (c : Fin n → ℂ) : IsClosed (B c) :=
    isClosed_iInter fun j =>
      isClosed_le (((continuous_letter (j : ℕ)).sub continuous_const).norm) continuous_const
  have hsub : S ⊆ ⋃ c ∈ C, B c := by
    simpa only [PrefixCover, subset_def, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop, B] using hC
  have hclosed := (isClosed_biUnion_finset fun c _ => closedB c).closure_subset_iff.mpr hsub
  simpa only [PrefixCover, subset_def, mem_iUnion, mem_iInter, mem_ofPred_eq, exists_prop, B] using hclosed

private theorem mem_orbitBall_of_dist_lt {Y : Type*} [MetricSpace Y] (T : Y → Y)
    {J : ℕ} {δ : ℝ} (hδ : 0 < δ) {x y : Y}
    (h : ∀ j < J, dist ((T^[j]) y) ((T^[j]) x) < δ) :
    y ∈ LocalUniformity.orbitBall T J δ x := by
  let r : ℝ≥0 := ⟨δ, hδ.le⟩
  have hr : ⊥ < r := hδ
  change (Finset.range J).sup (fun j => nndist ((T^[j]) x) ((T^[j]) y)) < r
  rw [Finset.sup_lt_iff hr]
  intro j hj
  change dist ((T^[j]) x) ((T^[j]) y) < δ
  rw [dist_comm]
  exact h j (Finset.mem_range.mp hj)

/-- A prefix cover at radius `r` gives an orbit cover with at most the same
number of centres, using `k` extra coordinates to control the tail. -/
theorem orbitBallCoverNumber_le_of_prefixCover {S : Set Word}
    (hS : S.Nonempty) (hshift : MapsTo leftShift S S)
    {J k : ℕ} {δ r : ℝ} (hδ : 0 < δ) (hr : 0 ≤ r)
    (htail : 2 * r + 2 * (1 / 2 : ℝ)^k < δ)
    {C : Finset (Fin (J + k) → ℂ)} (hC : PrefixCover S r (J + k) C) :
    LocalUniformity.orbitBallCoverNumber (closureShift hshift) δ J ≤ (C.card : ℕ∞) := by
  classical
  obtain ⟨x₀⟩ := closedWords_nonempty hS
  let Fits (c : Fin (J + k) → ℂ) (x : ClosedWords S) :=
    ∀ j : Fin (J + k), ‖(x.val j : ℂ) - c j‖ ≤ r
  let center (c : Fin (J + k) → ℂ) : ClosedWords S :=
    if h : ∃ x : ClosedWords S, Fits c x then h.choose else x₀
  have hcover : (univ : Set (ClosedWords S)) ⊆
      ⋃ y ∈ C.image center, LocalUniformity.orbitBall (closureShift hshift) J δ y := by
    intro x _
    obtain ⟨c, hc, hx⟩ := hC.closure x.val x.property
    have hex : ∃ y : ClosedWords S, Fits c y := ⟨x, hx⟩
    have hc' : Fits c (center c) := by simpa only [center, dite_eq_left hex] using hex.choose_spec
    refine mem_iUnion₂.mpr ⟨center c, Finset.mem_image_of_mem center hc, ?_⟩
    apply mem_orbitBall_of_dist_lt _ hδ
    intro i hi
    change wordDistance (((closureShift hshift)^[i] x).val)
      (((closureShift hshift)^[i] (center c)).val) < δ
    apply (wordDistance_le_of_prefix _ _ k (r := 2 * r) (by positivity) ?_).trans_lt htail
    intro j hj
    simp only [closureShift_iterate_apply]
    let l : Fin (J + k) := ⟨j + i, by omega⟩
    calc
      _ ≤ ‖(x.val l : ℂ) - c l‖ + ‖(c l) - ((center c).val l : ℂ)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ 2 * r := by rw [norm_sub_rev (c l), two_mul]; exact add_le_add (hx l) (hc' l)
  unfold LocalUniformity.orbitBallCoverNumber
  exact (iInf₂_le (C.image center) hcover).trans (by exact_mod_cast Finset.card_image_le)

theorem hasZeroOrbitBallEntropy_closureShift {S : Set Word} (hS : S.Nonempty)
    (hshift : MapsTo leftShift S S) (hC : HasSubexponentialPrefixCovers S) :
    LocalUniformity.HasZeroOrbitBallEntropy (closureShift hshift) := by
  intro δ hδ ε hε
  obtain ⟨k, hk⟩ := exists_small_tail (show 0 < δ / 2 by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hC (δ / 4) (by positivity) (ε / 2) (by positivity))
  filter_upwards [eventually_ge_atTop (max N k)] with J hJ
  obtain ⟨C, hc, hcard⟩ := hN (J + k) (by omega)
  have hle := orbitBallCoverNumber_le_of_prefixCover hS hshift hδ
    (show 0 ≤ δ / 4 by positivity) (by linarith) hc
  apply (ENat.toENNReal_mono hle).trans
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  refine hcard.trans (Real.exp_le_exp.mpr ?_)
  push_cast
  have hkJ : (k : ℝ) ≤ (J : ℝ) := by exact_mod_cast (show k ≤ J by omega)
  nlinarith

theorem zeroEntropy : Spec.zeroEntropyStatement := by
  refine ⟨wordMetric, rfl, fun _ _ => rfl, ?_⟩
  intro S hS hshift hC
  exact ⟨closedWords_nonempty hS, closedWordsCompact S, closureShift hshift, fun _ => rfl,
    continuous_closureShift hshift, hasZeroOrbitBallEntropy_closureShift hS hshift hC,
    (firstCoordinate S).continuous⟩

end
end OrdinaryV89.ShiftClosure
