import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BasisProbability
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Powerset

namespace ArithmeticShiftLaws.BasisProbability

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal InnerProductSpace

private theorem unit_normal {d : ℕ} {ι : Type*} [Fintype ι]
    (h : Fintype.card ι < d) (y : ι → Space d) :
    ∃ v : Space d, ‖v‖ = 1 ∧ ∀ j, ⟪v, y j⟫_ℝ = 0 := by
  let K := Submodule.span ℝ (Set.range y)
  have hK : Module.finrank ℝ K < d := (finrank_range_le_card (R := ℝ) y).trans_lt h
  have hdim := K.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hdim
  have hne : Kᗮ ≠ ⊥ := by
    intro he
    rw [he, finrank_bot, add_zero] at hdim
    omega
  obtain ⟨v, hv, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖v‖⁻¹ • v, norm_smul_inv_norm (𝕜 := ℝ) hn, fun j ↦ ?_⟩
  exact Submodule.inner_left_of_mem_orthogonal
    (Submodule.subset_span (Set.mem_range_self j)) (Kᗮ.smul_mem _ hv)

private theorem sum_mem_symmetricHull {ι : Type*} [Fintype ι] [Nonempty ι]
    {d : ℕ} (x : ι → Space d) (c : ι → ℝ) (hc : ∑ i, |c i| ≤ 1) :
    (∑ i, c i • x i) ∈ convexHull ℝ (Set.range x ∪ Set.range (fun i ↦ -x i)) := by
  classical
  let K := convexHull ℝ (Set.range x ∪ Set.range (fun i ↦ -x i))
  have hK : Convex ℝ K := convex_convexHull _ _
  have hp (i : ι) : x i ∈ K := subset_convexHull ℝ _ (Or.inl ⟨i, rfl⟩)
  have hn (i : ι) : -x i ∈ K := subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)
  let i₀ : ι := Classical.choice inferInstance
  have hz : 0 ∈ K := by simpa using hK.midpoint_mem (hp i₀) (hn i₀)
  let w : Option ι → ℝ
    | none => 1 - ∑ i, |c i|
    | some i => |c i|
  let z : Option ι → Space d
    | none => 0
    | some i => if 0 ≤ c i then x i else -x i
  have hsum : (∑ i, w i) = 1 := by simp [Fintype.sum_option, w]
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    cases i with
    | none => exact sub_nonneg.mpr hc
    | some i => exact abs_nonneg _
  have hm : ∀ i, z i ∈ K := by
    intro i
    cases i with
    | none => exact hz
    | some i =>
      change (if 0 ≤ c i then x i else -x i) ∈ K
      split
      · exact hp i
      · exact hn i
  have hterm (i : ι) : w (some i) • z (some i) = c i • x i := by
    by_cases hi : 0 ≤ c i
    · simp [w, z, hi, abs_of_nonneg hi]
    · simp [w, z, hi, abs_of_neg (lt_of_not_ge hi)]
  simpa only [Fintype.sum_option, show z none = 0 from rfl, smul_zero, zero_add, hterm]
    using hK.sum_mem (t := Finset.univ) (fun i _ ↦ hw i) hsum (fun i _ ↦ hm i)

theorem normalSelection : NormalSelectionSpec := by
  classical
  intro d hd ι _ hcard
  have hsmall (i : ι) : Fintype.card {j : ι // j ≠ i} < d := by
    rw [Fintype.card_subtype_compl (fun j ↦ j = i), Fintype.card_subtype_eq, hcard]
    omega
  choose normal hnormal using fun (i : ι) (y : {j : ι // j ≠ i} → Space d) ↦
    unit_normal (hsmall i) y
  refine ⟨normal, hnormal, fun η hη x ↦ ?_⟩
  contrapose!
  intro hheight
  let n (i : ι) := normal i (fun j ↦ x j)
  change ∀ i, η < |⟪n i, x i⟫_ℝ| at hheight
  have hunit (i : ι) : ‖n i‖ = 1 := (hnormal i _).1
  have hortho (i j : ι) (h : j ≠ i) : ⟪n i, x j⟫_ℝ = 0 :=
    (hnormal i _).2 ⟨j, h⟩
  have hcalc (c : ι → ℝ) (i : ι) :
      ⟪n i, ∑ j, c j • x j⟫_ℝ = c i * ⟪n i, x i⟫_ℝ := by
    rw [inner_sum]
    simp only [real_inner_smul_right]
    exact Finset.sum_eq_single i (fun j _ hj ↦ by rw [hortho i j hj, mul_zero]) (by simp)
  have hi (i : ι) : ⟪n i, x i⟫_ℝ ≠ 0 := by
    intro hz
    have := hheight i
    rw [hz, abs_zero] at this
    exact (lt_asymm hη this)
  -- Pairing a dependence relation with the chosen normals isolates each coefficient.
  have hlin : LinearIndependent ℝ x := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have he := hcalc c i
    rw [hc, inner_zero_right] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (hi i)
  have hfin : Fintype.card ι = Module.finrank ℝ (Space d) :=
    hcard.trans finrank_euclideanSpace_fin.symm
  have hspan := hlin.span_eq_top_of_card_eq_finrank' hfin
  refine ⟨hlin, hspan, fun y hy ↦ ?_⟩
  have hne : Nonempty ι := Fintype.card_pos_iff.mp (hcard.symm ▸ hd)
  obtain ⟨c, hc⟩ := ((span_range_eq_top_iff_surjective_fintypeLinearCombination ℝ x).mp hspan) y
  change (∑ i, c i • x i) = y at hc
  have hnorm : ‖y‖ ≤ η / (2 * (d : ℝ)) := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  -- The same pairing computes each inverse basis coordinate of a vector in the ball.
  have hcoord (i : ι) : |c i| ≤ 1 / (2 * (d : ℝ)) := by
    have hb := norm_inner_le_norm (𝕜 := ℝ) (n i) y
    have he : ⟪n i, y⟫_ℝ = c i * ⟪n i, x i⟫_ℝ := hc ▸ hcalc c i
    rw [hunit i, one_mul, Real.norm_eq_abs, he, abs_mul] at hb
    have hh := mul_le_mul_of_nonneg_left (hheight i).le (abs_nonneg (c i))
    have hle := hh.trans (hb.trans hnorm)
    apply (mul_le_mul_iff_of_pos_right hη).mp
    rwa [div_mul_eq_mul_div, one_mul]
  have hs : ∑ i, |c i| ≤ 1 := calc
    ∑ i, |c i| ≤ ∑ _i : ι, (1 / (2 * (d : ℝ))) :=
      Finset.sum_le_sum (fun i _ ↦ hcoord i)
    _ = 1 / 2 := by
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
      field_simp
    _ ≤ 1 := by norm_num
  exact hc ▸ sum_mem_symmetricHull x c hs

theorem projectionFailureBound : ProjectionFailureBoundSpec := by
  intro Ω _ μ _ d D _ _ X η δ _ hspread direction hdir
  let v : Space d := ‖direction‖⁻¹ • direction
  have hv : ‖v‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hdir
  have hn : 0 < ‖direction‖ := norm_pos_iff.mpr hdir
  have hsub : ProjectionFailure X η direction ⊆ ⋃ i, {ω | |⟪v, X i ω⟫_ℝ| ≤ η} := by
    rintro ω ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    change |⟪v, X i ω⟫_ℝ| ≤ η
    rw [show ⟪v, X i ω⟫_ℝ = ‖direction‖⁻¹ * ⟪direction, X i ω⟫_ℝ by
      simp [v, real_inner_smul_left], abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le), ← div_eq_inv_mul]
    exact (div_le_iff₀ hn).mpr hi.le
  calc
    _ ≤ μ (⋃ i, {ω | |⟪v, X i ω⟫_ℝ| ≤ η}) := measure_mono hsub
    _ ≤ ∑' i, μ {ω | |⟪v, X i ω⟫_ℝ| ≤ η} := measure_iUnion_le _
    _ ≤ (↑(d * (D + 1) : ℕ) : ℝ≥0∞) * (δ : ℝ≥0∞) := by
      calc
        _ = ∑ i, μ {ω | |⟪v, X i ω⟫_ℝ| ≤ η} := tsum_fintype _
        _ ≤ ∑ _i : Fin (d * (D + 1)), (δ : ℝ≥0∞) :=
          Finset.sum_le_sum fun i _ ↦ (hspread i v hv).le
        _ = _ := by simp [nsmul_eq_mul]

/-- Sum fixed-direction bounds over the countably many fibers of the other edges. -/
private theorem conditioned_slab_bound {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : Ω → Space d} {Y : Ω → β} (hY : Measurable Y) (hind : IndepFun X Y μ)
    (T : Set β) (hT : T.Countable) (hsupp : ∀ᵐ ω ∂μ, Y ω ∈ T)
    (n : β → Space d) (η : ℝ) (δ : ℝ≥0∞)
    (hslab : ∀ a, μ {ω | |⟪n a, X ω⟫_ℝ| ≤ η} ≤ δ) :
    μ {ω | |⟪n (Y ω), X ω⟫_ℝ| ≤ η} ≤ δ := by
  let : Countable T := hT.to_subtype
  let F (a : T) : Set Ω := Y ⁻¹' {a.val}
  let S (a : T) : Set (Space d) := {x | |⟪n a, x⟫_ℝ| ≤ η}
  have hF (a : T) : MeasurableSet (F a) := hY (measurableSet_singleton _)
  have hS (a : T) : MeasurableSet (S a) :=
    measurableSet_le (((continuous_const.inner continuous_id).abs).measurable) measurable_const
  have hdis : Pairwise (fun a b ↦ Disjoint (F a) (F b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro ω ha hb
    exact hab (Subtype.ext ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb)))
  have hsum : (∑' a, μ (F a)) ≤ 1 := by
    rw [← measure_iUnion hdis hF]
    simpa using (measure_mono (μ := μ) (Set.subset_univ (⋃ a, F a)))
  have hproduct (a : T) : μ (X ⁻¹' S a ∩ F a) ≤ δ * μ (F a) := by
    rw [hind.measure_inter_preimage_eq_mul (S a) {a.val} (hS a) (measurableSet_singleton _)]
    gcongr
    exact hslab a
  have hcover : {ω | |⟪n (Y ω), X ω⟫_ℝ| ≤ η} ≤ᵐ[μ] ⋃ a, X ⁻¹' S a ∩ F a := by
    filter_upwards [hsupp] with ω hω h
    exact Set.mem_iUnion.mpr ⟨⟨Y ω, hω⟩, h, rfl⟩
  calc
    _ ≤ μ (⋃ a, X ⁻¹' S a ∩ F a) := measure_mono_ae hcover
    _ ≤ ∑' a, μ (X ⁻¹' S a ∩ F a) := measure_iUnion_le _
    _ ≤ ∑' a, δ * μ (F a) := ENNReal.tsum_le_tsum hproduct
    _ = δ * ∑' a, μ (F a) := ENNReal.tsum_mul_left
    _ ≤ δ * 1 := by gcongr
    _ = δ := mul_one _

private theorem one_family_failure_bound {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (hd : 0 < d)
    (hcard : Fintype.card ι = d) (X : ι → Ω → Space d) (η : ℝ) (δ : ℝ≥0)
    (hη : 0 < η) (hm : ∀ i, Measurable (X i)) (hind : iIndepFun X μ)
    (hsupp : ∀ i, ∃ S : Set (Space d), S.Countable ∧ ∀ᵐ ω ∂μ, X i ω ∈ S)
    (hspread : Spread μ X η δ) :
    μ {ω | ¬ BasisGood (η / (2 * d)) (fun i ↦ X i ω)} ≤ (d : ℝ≥0∞) * (δ : ℝ≥0∞) := by
  classical
  obtain ⟨n, hn, hdetect⟩ := normalSelection hd hcard
  choose T hT hmass using hsupp
  let A (i : ι) : Set Ω := {ω | |⟪n i (fun j ↦ X j ω), X i ω⟫_ℝ| ≤ η}
  have hA (i : ι) : μ (A i) ≤ (δ : ℝ≥0∞) := by
    let others : Set ι := {j | j ≠ i}
    let Y (ω : Ω) (j : others) : Space d := X j ω
    have hmY : Measurable Y := Measurable.of_eval fun j ↦ hm j
    have hdis : Disjoint ({i} : Set ι) others := by simp [others]
    have hblocks := hind.indepFun_set {i} others hdis hm
    have hXY : IndepFun (X i) Y μ :=
      hblocks.comp (measurable_pi_apply (X := fun _ : ({i} : Set ι) ↦ Space d)
        ⟨i, Set.mem_singleton i⟩) measurable_id
    let B : Set (others → Space d) := {a | ∀ j : others, a j ∈ T j}
    have hB : B.Countable := Set.countable_pi fun j ↦ hT j
    have hs : ∀ᵐ ω ∂μ, Y ω ∈ B := by
      filter_upwards [ae_all_iff.mpr hmass] with ω hω
      exact fun j ↦ hω j
    exact conditioned_slab_bound hmY hXY B hB hs (n i) η δ
      (fun a ↦ (hspread i (n i a) (hn i a).1).le)
  have hcover : {ω | ¬ BasisGood (η / (2 * d)) (fun i ↦ X i ω)} ⊆ ⋃ i, A i := by
    intro ω hω
    exact Set.mem_iUnion.mpr (hdetect η hη (fun i ↦ X i ω) hω)
  calc
    _ ≤ μ (⋃ i, A i) := measure_mono hcover
    _ ≤ ∑' i, μ (A i) := measure_iUnion_le _
    _ ≤ ∑' _i : ι, (δ : ℝ≥0∞) := ENNReal.tsum_le_tsum hA
    _ = _ := by simp [tsum_fintype, hcard, nsmul_eq_mul]

theorem basisFailureBound : BasisFailureBoundSpec := by
  classical
  intro Ω _ μ _ d D hd _ X η δ hη hm hi hs hspread
  let k := d * (D + 1)
  let subsets := (Finset.univ : Finset (Fin k)).powersetCard d
  let A (S : subsets) : Set Ω :=
    {ω | ¬ BasisGood (η / (2 * d)) (fun i : (S : Finset (Fin k)) ↦ X i ω)}
  have hA (S : subsets) : μ (A S) ≤ (d : ℝ≥0∞) * (δ : ℝ≥0∞) := by
    have hcard : Fintype.card (S : Finset (Fin k)) = d := by
      rw [Fintype.card_coe]
      exact (Finset.mem_powersetCard.mp S.property).2
    exact one_family_failure_bound μ hd hcard (fun i ↦ X i) η δ hη
      (fun i ↦ hm i) (hi.precomp Subtype.val_injective) (fun i ↦ hs i) (fun i ↦ hspread i)
  have hcover : BasisFailure X (η / (2 * d)) ⊆ ⋃ S, A S := by
    rintro ω ⟨S, hS, hbad⟩
    exact Set.mem_iUnion.mpr ⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩, hbad⟩
  calc
    _ ≤ μ (⋃ S, A S) := measure_mono hcover
    _ ≤ ∑' S, μ (A S) := measure_iUnion_le _
    _ ≤ ∑' _S : subsets, (d : ℝ≥0∞) * (δ : ℝ≥0∞) := ENNReal.tsum_le_tsum hA
    _ = _ := by
      simp only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, subsets,
        Finset.card_powersetCard, Fintype.card_fin, k, nsmul_eq_mul]
      ac_rfl

end ArithmeticShiftLaws.BasisProbability
