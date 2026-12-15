import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineWeak
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMarginals
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApLimits
import Batteries.Tactic.OpenPrivate

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal BoundedContinuousFunction

namespace OrdinaryV89.AffineWeak

open AffineRecords AffineMarginalsSpec

noncomputable section

abbrev cutoff := @AffineWeakSpec.cutoff

variable {k : ℕ}

private theorem compactTime_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    compactTime a ≤ compactTime b ↔ a ≤ b := by
  change (Real.toNNReal a : ℝ) / (1 + Real.toNNReal a) ≤
    (Real.toNNReal b : ℝ) / (1 + Real.toNNReal b) ↔ _
  rw [Real.coe_toNNReal a ha, Real.coe_toNNReal b hb,
    div_le_div_iff₀ (by positivity) (by positivity)]
  constructor <;> intro h <;> linarith

theorem mem_cutoff_iff : AffineWeakSpec.cutoffTimeStatement := by
  intro k t ht y hy
  have hy' : (y.1 : ℝ) < 1 := hy.2
  change (y.1 : ℝ) ≤ (Real.toNNReal t : ℝ) / (1 + Real.toNNReal t) ↔
    (y.1 : ℝ) / (1 - (y.1 : ℝ)) ≤ t
  rw [Real.coe_toNNReal t ht.le, le_div_iff₀ (by positivity),
    div_le_iff₀ (sub_pos.mpr hy')]
  constructor <;> intro h <;> linarith

private theorem cutoff_closed (s : ℝ) : IsClosed (cutoff (k := k) s) :=
  isClosed_le continuous_fst continuous_const

private theorem cutoff_frontier_subset (s : ℝ) :
    frontier (cutoff (k := k) s) ⊆ Prod.fst ⁻¹' {compactTime s} :=
  (continuous_fst.frontier_preimage_subset (Iic (compactTime s))).trans
    (preimage_mono (frontier_Iic_subset _))

open private prefixIndices_eq from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMarginals

/-- Keeping the smaller prefix changes only the counting measure and the normalization. -/
private theorem finiteLaw_restrict (v : Factors k) {N s t : ℝ} (hN : 0 < N)
    (hs : 0 < s) (hst : s ≤ t) (hn : 1 ≤ 4 * s * N) :
    (finiteLaw v N t).restrict (cutoff s) =
      ((⌊4 * s * N⌋₊ : ℝ≥0∞) / (⌊4 * t * N⌋₊ : ℝ≥0∞)) • finiteLaw v N s := by
  let A (r : ℝ) : Set ℕ := ↑(prefixIndices (4 * r * N))
  let f := fun p : ℕ × Phases k => sample v N p.1 p.2
  have hf : Measurable f := measurable_sample v N
  let B : Set ℕ := {n | (n : ℝ) ≤ 4 * s * N}
  have hpre : f ⁻¹' cutoff s = B ×ˢ univ := by
    ext p
    change compactTime ((p.1 : ℝ) / (4 * N)) ≤ compactTime s ↔
      (p.1 : ℝ) ≤ 4 * s * N ∧ p.2 ∈ (univ : Set (Phases k))
    rw [compactTime_le (by positivity) hs.le, div_le_iff₀ (by positivity)]
    simp only [mem_univ, and_true]
    ring_nf
  have hAB : B ∩ A t = A s := by
    ext n
    change ((n : ℝ) ≤ 4 * s * N ∧ n ∈ prefixIndices (4 * t * N)) ↔
      n ∈ prefixIndices (4 * s * N)
    rw [mem_prefixIndices, mem_prefixIndices]
    have hst' : 4 * s * N ≤ 4 * t * N := by gcongr
    constructor
    · rintro ⟨hn, hp, _⟩
      exact ⟨hp, hn⟩
    · rintro ⟨hp, hn⟩
      exact ⟨hn, hp, hn.trans hst'⟩
  have hcount (r : ℝ) : (Measure.count : Measure ℕ) (A r) = ⌊4 * r * N⌋₊ := by
    change Measure.count (↑(prefixIndices (4 * r * N)) : Set ℕ) = _
    rw [Measure.count_apply_finset, prefixIndices_eq, Nat.card_Ioc, Nat.sub_zero]
  have hne : (⌊4 * s * N⌋₊ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.floor_pos.mpr hn).ne'
  change (Measure.map f ((uniformOn (A t)).prod (phaseLaw k))).restrict (cutoff s) =
    _ • Measure.map f ((uniformOn (A s)).prod (phaseLaw k))
  rw [Measure.restrict_map hf (cutoff_closed s).measurableSet, hpre, ← Measure.restrict_prod_eq_prod_univ]
  unfold uniformOn ProbabilityTheory.cond
  rw [Measure.restrict_smul, Measure.restrict_restrict (MeasurableSet.of_discrete : MeasurableSet B), hAB,
    hcount s, hcount t]
  simp only [Measure.prod_smul_left, Measure.map_smul _ hf.aemeasurable, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_right_comm (↑⌊4 * s * N⌋₊ : ℝ≥0∞),
    ENNReal.mul_inv_cancel hne (by simp), one_mul]

private theorem floorRatio_tendsto {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun N : ℝ => (⌊4 * s * N⌋₊ : ℝ≥0∞) / (⌊4 * t * N⌋₊ : ℝ≥0∞))
      atTop (𝓝 (ENNReal.ofReal (s / t))) := by
  have hs4 : 0 < 4 * s := by positivity
  have ht4 : 0 < 4 * t := by positivity
  have h := (tendsto_nat_floor_mul_div_atTop hs4.le).div
    (tendsto_nat_floor_mul_div_atTop ht4.le) ht4.ne'
  have he : 4 * s / (4 * t) = s / t := by field_simp
  rw [he] at h
  refine (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).congr' ?_
  filter_upwards [eventually_ge_atTop (1 / (4 * t : ℝ))] with N hN
  have hN' : 0 < N := (by positivity : 0 < 1 / (4 * t : ℝ)).trans_le hN
  have hf : 0 < ⌊4 * t * N⌋₊ := Nat.floor_pos.mpr
    ((div_le_iff₀ ht4).mp hN |>.trans_eq (mul_comm N (4 * t)))
  dsimp
  rw [div_div_div_cancel_right₀ hN'.ne', ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr hf)]
  simp

/-- Restrict a weakly convergent sequence to a closed continuity set, then normalize. -/
private theorem truncate_limit {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ ν : ℕ → ProbabilityMeasure X}
    {ρ : ProbabilityMeasure X} {C : Set X} (hC : IsClosed C)
    (hnull : (ρ : Measure X) (frontier C) = 0)
    (hμ : Tendsto μ atTop (𝓝 ρ)) {a : ℕ → ℝ≥0∞} {c : ℝ≥0∞}
    (ha : Tendsto a atTop (𝓝 c)) (hc₀ : c ≠ 0) (hctop : c ≠ ∞)
    (hrestrict : ∀ᶠ n in atTop, (μ n : Measure X).restrict C = a n • (ν n : Measure X)) :
    ∃ σ : ProbabilityMeasure X, Tendsto ν atTop (𝓝 σ) ∧
      (ρ : Measure X).restrict C = c • (σ : Measure X) := by
  have hmass : (ρ : Measure X) C = c := by
    apply tendsto_nhds_unique (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hnull)
    refine ha.congr' ?_
    filter_upwards [hrestrict] with n hn
    have he := congrArg (fun m : Measure X => m univ) hn
    simpa [Measure.restrict_apply] using he.symm
  let σ : ProbabilityMeasure X :=
    ⟨c⁻¹ • (ρ : Measure X).restrict C,
      ⟨by simp [Measure.restrict_apply, hmass, ENNReal.inv_mul_cancel hc₀ hctop]⟩⟩
  have hσ : (ρ : Measure X).restrict C = c • (σ : Measure X) := by
    change _ = c • (c⁻¹ • _)
    rw [smul_smul, ENNReal.mul_inv_cancel hc₀ hctop, one_smul]
  refine ⟨σ, ?_, hσ⟩
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  apply le_liminf_measure_open_of_forall_tendsto_measure
  intro E hE hEnull
  -- Inside the closed cutoff, the frontier of the test event is null for the
  -- restricted law. The rest of the intersection frontier lies on the cutoff boundary.
  have hnull' : (ρ : Measure X) (frontier (E ∩ C)) = 0 := by
    apply measure_mono_null (frontier_inter_subset E C)
    rw [hC.closure_eq]
    have h₁ : (ρ : Measure X) (frontier E ∩ C) = 0 := by
      rw [← Measure.restrict_apply isClosed_frontier.measurableSet, hσ,
        Measure.smul_apply, smul_eq_mul, hEnull, mul_zero]
    exact measure_union_null h₁ (measure_mono_null inter_subset_right hnull)
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hμ hnull'
  have hgoal : (ρ : Measure X) (E ∩ C) / c = (σ : Measure X) E := by
    rw [← Measure.restrict_apply hE, hσ, Measure.smul_apply, smul_eq_mul, mul_comm,
      ENNReal.mul_div_cancel_right hc₀ hctop]
  rw [← hgoal]
  refine (ENNReal.Tendsto.div h (Or.inr hc₀) ha (Or.inl hctop)).congr' ?_
  have hclosed : IsClosed ({0, ∞} : Set ℝ≥0∞) := by
    rw [insert_eq]
    exact isClosed_singleton.union isClosed_singleton
  have hah : ∀ᶠ n in atTop, a n ∉ ({0, ∞} : Set ℝ≥0∞) :=
    ha.eventually (hclosed.isOpen_compl.mem_nhds
      (show c ∉ ({0, ∞} : Set ℝ≥0∞) by simp [hc₀, hctop]))
  filter_upwards [hrestrict, hah] with n hn han
  have hn₀ : a n ≠ 0 := fun h => han (mem_insert_iff.mpr (Or.inl h))
  have hntop : a n ≠ ∞ := fun h => han (mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h)))
  rw [← Measure.restrict_apply hE, hn, Measure.smul_apply, smul_eq_mul,
    mul_comm, ENNReal.mul_div_cancel_right hn₀ hntop]

private theorem marginal_of_limit (v : Factors k) {t : ℝ} (ht : 0 < t)
    {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {μ : ℕ → ProbabilityMeasure (Record k)}
    (hμ : ∀ᶠ l in atTop, (μ l : Measure (Record k)) = finiteLaw v (N l) t)
    {ρ : ProbabilityMeasure (Record k)} (hρ : Tendsto μ atTop (𝓝 ρ)) :
    (ρ : Measure (Record k)).map project = marginalLaw k t := by
  have hp := AffineMarginals.continuous_project k
  have ha := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous μ ρ hρ hp
  let τ : ProbabilityMeasure (Marginal k) :=
    ⟨marginalLaw k t, AffineMarginals.marginalLaw_probability k ht⟩
  have hb : Tendsto (fun l => (μ l).map project) atTop (𝓝 τ) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    refine ((AffineMarginals.convergence v t ht f).comp hN).congr' ?_
    filter_upwards [hμ] with l hl
    change (∫ x, f x ∂((finiteLaw v (N l) t).map project)) =
      ∫ x, f x ∂Measure.map project (μ l : Measure (Record k))
    rw [hl]
  exact congrArg (fun p : ProbabilityMeasure (Marginal k) => (p : Measure (Marginal k)))
    (tendsto_nhds_unique ha hb)

private theorem timeProjection_of_marginal {ρ : Measure (Record k)} {t : ℝ}
    (h : ρ.map project = marginalLaw k t) : ρ.map Prod.fst = timeLaw t := by
  have hp := (AffineMarginals.continuous_project k).measurable
  rw [← show Prod.fst ∘ (project (k := k)) = Prod.fst from rfl,
    ← Measure.map_map measurable_fst hp, h, marginalLaw, Measure.map_fst_prod,
    measure_univ, one_smul]

private theorem limit_time_fiber_null {ρ : Measure (Record k)} {t : ℝ}
    (ht : 0 < t) (h : ρ.map project = marginalLaw k t) (x : unitInterval) :
    ρ (Prod.fst ⁻¹' {x}) = 0 := by
  rw [← Measure.map_apply measurable_fst (measurableSet_singleton x),
    timeProjection_of_marginal h]
  exact AffineMarginals.timeAtomless t ht x

private theorem limit_positiveTime {ρ : Measure (Record k)} {t : ℝ}
    (ht : 0 < t) (h : ρ.map project = marginalLaw k t) :
    ∀ᵐ y ∂ρ, y ∈ positiveTime := by
  rw [ae_iff]
  have he : {y : Record k | y ∉ positiveTime} ⊆
      Prod.fst ⁻¹' ({0} : Set unitInterval) ∪ Prod.fst ⁻¹' ({1} : Set unitInterval) := by
    intro y hy
    change ¬ (0 < (y.1 : ℝ) ∧ (y.1 : ℝ) < 1) at hy
    simp only [not_and_or, not_lt] at hy
    change y.1 = 0 ∨ y.1 = 1
    rcases hy with h₀ | h₁
    · exact Or.inl (Subtype.ext (le_antisymm h₀ y.1.property.1))
    · exact Or.inr (Subtype.ext (le_antisymm y.1.property.2 h₁))
  exact measure_mono_null he (measure_union_null
    (limit_time_fiber_null ht h 0) (limit_time_fiber_null ht h 1))

theorem positiveRecord_law : AffineWeakSpec.positiveRecordStatement := by
  intro k t ht ρ hρ
  let ν : Measure (PositiveRecord k) := (ρ : Measure (Record k)).comap Subtype.val
  have hν : ν.map Subtype.val = (ρ : Measure (Record k)) := by
    dsimp only [ν]
    rw [map_comap_subtype_coe positiveTime_measurable,
      Measure.restrict_eq_self_of_ae_mem (limit_positiveTime ht hρ)]
  let μ : ProbabilityMeasure (PositiveRecord k) :=
    ⟨ν, by
      apply (Measure.isProbabilityMeasure_map_iff
        (μ := ν) measurable_subtype_coe.aemeasurable).mp
      rw [hν]
      infer_instance⟩
  refine ⟨μ, hν, ?_⟩
  let g : unitInterval → ℝ := fun x => (x : ℝ) / (1 - (x : ℝ))
  have hg : Measurable g := measurable_subtype_coe.div
    (measurable_const.sub measurable_subtype_coe)
  let f : Marginal k → ℝ × ProfiniteInt × Phases k := Prod.map g id
  have hf : Measurable f := hg.prodMap measurable_id
  change ν.map ((f ∘ project) ∘ Subtype.val) = _
  rw [← Measure.map_map (hf.comp (AffineMarginals.continuous_project k).measurable)
    measurable_subtype_coe, hν,
    ← Measure.map_map hf (AffineMarginals.continuous_project k).measurable,
    hρ, marginalLaw, ← Measure.map_prod_map _ _ hg measurable_id, Measure.map_id,
    AffineMarginals.timeLaw_map_realTime]

private theorem limit_null_cutoff {ρ : Measure (Record k)} {t : ℝ}
    (ht : 0 < t) (h : ρ.map project = marginalLaw k t) (s : ℝ) :
    ρ (frontier (cutoff s)) = 0 :=
  measure_mono_null (cutoff_frontier_subset s) (limit_time_fiber_null ht h _)

/-- Extend the finite prefix laws as probabilities at indices with empty prefixes.
All limits at positive cutoffs use only the eventual nonempty prefixes. -/
private def prefixProbability (v : Factors k) (N t : ℝ) : ProbabilityMeasure (Record k) :=
  if h : 0 < t ∧ 1 ≤ 4 * t * N then
    ⟨finiteLaw v N t, finiteLaw_probability v N t h.1 h.2⟩
  else diracProba (sample v N 1 1)

private theorem prefixProbability_eventually (v : Factors k) {N : ℕ → ℝ}
    (hN : Tendsto N atTop atTop) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ l in atTop, (prefixProbability v (N l) t : Measure (Record k)) = finiteLaw v (N l) t := by
  filter_upwards [(hN.const_mul_atTop (show 0 < 4 * t by positivity)).eventually_ge_atTop 1]
    with l hl
  simp [prefixProbability, ht, hl]

private theorem joint_subsequence {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MetrizableSpace Y] (Q : ℕ → ℕ → Y) :
    ∃ (L : ℕ → Y) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ m, Tendsto (fun l => Q (φ l) m) atTop (𝓝 (L m)) := by
  obtain ⟨L, φ, hφ, hL⟩ := SeqCompactSpace.tendsto_subseq Q
  exact ⟨L, φ, hφ, tendsto_pi_nhds.mp hL⟩

theorem weakLimits : AffineWeakSpec.weakLimitsStatement := by
  intro k v N hpos hN
  let P (l : ℕ) (t : ℝ) := prefixProbability v (N l : ℝ) t
  let Q (l : ℕ) (m : ℕ) := P l ((m : ℝ) + 1)
  have : MetrizableSpace (ProbabilityMeasure (Record k)) := by
    let : MetricSpace (Record k) := metrizableSpaceMetric _
    exact (OrdinaryV89.ApLimits.compactMetrizable (Record k)).2
  obtain ⟨L, φ, hφ, hL⟩ := joint_subsequence Q
  let R (l : ℕ) : ℝ := N (φ l)
  have hR : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hN.comp hφ.tendsto_atTop)
  have hPR (t : ℝ) (ht : 0 < t) :
      ∀ᶠ l in atTop, (P (φ l) t : Measure (Record k)) = finiteLaw v (R l) t :=
    prefixProbability_eventually v hR ht
  have hL' (m : ℕ) : Tendsto (fun l => P (φ l) ((m : ℝ) + 1)) atTop (𝓝 (L m)) :=
    hL m
  have hLmargin (m : ℕ) :
      (L m : Measure (Record k)).map project = marginalLaw k ((m : ℝ) + 1) :=
    marginal_of_limit v (by positivity) hR (hPR _ (by positivity)) (hL' m)
  have hrestrict (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      ∀ᶠ l in atTop, (P (φ l) t : Measure (Record k)).restrict (cutoff s) =
        ((⌊4 * s * R l⌋₊ : ℝ≥0∞) / (⌊4 * t * R l⌋₊ : ℝ≥0∞)) •
          (P (φ l) s : Measure (Record k)) := by
    filter_upwards [hPR s hs, hPR t (hs.trans_le hst),
      (hR.const_mul_atTop (show 0 < 4 * s by positivity)).eventually_ge_atTop 1]
      with l hsl htl hl
    rw [hsl, htl]
    exact finiteLaw_restrict v (Nat.cast_pos.mpr (hpos (φ l))) hs hst hl
  have htruncate (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) {ρ : ProbabilityMeasure (Record k)}
      (hρ : Tendsto (fun l => P (φ l) t) atTop (𝓝 ρ))
      (hnull : (ρ : Measure (Record k)) (frontier (cutoff s)) = 0) :
      ∃ σ : ProbabilityMeasure (Record k), Tendsto (fun l => P (φ l) s) atTop (𝓝 σ) ∧
        (ρ : Measure (Record k)).restrict (cutoff s) =
          ENNReal.ofReal (s / t) • (σ : Measure (Record k)) :=
    truncate_limit (cutoff_closed s) hnull hρ
      ((floorRatio_tendsto hs (hs.trans_le hst)).comp hR)
      (ENNReal.ofReal_pos.mpr (div_pos hs (hs.trans_le hst))).ne' ENNReal.ofReal_ne_top
      (hrestrict s t hs hst)
  -- Each real cutoff is obtained from an integer cutoff along the chosen subsequence.
  have hreal (s : ℝ) (hs : 0 < s) :
      ∃ σ : ProbabilityMeasure (Record k), Tendsto (fun l => P (φ l) s) atTop (𝓝 σ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt s
    have hst : s ≤ (m : ℝ) + 1 := by linarith
    obtain ⟨σ, hσ, _⟩ := htruncate s _ hs hst (hL' m)
      (limit_null_cutoff (by positivity) (hLmargin m) s)
    exact ⟨σ, hσ⟩
  let M (t : ℝ) := if ht : 0 < t then (hreal t ht).choose else L 0
  have hM (t : ℝ) (ht : 0 < t) : Tendsto (fun l => P (φ l) t) atTop (𝓝 (M t)) := by
    simpa only [M, dite_eq_left ht] using (hreal t ht).choose_spec
  have hMmargin (t : ℝ) (ht : 0 < t) :
      (M t : Measure (Record k)).map project = marginalLaw k t :=
    marginal_of_limit v ht hR (hPR t ht) (hM t ht)
  have hconsistency (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      (M t : Measure (Record k)).restrict (cutoff s) =
        ENNReal.ofReal (s / t) • (M s : Measure (Record k)) := by
    have ht := hs.trans_le hst
    obtain ⟨σ, hσ, hres⟩ := htruncate s t hs hst (hM t ht)
      (limit_null_cutoff ht (hMmargin t ht) s)
    rwa [tendsto_nhds_unique hσ (hM s hs)] at hres
  have htests (t : ℝ) (ht : 0 < t) (f : Record k →ᵇ ℝ) :
      Tendsto (fun l => ∫ y, f y ∂finiteLaw v (R l) t) atTop
        (𝓝 (∫ y, f y ∂(M t : Measure (Record k)))) := by
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hM t ht) f).congr' ?_
    filter_upwards [hPR t ht] with l hl
    rw [hl]
  refine ⟨φ, M, hφ, ?_, hconsistency, ?_⟩
  · intro t ht
    exact ⟨htests t ht, hMmargin t ht, limit_positiveTime ht (hMmargin t ht),
      limit_null_cutoff ht (hMmargin t ht)⟩
  · intro s t hs hst f
    change Tendsto (fun l => ∫ y in cutoff s, f y ∂finiteLaw v (R l) t) atTop _
    rw [hconsistency s t hs hst, integral_smul_measure, smul_eq_mul]
    have ht := hs.trans_le hst
    have hratio := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
      ((floorRatio_tendsto hs ht).comp hR)
    refine (hratio.mul (htests s hs f)).congr' ?_
    filter_upwards [(hR.const_mul_atTop (show 0 < 4 * s by positivity)).eventually_ge_atTop 1]
      with l hl
    rw [finiteLaw_restrict v (Nat.cast_pos.mpr (hpos (φ l))) hs hst hl,
      integral_smul_measure, smul_eq_mul]
    rfl

end

end OrdinaryV89.AffineWeak
