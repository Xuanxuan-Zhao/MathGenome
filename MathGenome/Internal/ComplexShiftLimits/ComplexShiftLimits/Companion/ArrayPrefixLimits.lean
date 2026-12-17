import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayPrefixLimits
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineWeak
import Mathlib.MeasureTheory.Measure.Prokhorov

open Set Filter MeasureTheory ProbabilityTheory TopologicalSpace
open scoped Topology ENNReal BoundedContinuousFunction

namespace ComplexShiftLimits.Companion.ArrayPrefixLimits

open OrdinaryV89 (ArithmeticSequence OneBounded prefixIndices mem_prefixIndices ProfiniteInt)
open OrdinaryV89.AffineRecords (Record Phases phaseLaw time)
open OrdinaryV89.AffineMarginalsSpec (project marginalLaw Marginal compactTime)
open OrdinaryV89.AffineWeakSpec (cutoff)
open ArrayRecords (measurableSample finiteLawProbability)
open ArrayRecordsSpec (multiplierFactors sample finiteLaw rowLaw PrefixLimits)

noncomputable section

variable {k : ℕ}

open private prefixIndices_eq from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineMarginals

open private compactTime_le cutoff_closed floorRatio_tendsto truncate_limit
  limit_positiveTime limit_null_cutoff joint_subsequence from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineWeak

theorem finiteProjection : ArrayPrefixLimitsSpec.finiteProjectionStatement := by
  intro k hk α v hv N t
  have hproject := (OrdinaryV89.AffineMarginals.continuous_project k).measurable
  unfold ArrayRecordsSpec.finiteLaw OrdinaryV89.AffineRecords.finiteLaw
  rw [Measure.map_map hproject (measurableSample α v hv N),
    Measure.map_map hproject (OrdinaryV89.AffineRecords.measurable_sample
      (multiplierFactors hk α) N)]
  rfl

theorem realTimeMarginal : ArrayPrefixLimitsSpec.realTimeMarginalStatement := by
  intro k t μ hμ
  let decode : unitInterval → ℝ := fun x => (x : ℝ) / (1 - (x : ℝ))
  have hdecode : Measurable decode := measurable_subtype_coe.div
    (measurable_const.sub measurable_subtype_coe)
  let F : Marginal k → ℝ × ProfiniteInt × Phases k := Prod.map decode id
  have hF : Measurable F := hdecode.prodMap measurable_id
  change μ.map (F ∘ project) = _
  rw [← Measure.map_map hF (OrdinaryV89.AffineMarginals.continuous_project k).measurable,
    hμ, marginalLaw, ← Measure.map_prod_map _ _ hdecode measurable_id, Measure.map_id,
    OrdinaryV89.AffineMarginals.timeLaw_map_realTime]

private theorem restrict_finiteLaw (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    {N s t : ℝ} (hN : 0 < N) (hs : 0 < s) (hst : s ≤ t) (hcut : 1 ≤ 4 * s * N) :
    (finiteLaw α v hv N t).restrict (cutoff s) =
      ((⌊4 * s * N⌋₊ : ℝ≥0∞) / (⌊4 * t * N⌋₊ : ℝ≥0∞)) • finiteLaw α v hv N s := by
  let A (r : ℝ) : Set ℕ := ↑(prefixIndices (4 * r * N))
  let B : Set ℕ := {n | (n : ℝ) ≤ 4 * s * N}
  let lift : ℕ × Phases k → Record k := fun p => sample α v hv N p.1 p.2
  have hlift : Measurable lift := measurableSample α v hv N
  have hpull : lift ⁻¹' cutoff s = B ×ˢ univ := by
    ext p
    change compactTime ((p.1 : ℝ) / (4 * N)) ≤ compactTime s ↔
      (p.1 : ℝ) ≤ 4 * s * N ∧ p.2 ∈ (univ : Set (Phases k))
    rw [compactTime_le (by positivity) hs.le, div_le_iff₀ (by positivity)]
    simp only [mem_univ, and_true]
    ring_nf
  have hprefix : B ∩ A t = A s := by
    ext n
    change ((n : ℝ) ≤ 4 * s * N ∧ n ∈ prefixIndices (4 * t * N)) ↔
      n ∈ prefixIndices (4 * s * N)
    rw [mem_prefixIndices, mem_prefixIndices]
    have hle : 4 * s * N ≤ 4 * t * N := by gcongr
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hle⟩⟩
  have hcount (r : ℝ) : (Measure.count : Measure ℕ) (A r) = ⌊4 * r * N⌋₊ := by
    change Measure.count (↑(prefixIndices (4 * r * N)) : Set ℕ) = _
    rw [Measure.count_apply_finset, prefixIndices_eq, Nat.card_Ioc, Nat.sub_zero]
  have hnz : (⌊4 * s * N⌋₊ : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (Nat.floor_pos.mpr hcut).ne'
  change (Measure.map lift ((uniformOn (A t)).prod (phaseLaw k))).restrict (cutoff s) =
    _ • Measure.map lift ((uniformOn (A s)).prod (phaseLaw k))
  rw [Measure.restrict_map hlift (cutoff_closed s).measurableSet, hpull,
    ← Measure.restrict_prod_eq_prod_univ]
  unfold uniformOn ProbabilityTheory.cond
  rw [Measure.restrict_smul, Measure.restrict_restrict (MeasurableSet.of_discrete : MeasurableSet B),
    hprefix, hcount s, hcount t]
  simp only [Measure.prod_smul_left, Measure.map_smul _ hlift.aemeasurable, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_right_comm (↑⌊4 * s * N⌋₊ : ℝ≥0∞),
    ENNReal.mul_inv_cancel hnz (by simp), one_mul]

/-- Replace an empty prefix by a point mass so that compactness applies at every index. -/
private def prefixProbability (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j)) (N t : ℝ) :
    ProbabilityMeasure (Record k) :=
  if h : 1 ≤ 4 * t * N then
    ⟨finiteLaw α v hv N t, finiteLawProbability α v hv N t h⟩
  else diracProba (sample α v hv N 1 1)

private theorem prefixProbability_coe (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j)) (N t : ℝ)
    (h : 1 ≤ 4 * t * N) :
    (prefixProbability α v hv N t : Measure (Record k)) = finiteLaw α v hv N t :=
  congrArg (fun p : ProbabilityMeasure (Record k) => (p : Measure (Record k)))
    (dite_eq_left h)

private theorem marginal_of_limit (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : ℕ → Fin k → ArithmeticSequence) (hv : ∀ l j, OneBounded (v l j))
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {t : ℝ} (ht : 0 < t)
    {ρ : ProbabilityMeasure (Record k)}
    (hρ : Tendsto (fun l => prefixProbability α (v l) (hv l) (R l) t) atTop (𝓝 ρ)) :
    (ρ : Measure (Record k)).map project = marginalLaw k t := by
  let τ : ProbabilityMeasure (Marginal k) :=
    ⟨marginalLaw k t, OrdinaryV89.AffineMarginals.marginalLaw_probability k ht⟩
  have hm := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hρ
    (OrdinaryV89.AffineMarginals.continuous_project k)
  have hmτ : Tendsto (fun l => (prefixProbability α (v l) (hv l) (R l) t).map project)
      atTop (𝓝 τ) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    refine ((OrdinaryV89.AffineMarginals.convergence (multiplierFactors hk α) t ht f).comp hR).congr' ?_
    filter_upwards [(hR.const_mul_atTop (show 0 < 4 * t by positivity)).eventually_ge_atTop 1]
      with l hl
    change _ = ∫ x, f x ∂Measure.map project
      (prefixProbability α (v l) (hv l) (R l) t : Measure (Record k))
    rw [prefixProbability_coe _ _ _ _ _ hl]
    exact congrArg (fun μ : Measure (Marginal k) => ∫ x, f x ∂μ)
      (finiteProjection hk α (v l) (hv l) (R l) t).symm
  exact congrArg (fun p : ProbabilityMeasure (Marginal k) => (p : Measure (Marginal k)))
    (tendsto_nhds_unique hm hmτ)

theorem extraction : ArrayPrefixLimitsSpec.extractionStatement := by
  intro k hk α v hv N hpos hN
  let P (l : ℕ) (t : ℝ) := prefixProbability α (v l) (hv l) (N l) t
  let Q (l m : ℕ) := P l ((m : ℝ) + 1)
  let : MetrizableSpace (ProbabilityMeasure (Record k)) := by
    let : MetricSpace (Record k) := metrizableSpaceMetric _
    exact (OrdinaryV89.ApLimits.compactMetrizable (Record k)).2
  obtain ⟨L, φ, hφ, hL⟩ := joint_subsequence Q
  have hInteger (m : ℕ) : Tendsto (fun l => P (φ l) ((m : ℝ) + 1)) atTop (𝓝 (L m)) :=
    hL m
  let R (l : ℕ) : ℝ := N (φ l)
  have hR : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.comp (hN.comp hφ.tendsto_atTop)
  have hlarge (t : ℝ) (ht : 0 < t) : ∀ᶠ l in atTop, 1 ≤ 4 * t * R l :=
    (hR.const_mul_atTop (show 0 < 4 * t by positivity)).eventually_ge_atTop 1
  have hrow (t : ℝ) (ht : 0 < t) : ∀ᶠ l in atTop,
      (P (φ l) t : Measure (Record k)) = rowLaw α v hv N (φ l) t := by
    filter_upwards [hlarge t ht] with l hl
    change (prefixProbability α (v (φ l)) (hv (φ l)) (R l) t : Measure (Record k)) = _
    rw [prefixProbability_coe _ _ _ _ _ hl]
    rfl
  have hMarginal {t : ℝ} (ht : 0 < t) {ρ : ProbabilityMeasure (Record k)}
      (hρ : Tendsto (fun l => P (φ l) t) atTop (𝓝 ρ)) :
      (ρ : Measure (Record k)).map project = marginalLaw k t :=
    marginal_of_limit hk α (v ∘ φ) (fun l j => hv (φ l) j) hR ht hρ
  have hRestrict (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) : ∀ᶠ l in atTop,
      (P (φ l) t : Measure (Record k)).restrict (cutoff s) =
        ((⌊4 * s * R l⌋₊ : ℝ≥0∞) / (⌊4 * t * R l⌋₊ : ℝ≥0∞)) •
          (P (φ l) s : Measure (Record k)) := by
    filter_upwards [hrow s hs, hrow t (hs.trans_le hst), hlarge s hs] with l hsl htl hl
    rw [hsl, htl]
    exact restrict_finiteLaw α (v (φ l)) (hv (φ l)) (Nat.cast_pos.mpr (hpos (φ l))) hs hst hl
  have hTruncate {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
      {ρ : ProbabilityMeasure (Record k)} (hρ : Tendsto (fun l => P (φ l) t) atTop (𝓝 ρ)) :
      ∃ σ : ProbabilityMeasure (Record k), Tendsto (fun l => P (φ l) s) atTop (𝓝 σ) ∧
        (ρ : Measure (Record k)).restrict (cutoff s) =
          ENNReal.ofReal (s / t) • (σ : Measure (Record k)) := by
    have ht := hs.trans_le hst
    exact truncate_limit (cutoff_closed s) (limit_null_cutoff ht (hMarginal ht hρ) s) hρ
      ((floorRatio_tendsto hs ht).comp hR)
      (ENNReal.ofReal_pos.mpr (div_pos hs ht)).ne' ENNReal.ofReal_ne_top (hRestrict s t hs hst)
  -- Each positive real scale fits inside an integer scale already on the same subsequence.
  have hReal (s : ℝ) (hs : 0 < s) :
      ∃ σ : ProbabilityMeasure (Record k), Tendsto (fun l => P (φ l) s) atTop (𝓝 σ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt s
    have hst : s ≤ (m : ℝ) + 1 := by linarith
    obtain ⟨σ, hσ, _⟩ := hTruncate hs hst (hInteger m)
    exact ⟨σ, hσ⟩
  let M (t : ℝ) := if ht : 0 < t then (hReal t ht).choose else L 0
  have hM (t : ℝ) (ht : 0 < t) : Tendsto (fun l => P (φ l) t) atTop (𝓝 (M t)) := by
    simpa only [M, dite_eq_left ht] using (hReal t ht).choose_spec
  have hMm (t : ℝ) (ht : 0 < t) := hMarginal ht (hM t ht)
  have hConsistent (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      (M t : Measure (Record k)).restrict (cutoff s) =
        ENNReal.ofReal (s / t) • (M s : Measure (Record k)) := by
    obtain ⟨σ, hσ, hres⟩ := hTruncate hs hst (hM t (hs.trans_le hst))
    rwa [tendsto_nhds_unique hσ (hM s hs)] at hres
  have hTests (t : ℝ) (ht : 0 < t) (f : Record k →ᵇ ℝ) :
      Tendsto (fun l => ∫ y, f y ∂rowLaw α v hv N (φ l) t) atTop
        (𝓝 (∫ y, f y ∂(M t : Measure (Record k)))) := by
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hM t ht) f).congr' ?_
    filter_upwards [hrow t ht] with l hl
    rw [hl]
  refine ⟨φ, M, hφ, ⟨hTests, hMm, ?_, ?_, hConsistent, ?_⟩⟩
  · exact fun t ht => limit_positiveTime ht (hMm t ht)
  · exact fun t ht s => limit_null_cutoff ht (hMm t ht) s
  · intro s t hs hst f
    change Tendsto (fun l => ∫ y in cutoff s, f y ∂rowLaw α v hv N (φ l) t) atTop _
    rw [hConsistent s t hs hst, integral_smul_measure, smul_eq_mul]
    have hratio := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
      ((floorRatio_tendsto hs (hs.trans_le hst)).comp hR)
    refine (hratio.mul (hTests s hs f)).congr' ?_
    filter_upwards [hlarge s hs] with l hl
    unfold ArrayRecordsSpec.rowLaw
    rw [restrict_finiteLaw α (v (φ l)) (hv (φ l)) (Nat.cast_pos.mpr (hpos (φ l))) hs hst hl,
      integral_smul_measure, smul_eq_mul]
    rfl

end

end ComplexShiftLimits.Companion.ArrayPrefixLimits
