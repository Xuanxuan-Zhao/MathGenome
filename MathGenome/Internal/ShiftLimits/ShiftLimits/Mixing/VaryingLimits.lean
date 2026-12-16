import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.VaryingLimits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineWeak
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology BoundedContinuousFunction ENNReal

namespace ShiftLimits.Mixing.VaryingLimits

open OrdinaryV89.AffineRecords OrdinaryV89.AffineMarginalsSpec
open OrdinaryV89.AffineWeakSpec (cutoff)

open private cutoff_closed finiteLaw_restrict floorRatio_tendsto truncate_limit
  limit_positiveTime limit_null_cutoff prefixProbability joint_subsequence
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineWeak

noncomputable section

variable {k : ℕ}

/-- The sampling endpoint and the independent phases determine the projected
law. The row's arithmetic functions only affect the omitted readings. -/
private theorem projected_law_eq (v w : Factors k) (N t : ℝ) :
    (finiteLaw v N t).map project = (finiteLaw w N t).map project := by
  have hp := (OrdinaryV89.AffineMarginals.continuous_project k).measurable
  unfold finiteLaw
  rw [Measure.map_map hp (measurable_sample v N),
    Measure.map_map hp (measurable_sample w N)]
  rfl

private theorem marginal_of_varying_limit (v : ℕ → Factors k) {t : ℝ} (ht : 0 < t)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {P : ℕ → ProbabilityMeasure (Record k)}
    (hfinite : ∀ᶠ l in atTop, (P l : Measure (Record k)) = finiteLaw (v l) (R l) t)
    {ρ : ProbabilityMeasure (Record k)} (hρ : Tendsto P atTop (𝓝 ρ)) :
    (ρ : Measure (Record k)).map project = marginalLaw k t := by
  have hp := OrdinaryV89.AffineMarginals.continuous_project k
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P ρ hρ hp
  let τ : ProbabilityMeasure (Marginal k) :=
    ⟨marginalLaw k t, OrdinaryV89.AffineMarginals.marginalLaw_probability k ht⟩
  have htarget : Tendsto (fun l => (P l).map project) atTop (𝓝 τ) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    refine ((OrdinaryV89.AffineMarginals.convergence (v 0) t ht f).comp hR).congr' ?_
    filter_upwards [hfinite] with l hl
    change (∫ x, f x ∂((finiteLaw (v 0) (R l) t).map project)) =
      ∫ x, f x ∂(Measure.map project (P l : Measure (Record k)))
    rw [hl, projected_law_eq (v l) (v 0)]
  exact congrArg (fun p : ProbabilityMeasure (Marginal k) => (p : Measure (Marginal k)))
    (tendsto_nhds_unique hmap htarget)

theorem weakLimits : VaryingLimitsSpec.weakLimitsStatement := by
  intro k v N hpos hN
  let P (l : ℕ) (t : ℝ) := prefixProbability (v l) (N l : ℝ) t
  have : MetrizableSpace (ProbabilityMeasure (Record k)) := by
    let : MetricSpace (Record k) := metrizableSpaceMetric _
    exact (OrdinaryV89.ApLimits.compactMetrizable (Record k)).2
  -- Treat all positive integer cutoffs as coordinates of a compact product.
  obtain ⟨L, φ, hφ, hL⟩ := joint_subsequence (fun l m => P l ((m : ℝ) + 1))
  let R (l : ℕ) : ℝ := N (φ l)
  let w : ℕ → Factors k := v ∘ φ
  have hR : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hN.comp hφ.tendsto_atTop)
  have hnonempty (t : ℝ) (ht : 0 < t) : ∀ᶠ l in atTop, 1 ≤ 4 * t * R l :=
    (hR.const_mul_atTop (by positivity : 0 < 4 * t)).eventually_ge_atTop 1
  have hfinite (t : ℝ) (ht : 0 < t) :
      ∀ᶠ l in atTop, (P (φ l) t : Measure (Record k)) = finiteLaw (w l) (R l) t := by
    filter_upwards [hnonempty t ht] with l hl
    change (prefixProbability (w l) (R l) t : Measure (Record k)) = _
    simp [prefixProbability, ht, hl]
  have hmargin (t : ℝ) (ht : 0 < t) {ρ : ProbabilityMeasure (Record k)}
      (hρ : Tendsto (fun l => P (φ l) t) atTop (𝓝 ρ)) :
      (ρ : Measure (Record k)).map project = marginalLaw k t :=
    marginal_of_varying_limit w ht hR (hfinite t ht) hρ
  have htruncate (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) {ρ : ProbabilityMeasure (Record k)}
      (hρ : Tendsto (fun l => P (φ l) t) atTop (𝓝 ρ)) :
      ∃ σ : ProbabilityMeasure (Record k), Tendsto (fun l => P (φ l) s) atTop (𝓝 σ) ∧
        (ρ : Measure (Record k)).restrict (cutoff s) =
          ENNReal.ofReal (s / t) • (σ : Measure (Record k)) := by
    have ht := hs.trans_le hst
    apply truncate_limit (cutoff_closed s) (limit_null_cutoff ht (hmargin t ht hρ) s) hρ
      ((floorRatio_tendsto hs ht).comp hR)
      (ENNReal.ofReal_pos.mpr (div_pos hs ht)).ne' ENNReal.ofReal_ne_top
    filter_upwards [hfinite s hs, hfinite t ht, hnonempty s hs] with l hsl htl hl
    rw [hsl, htl]
    exact finiteLaw_restrict (w l) (Nat.cast_pos.mpr (hpos (φ l))) hs hst hl
  -- A positive real cutoff can be read by truncating any larger integer prefix.
  have hreal (s : ℝ) (hs : 0 < s) :
      ∃ σ : ProbabilityMeasure (Record k), Tendsto (fun l => P (φ l) s) atTop (𝓝 σ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt s
    have hst : s ≤ (m : ℝ) + 1 := by linarith
    obtain ⟨σ, hσ, _⟩ := htruncate s _ hs hst (hL m)
    exact ⟨σ, hσ⟩
  let M (t : ℝ) := if ht : 0 < t then (hreal t ht).choose else L 0
  have hM (t : ℝ) (ht : 0 < t) : Tendsto (fun l => P (φ l) t) atTop (𝓝 (M t)) := by
    simpa only [M, dite_eq_left ht] using (hreal t ht).choose_spec
  have hMmargin (t : ℝ) (ht : 0 < t) :
      (M t : Measure (Record k)).map project = marginalLaw k t :=
    hmargin t ht (hM t ht)
  have hconsistency (s t : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      (M t : Measure (Record k)).restrict (cutoff s) =
        ENNReal.ofReal (s / t) • (M s : Measure (Record k)) := by
    obtain ⟨σ, hσ, hres⟩ := htruncate s t hs hst (hM t (hs.trans_le hst))
    rwa [tendsto_nhds_unique hσ (hM s hs)] at hres
  have htests (t : ℝ) (ht : 0 < t) (f : Record k →ᵇ ℝ) :
      Tendsto (fun l => ∫ y, f y ∂finiteLaw (w l) (R l) t) atTop
        (𝓝 (∫ y, f y ∂(M t : Measure (Record k)))) := by
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hM t ht) f).congr' ?_
    filter_upwards [hfinite t ht] with l hl
    rw [hl]
  refine ⟨φ, M, hφ, ?_⟩
  refine ⟨htests, hMmargin, ?_, ?_, hconsistency, ?_⟩
  · intro t ht
    exact limit_positiveTime ht (hMmargin t ht)
  · intro t ht
    exact limit_null_cutoff ht (hMmargin t ht)
  · intro s t hs hst f
    change Tendsto (fun l => ∫ y in cutoff s, f y ∂finiteLaw (w l) (R l) t) atTop _
    rw [hconsistency s t hs hst, integral_smul_measure, smul_eq_mul]
    have hratio := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp
      ((floorRatio_tendsto hs (hs.trans_le hst)).comp hR)
    refine (hratio.mul (htests s hs f)).congr' ?_
    filter_upwards [hnonempty s hs] with l hl
    rw [finiteLaw_restrict (w l) (Nat.cast_pos.mpr (hpos (φ l))) hs hst hl,
      integral_smul_measure, smul_eq_mul]
    rfl

end

end ShiftLimits.Mixing.VaryingLimits
