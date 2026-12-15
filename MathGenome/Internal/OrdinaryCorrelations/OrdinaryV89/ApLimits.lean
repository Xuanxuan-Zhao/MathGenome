import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ApLimits
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.ApPartitions
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology ENNReal BigOperators
open Specs.OrdinaryV89.ApPartitions Specs.OrdinaryV89.ApLimits

namespace OrdinaryV89.ApLimits

universe u

noncomputable section

variable {K : Type u} [MetricSpace K] [MeasurableSpace K] [BorelSpace K] [CompactSpace K]

theorem continuousTests_iff_tendsto {μ : ℕ → ProbabilityMeasure K} {ρ : ProbabilityMeasure K} :
    ContinuousTests μ ρ ↔ Tendsto μ atTop (𝓝 ρ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  constructor
  · intro h f
    exact h f f.continuous
  · intro h f hf
    exact h (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

/-- On a compact space, real continuous tests also control complex continuous tests. -/
theorem ContinuousTests.integral_rclike {μ : ℕ → ProbabilityMeasure K}
    {ρ : ProbabilityMeasure K} (h : ContinuousTests μ ρ) (𝕜 : Type*) [RCLike 𝕜]
    (f : K → 𝕜) (hf : Continuous f) :
    Tendsto (fun n => ∫ x, f x ∂(μ n : Measure K)) atTop (𝓝 (∫ x, f x ∂(ρ : Measure K))) :=
  (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto 𝕜).mp
    (continuousTests_iff_tendsto.mp h) (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

theorem continuousIntegralUnique : continuousIntegralUniqueType.{u} := by
  intro K _ _ _ _ μ ρ h
  have ht : ContinuousTests (fun _ => μ) ρ := fun f hf => by
    rw [← h f hf]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds (continuousTests_iff_tendsto.mp ht)

theorem portmanteau : portmanteauType.{u} := by
  intro K _ _ _ _ μ ρ h
  have ht := continuousTests_iff_tendsto.mp h
  exact ⟨fun _ => ProbabilityMeasure.limsup_measure_closed_le_of_tendsto ht,
    fun _ => ProbabilityMeasure.le_liminf_measure_open_of_tendsto ht,
    fun _ => ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht⟩

theorem compactMetrizable : compactMetrizableType.{u} := by
  intro K _ _ _ _
  exact ⟨inferInstance, inferInstance⟩

omit [BorelSpace K] [CompactSpace K] in
private theorem cell_mass_total (P : Partitions K) (μ : ProbabilityMeasure K) (n : ℕ) :
    ∑ i, (μ : Measure K).real (P.cell n i) = 1 := by
  simpa [Partitions.cell] using
    (sum_measureReal_preimage_singleton (μ := (μ : Measure K)) Finset.univ
      (fun i _ => P.measurableCell n i))

omit [BorelSpace K] [CompactSpace K] in
private theorem cell_mass_consistent (P : Partitions K) (μ : ProbabilityMeasure K)
    (n : ℕ) (i : Fin (P.size n)) :
    (∑ j, if P.parent n j = i then (μ : Measure K).real (P.cell (n + 1) j) else 0) =
      (μ : Measure K).real (P.cell n i) := by
  classical
  rw [← Finset.sum_filter]
  simp only [Partitions.cell]
  rw [sum_measureReal_preimage_singleton _ (fun j _ => P.measurableCell (n + 1) j)]
  congr 1
  ext x
  simp [P.parent_code]

omit [BorelSpace K] [CompactSpace K] in
private theorem convergent_cell_masses (P : Partitions K) (μ : ℕ → ProbabilityMeasure K) :
    ∃ (φ : ℕ → ℕ) (m : CellLaw P), StrictMono φ ∧
      ∀ n i, Tendsto (fun k => (μ (φ k) : Measure K).real (P.cell n i)) atTop
        (𝓝 (m.mass n i)) := by
  classical
  -- Extract a single subsequence in the countable product of unit intervals.
  let I := Σ n, Fin (P.size n)
  let massSeq (k : ℕ) (i : I) : Icc (0 : ℝ) 1 :=
    ⟨(μ k : Measure K).real (P.cell i.1 i.2), measureReal_nonneg, measureReal_le_one⟩
  obtain ⟨a, φ, hφ, ha⟩ := CompactSpace.tendsto_subseq massSeq
  let m (n : ℕ) (i : Fin (P.size n)) : ℝ := (a ⟨n, i⟩).val
  have ht n i : Tendsto (fun k => (μ (φ k) : Measure K).real (P.cell n i)) atTop
      (𝓝 (m n i)) :=
    continuous_subtype_val.continuousAt.tendsto.comp (tendsto_pi_nhds.mp ha ⟨n, i⟩)
  refine ⟨φ, ⟨m, fun n i => (a ⟨n, i⟩).property.1, ?_, ?_⟩, hφ, ht⟩
  · intro n
    have hh := tendsto_finsetSum Finset.univ (fun i _ => ht n i)
    exact tendsto_nhds_unique hh (by simpa only [cell_mass_total] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)))
  · intro n i
    have hh (j : Fin (P.size (n + 1))) : Tendsto
        (fun k => if P.parent n j = i then (μ (φ k) : Measure K).real (P.cell (n + 1) j) else 0)
        atTop (𝓝 (if P.parent n j = i then m (n + 1) j else 0)) := by
      split_ifs
      · exact ht (n + 1) j
      · exact tendsto_const_nhds
    have hs := tendsto_finsetSum Finset.univ (fun j _ => hh j)
    exact tendsto_nhds_unique (by simpa only [cell_mass_consistent] using hs) (ht n i)

omit [BorelSpace K] in
private theorem small_modulus [Nonempty K] (P : Partitions K) (f : K → ℝ)
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) : ∃ n, modulus f (P.mesh n) ≤ ε := by
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf)
    ε hε
  obtain ⟨n, hn⟩ := (P.vanishing.eventually (gt_mem_nhds hδ)).exists
  refine ⟨n, ?_⟩
  have hmesh : 0 ≤ P.mesh n := by
    unfold Partitions.mesh
    exact Real.iSup_nonneg fun _ => Metric.diam_nonneg
  let x : K := Classical.choice inferInstance
  unfold modulus
  refine csSup_le ⟨0, ?_⟩ ?_
  exact ⟨x, x, by simpa using hmesh, by simp⟩
  rintro _ ⟨x, y, hxy, rfl⟩
  rw [← dist_eq_norm]
  exact (hclose (hxy.trans_lt hn)).le

theorem partitionSubsequence : partitionSubsequenceType.{u} := by
  intro K _ _ _ _ μ P
  let _ : Nonempty K := (μ 0).nonempty
  obtain ⟨φ, m, hφ, hm⟩ := convergent_cell_masses P μ
  obtain ⟨r, hr⟩ := ApPartitions.existsRepresentatives K P
  obtain ⟨S⟩ := ApPartitions.existsSampling K Unit P (fun _ => m) r
    (fun _ _ => measurable_const) hr
  let ρ : ProbabilityMeasure K :=
    ⟨Measure.map (fun t => S.sample ((), t)) uniform,
      ApPartitions.sampleLawProbability K Unit P (fun _ => m) r S ()⟩
  refine ⟨φ, m, r, S, ρ, hφ, hr, hm, rfl, ?_⟩
  intro f hf
  refine Metric.tendsto_atTop.mpr fun ε hε => ?_
  obtain ⟨n, hn⟩ := small_modulus P f hf (show 0 < ε / 4 by positivity)
  have hs := tendsto_finsetSum Finset.univ
    (fun i _ => (hm n i).smul_const (f (r n i)))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hs (ε / 4) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have ha := ApPartitions.measureEstimate K P r hr (μ (φ k) : Measure K) n ℝ f hf
  have hb := ApPartitions.sampleEstimate K Unit P (fun _ => m) r hr S () n ℝ f hf
  have hc := hN k hk
  simp only [dist_eq_norm] at hc ⊢
  -- Compare both integrals with their representative sums at the fixed fine level.
  let a := ∫ x, f x ∂(μ (φ k) : Measure K)
  let b := ∑ i, (μ (φ k) : Measure K).real (P.cell n i) • f (r n i)
  let c := ∑ i, m.mass n i • f (r n i)
  let d := ∫ x, f x ∂(ρ : Measure K)
  change ‖a - d‖ < ε
  change ‖a - b‖ ≤ _ at ha
  change ‖d - c‖ ≤ _ at hb
  change ‖b - c‖ < _ at hc
  calc
    ‖a - d‖ ≤ ‖a - b‖ + ‖b - d‖ := dist_triangle a b d
    _ ≤ ‖a - b‖ + (‖b - c‖ + ‖c - d‖) := add_le_add_right (dist_triangle b c d) _
    _ < ε := by rw [norm_sub_rev c d]; linarith

theorem weakSubsequence : weakSubsequenceType.{u} := by
  intro K _ _ _ _ μ
  let _ : Nonempty K := (μ 0).nonempty
  obtain ⟨P⟩ := ApPartitions.existsPartitions K
  obtain ⟨φ, m, r, S, ρ, hφ, hr, hm, hρ, ht⟩ := partitionSubsequence K μ P
  exact ⟨φ, hφ, ρ, ht, fun _ h => tendsto_nhds_unique
    (continuousTests_iff_tendsto.mp h) (continuousTests_iff_tendsto.mp ht)⟩

section Dyadic

local notation "halfPoint" => Specs.OrdinaryV89.ApLimits.midpoint

private theorem mem_dyadic_scaled (m : ℕ) (i : Fin (2 ^ m)) (x : UnitInterval) :
    x ∈ dyadicCell m i ↔ (i.val : ℝ) ≤ x.val * (2 : ℝ) ^ m ∧
      (x.val * (2 : ℝ) ^ m < (i.val : ℝ) + 1 ∨ i.val + 1 = 2 ^ m) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  simp only [dyadicCell, mem_ofPred_eq, div_le_iff₀ hp, lt_div_iff₀ hp]

private theorem dyadic_order (m : ℕ) {i j : Fin (2 ^ m)} {x : UnitInterval}
    (hi : x ∈ dyadicCell m i) (hj : x ∈ dyadicCell m j) : i ≤ j := by
  have hi' := (mem_dyadic_scaled m i x).mp hi
  have hj' := (mem_dyadic_scaled m j x).mp hj
  by_contra! h
  have hlt : j.val < i.val := h
  have hjlast : j.val + 1 ≠ 2 ^ m := by have := i.isLt; omega
  have hcast : (j.val : ℝ) + 1 ≤ (i.val : ℝ) := by exact_mod_cast hlt
  exact ((hj'.2.resolve_right hjlast).trans_le hcast).not_ge hi'.1

private theorem dyadic_cover (m : ℕ) (x : UnitInterval) : ∃! i, x ∈ dyadicCell m i := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hn : 0 < (2 : ℕ) ^ m := by positivity
  have hnon : 0 ≤ x.val * (2 : ℝ) ^ m := mul_nonneg x.property.1 hp.le
  obtain ⟨i, hi⟩ : ∃ i, x ∈ dyadicCell m i := by
    by_cases h : x.val < 1
    · have hlt : x.val * (2 : ℝ) ^ m < ((2 ^ m : ℕ) : ℝ) := by
        push_cast
        simpa using mul_lt_mul_of_pos_right h hp
      let i : Fin (2 ^ m) := ⟨⌊x.val * (2 : ℝ) ^ m⌋₊, (Nat.floor_lt hnon).2 hlt⟩
      exact ⟨i, (mem_dyadic_scaled m i x).2
        ⟨Nat.floor_le hnon, Or.inl (Nat.lt_floor_add_one _)⟩⟩
    · have hx : x.val = 1 := le_antisymm x.property.2 (le_of_not_gt h)
      let i : Fin (2 ^ m) := ⟨2 ^ m - 1, by omega⟩
      refine ⟨i, (mem_dyadic_scaled m i x).2 ⟨?_, Or.inr (by dsimp [i]; omega)⟩⟩
      rw [hx, one_mul]
      exact_mod_cast (Nat.sub_le (2 ^ m) 1)
  exact ⟨i, hi, fun j hj => le_antisymm (dyadic_order m hj hi) (dyadic_order m hi hj)⟩

private theorem dyadic_diam (m : ℕ) (i : Fin (2 ^ m)) :
    Metric.diam (dyadicCell m i) = ((2 : ℝ) ^ m)⁻¹ := by
  let a : ℝ := i.val / (2 : ℝ) ^ m
  let b : ℝ := ((i.val : ℝ) + 1) / (2 : ℝ) ^ m
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
  have hb : b ≤ 1 := by
    apply (div_le_iff₀ hp).2
    rw [one_mul]
    exact_mod_cast i.isLt
  have hba : b - a = ((2 : ℝ) ^ m)⁻¹ := by
    dsimp [a, b]
    rw [← sub_div]
    ring
  rw [← isometry_subtype_coe.diam_image (dyadicCell m i)]
  have hl : Ico a b ⊆ Subtype.val '' dyadicCell m i := by
    intro t ht
    exact ⟨⟨t, ha.trans ht.1, ht.2.le.trans hb⟩, ⟨ht.1, Or.inl ht.2⟩, rfl⟩
  have hu : Subtype.val '' dyadicCell m i ⊆ Icc a b := by
    rintro _ ⟨x, hx, rfl⟩
    change a ≤ x.val ∧ (x.val < b ∨ i.val + 1 = 2 ^ m) at hx
    refine ⟨hx.1, hx.2.elim le_of_lt fun h => ?_⟩
    have hcast : (i.val : ℝ) + 1 = (2 : ℝ) ^ m := by exact_mod_cast h
    have : b = 1 := by dsimp [b]; rw [hcast, div_self hp.ne']
    exact this ▸ x.property.2
  apply le_antisymm
  · rw [← hba, ← Real.diam_Icc hab]
    exact Metric.diam_mono hu (isCompact_Icc.isBounded)
  · rw [← hba, ← Real.diam_Ico hab]
    exact Metric.diam_mono hl ((isCompact_Icc.isBounded).subset hu)

private theorem dyadic_nested (m : ℕ) (i : Fin (2 ^ (m + 1))) :
    ∃ j : Fin (2 ^ m), dyadicCell (m + 1) i ⊆ dyadicCell m j := by
  have hi : i.val < 2 ^ m * 2 := by simpa only [pow_succ] using i.isLt
  let j : Fin (2 ^ m) := ⟨i.val / 2, by omega⟩
  have hlow : (j.val : ℝ) * 2 ≤ i.val := by
    exact_mod_cast (show j.val * 2 ≤ i.val by dsimp [j]; omega)
  have hupp : (i.val : ℝ) + 1 ≤ ((j.val : ℝ) + 1) * 2 := by
    exact_mod_cast (show i.val + 1 ≤ (j.val + 1) * 2 by dsimp [j]; omega)
  refine ⟨j, fun x hx => (mem_dyadic_scaled m j x).2 ?_⟩
  have hi' := (mem_dyadic_scaled (m + 1) i x).1 hx
  simp only [show (2 : ℝ) ^ (m + 1) = 2 ^ m * 2 from pow_succ _ _, ← mul_assoc] at hi'
  refine ⟨by linarith only [hlow, hi'.1], ?_⟩
  rcases hi'.2 with h | h
  · left
    linarith only [h, hupp]
  · right
    have hlast : i.val + 1 = 2 ^ m * 2 := h.trans (pow_succ _ _)
    dsimp [j]
    omega

theorem dyadicPartitions : dyadicPartitionsType := by
  intro m
  refine ⟨dyadic_cover m, fun i => ⟨?_, dyadic_diam m i⟩, dyadic_nested m⟩
  by_cases h : i.val + 1 = 2 ^ m
  · convert
      (measurableSet_Ici.preimage measurable_subtype_coe :
        MeasurableSet (Subtype.val ⁻¹' Ici ((i.val : ℝ) / (2 : ℝ) ^ m) : Set UnitInterval))
    ext x
    simp [dyadicCell, h]
  · convert
      (measurableSet_Ico.preimage measurable_subtype_coe :
        MeasurableSet (Subtype.val ⁻¹' Ico ((i.val : ℝ) / (2 : ℝ) ^ m)
          (((i.val : ℝ) + 1) / (2 : ℝ) ^ m) : Set UnitInterval))

    ext x
    simp [dyadicCell, h]

private theorem approaching_tendsto : Tendsto approachingPoint atTop (𝓝 halfPoint) := by
  have hg : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (n + 2))⁻¹) atTop (𝓝 0) := by
    simpa only [inv_pow, Function.comp_def] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).comp (tendsto_add_atTop_nat 2)
  apply tendsto_subtype_rng.mpr
  simpa only [approachingPoint, Specs.OrdinaryV89.ApLimits.midpoint, sub_zero] using
    (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hg

private theorem approaching_lt (n : ℕ) : (approachingPoint n).val < 1 / 2 := by
  change 1 / 2 - ((2 : ℝ) ^ (n + 2))⁻¹ < 1 / 2
  exact sub_lt_self _ (by positivity)

private theorem approaching_strip (m : ℕ) :
    ∀ᶠ n in atTop, (approachingPoint n).val ∈ Ico (1 / 2 - ((2 : ℝ) ^ m)⁻¹) (1 / 2) := by
  refine eventually_atTop.2 ⟨m, fun n hn => ⟨?_, approaching_lt n⟩⟩
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  exact sub_le_sub_left ((inv_le_inv₀ (by positivity) hp).2
    (pow_le_pow_right₀ (by norm_num) (by omega))) _

private theorem strip_cell (m : ℕ) :
    ∃ i : Fin (2 ^ (m + 1)), ∀ x : UnitInterval,
      x.val ∈ Ico (1 / 2 - ((2 : ℝ) ^ (m + 1))⁻¹) (1 / 2) → x ∈ dyadicCell (m + 1) i := by
  have hn : 0 < (2 : ℕ) ^ m := by positivity
  let i : Fin (2 ^ (m + 1)) := ⟨2 ^ m - 1, by rw [pow_succ]; omega⟩
  have hi : i.val + 1 = 2 ^ m := by dsimp [i]; omega
  have hi' : (i.val : ℝ) + 1 = (2 : ℝ) ^ m := by exact_mod_cast hi
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have htop : ((i.val : ℝ) + 1) / (2 : ℝ) ^ (m + 1) = 1 / 2 := by
    rw [hi', pow_succ]
    field_simp
  have hbot : (i.val : ℝ) / (2 : ℝ) ^ (m + 1) =
      1 / 2 - ((2 : ℝ) ^ (m + 1))⁻¹ := by
    rw [← htop]
    ring
  exact ⟨i, fun x hx => ⟨hbot ▸ hx.1, Or.inl (htop ▸ hx.2)⟩⟩

theorem halfCellFailure : halfCellFailureType := by
  classical
  dsimp only [halfCellFailureType]
  have ht := continuous_diracProba.continuousAt.tendsto.comp approaching_tendsto
  let A := dyadicCell 1 (0 : Fin 2)
  have hA (x : UnitInterval) : x ∈ A ↔ x.val < 1 / 2 := by
    norm_num [A, dyadicCell, x.property.1]
  have hin (n : ℕ) : approachingPoint n ∈ A := (hA _).2 (approaching_lt n)
  have hout : halfPoint ∉ A := fun h => (lt_irrefl (1 / 2 : ℝ)) ((hA _).1 h)
  have hboundary : halfPoint ∈ frontier A := by
    refine ⟨isClosed_closure.mem_of_tendsto approaching_tendsto
      (Eventually.of_forall fun n => subset_closure (hin n)), ?_⟩
    exact fun h => hout (interior_subset h)
  refine ⟨?_, fun m _ => approaching_strip m, ht, continuousTests_iff_tendsto.mpr ht,
    fun n => diracProba_toMeasure_apply_of_mem (hin n), ?_,
    diracProba_toMeasure_apply_of_mem hboundary⟩
  · intro m i
    cases m with
    | zero =>
      refine ⟨1, Eventually.of_forall fun n => diracProba_toMeasure_apply_of_mem ?_⟩
      have h : i.val = 0 := by have := i.isLt; simp at this; omega
      exact ⟨by simpa [h] using (approachingPoint n).property.1, Or.inr (by simp)⟩
    | succ m =>
      obtain ⟨j, hj⟩ := strip_cell m
      by_cases h : i = j
      · refine ⟨1, (approaching_strip (m + 1)).mono fun n hn => ?_⟩
        exact diracProba_toMeasure_apply_of_mem (h ▸ hj _ hn)
      · refine ⟨0, (approaching_strip (m + 1)).mono fun n hn => ?_⟩
        have hnot : approachingPoint n ∉ dyadicCell (m + 1) i := fun hi =>
          h (le_antisymm (dyadic_order _ hi (hj _ hn)) (dyadic_order _ (hj _ hn) hi))
        change (diracProba (approachingPoint n)).toMeasure (dyadicCell (m + 1) i) = 0
        simp only [diracProba_toMeasure_apply, indicator_of_notMem hnot]
  · change (diracProba halfPoint).toMeasure A = 0
    simp only [diracProba_toMeasure_apply, indicator_of_notMem hout]

end Dyadic

end

end OrdinaryV89.ApLimits
