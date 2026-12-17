import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayActions
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ArrayRecords
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory
open scoped BoundedContinuousFunction ComplexConjugate ENNReal Topology

namespace ComplexShiftLimits.Companion.ArrayActions

open OrdinaryV89 (ArithmeticSequence OneBounded zeroExtend prefixIndices)
open OrdinaryV89.AffineRecords (Record Phases phaseLaw phase time)
open OrdinaryV89.AffineActionsSpec (divisible)
open ArrayRecordsSpec (sample finiteLaw rowLaw shift shiftBy dilate multiplierFactors)

noncomputable section

variable {k : ℕ}

theorem continuousActions : ArrayActionsSpec.continuousActionsStatement :=
  ⟨OrdinaryV89.AffineActions.continuousActions.1,
    fun hk α c => OrdinaryV89.AffineActions.continuousActions.2 (multiplierFactors hk α) c⟩

theorem shiftCoordinates : ArrayActionsSpec.shiftCoordinatesStatement := by
  intro k
  have h := OrdinaryV89.AffineActions.shiftCoordinates k
  exact ⟨h.1, h.2.1, fun _ _ => ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩⟩

@[simp] private theorem multiplier_phase (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (j : Fin k) (c : ℕ+) : phase (multiplierFactors hk α) j c = α j (c : ℕ) := by
  apply Subtype.ext
  rfl

theorem dilationCoordinates : ArrayActionsSpec.dilationCoordinatesStatement := by
  intro k hk α
  have h := OrdinaryV89.AffineActions.dilationCoordinates (multiplierFactors hk α)
  refine ⟨h.1, h.2.1, h.2.2.1, fun c y hy => ?_⟩
  have g := h.2.2.2 c y hy
  refine ⟨g.1, g.2.1, g.2.2, fun j => ?_, fun _ _ _ => rfl⟩
  change (((phase (multiplierFactors hk α) j c)⁻¹ * y.2.2.1 j : Circle) : ℂ) = _
  rw [Circle.coe_mul, Circle.coe_inv_eq_conj, multiplier_phase]

open private dilate_sample rotate integral_rotate prefix_card uniformOn_finset_eq
  prefix_filter_dvd clopen_divisible cutoff_tendsto cutoff_ratio
  sample_time_distance continuous_time_test prefix_sum_shift_sub
  from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions

theorem dilateSample : ArrayActionsSpec.dilateSampleStatement := by
  intro k hk α v hv c N hN n ζ
  have h := dilate_sample (multiplierFactors hk α) c hN n ζ
  have htime := congrArg (fun y : Record k => y.1) h
  refine Prod.ext htime (Prod.ext (Nat.cast_mul _ _).symm
    (Prod.ext ?_ ?_))
  · funext j
    change (phase (multiplierFactors hk α) j c)⁻¹ * ζ j = (α j (c : ℕ))⁻¹ * ζ j
    rw [multiplier_phase]
  · funext j a b
    apply Subtype.ext
    change (ζ j : ℂ) * conj (α j ((a : ℕ) * (c : ℕ)) : ℂ) *
        zeroExtend (v j) (↑((a : ℕ) * (c : ℕ)) * (n : ℤ) + b) =
      (((α j (c : ℕ))⁻¹ * ζ j : Circle) : ℂ) * conj (α j (a : ℕ) : ℂ) *
        zeroExtend (v j) ((a : ℕ) * ↑((c : ℕ) * n) + b)
    let w := multiplierFactors hk α
    change (ζ j : ℂ) * conj (w.seq j ((a : ℕ) * (c : ℕ))) *
        zeroExtend (v j) (↑((a : ℕ) * (c : ℕ)) * (n : ℤ) + b) =
      (((phase w j c)⁻¹ * ζ j : Circle) : ℂ) * conj (w.seq j a) *
        zeroExtend (v j) ((a : ℕ) * ↑((c : ℕ) * n) + b)
    rw [(w.completelyMultiplicative j).2 a c a.property c.property,
      map_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]
    push_cast
    rw [mul_assoc (a : ℤ) (c : ℤ) (n : ℤ)]
    simp only [phase]
    ring

private theorem sampleIntegrable (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    (N : ℝ) (n : ℕ) (f : Record k →ᵇ ℝ) :
    Integrable (fun ζ => f (sample α v hv N n ζ)) (phaseLaw k) := by
  refine Integrable.of_bound ?_ ‖f‖ (ae_of_all _ fun ζ => f.norm_coe_le_norm _)
  exact (f.continuous.measurable.comp ((ArrayRecords.measurableSample α v hv N).comp
    (measurable_const.prodMk measurable_id))).aestronglyMeasurable

private theorem integralFiniteLaw (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    (N t : ℝ) (f : Record k →ᵇ ℝ) :
    (∫ y, f y ∂finiteLaw α v hv N t) = (⌊4 * t * N⌋₊ : ℝ)⁻¹ *
      ∑ n ∈ prefixIndices (4 * t * N), ∫ ζ, f (sample α v hv N n ζ) ∂phaseLaw k := by
  let P := prefixIndices (4 * t * N)
  unfold finiteLaw
  rw [integral_map (ArrayRecords.measurableSample α v hv N).aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  have hintegrable : Integrable (fun p : ℕ × Phases k => f (sample α v hv N p.1 p.2))
      ((ProbabilityTheory.uniformOn (P : Set ℕ)).prod (phaseLaw k)) :=
    .of_bound ((f.continuous.measurable.comp
      (ArrayRecords.measurableSample α v hv N)).aestronglyMeasurable)
      ‖f‖ (ae_of_all _ fun p => f.norm_coe_le_norm _)
  rw [integral_prod _ hintegrable, uniformOn_finset_eq, integral_smul_measure,
    integral_finsetSum_measure]
  · simp [P, prefix_card, smul_eq_mul, integral_dirac]
  · intro n hn
    exact integrable_dirac (by simp)

private theorem tendstoTests {α : Fin k → ShiftSpec.Phase}
    {v : ℕ → Fin k → ArithmeticSequence} {hv : ∀ l j, OneBounded (v l j)}
    {N : ℕ → ℕ} {M : ℝ → ProbabilityMeasure (Record k)}
    (hlim : ArrayRecordsSpec.PrefixLimits α v hv N M) {t : ℝ} (ht : 0 < t)
    (f : Record k → ℝ) (hf : Continuous f) :
    Tendsto (fun l => ∫ y, f y ∂rowLaw α v hv N l t) atTop
      (𝓝 (∫ y, f y ∂(M t : Measure (Record k)))) :=
  hlim.converges t ht (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

private theorem realCutoffTest (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    (N t : ℝ) (f : Record k → ℝ) (hf : Continuous f) :
    (⌊4 * t * N⌋₊ / (4 * t * N) : ℝ) * (∫ y, f y ∂finiteLaw α v hv N t) =
      (4 * t * N)⁻¹ *
        ∑ n ∈ prefixIndices (4 * t * N), ∫ ζ, f (sample α v hv N n ζ) ∂phaseLaw k := by
  have h := integralFiniteLaw α v hv N t (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
  dsimp at h
  rw [h]
  set x := 4 * t * N
  by_cases hx : ⌊x⌋₊ = 0
  · have hp : prefixIndices x = ∅ := Finset.card_eq_zero.mp ((prefix_card x).trans hx)
    simp [hx, hp]
  · have hn : (⌊x⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hx
    rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hn, one_div]

private theorem reindexDilation (hk : 2 ≤ k) (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    (c : ℕ+) {N : ℝ} (hN : 0 < N) (x : ℝ) (f : Record k → ℝ) :
    (∑ n ∈ prefixIndices x, ∫ ζ, f (dilate hk α c (sample α v hv N n ζ)) ∂phaseLaw k) =
      ∑ n ∈ prefixIndices ((c : ℝ) * x),
        ∫ ζ, (divisible c).indicator f (sample α v hv N n ζ) ∂phaseLaw k := by
  classical
  have hmem (n : ℕ) (ζ : Phases k) :
      sample α v hv N n ζ ∈ divisible c ↔ (c : ℕ) ∣ n := by
    let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
    change OrdinaryV89.ProfiniteInt.residue (c : ℕ) (n : OrdinaryV89.ProfiniteInt) = 0 ↔ _
    rw [map_natCast, ZMod.natCast_eq_zero_iff]
  have hind (n : ℕ) :
      (∫ ζ, (divisible c).indicator f (sample α v hv N n ζ) ∂phaseLaw k) =
        if (c : ℕ) ∣ n then ∫ ζ, f (sample α v hv N n ζ) ∂phaseLaw k else 0 := by
    split_ifs with hd
    · exact integral_congr_ae (ae_of_all _ fun ζ => Set.indicator_of_mem ((hmem n ζ).2 hd) _)
    · calc
        _ = ∫ _ : Phases k, (0 : ℝ) ∂phaseLaw k :=
          integral_congr_ae (ae_of_all _ fun ζ =>
            Set.indicator_of_notMem (fun h => hd ((hmem n ζ).1 h)) _)
        _ = 0 := by simp
  simp_rw [hind]
  rw [← Finset.sum_filter, prefix_filter_dvd,
    Finset.sum_image (g := fun n : ℕ => (c : ℕ) * n)
      (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left c.property h)]
  apply Finset.sum_congr rfl
  intro n _
  simp_rw [dilateSample hk α v hv c hN]
  have hrot (ζ : Phases k) :
      (fun j => (α j (c : ℕ))⁻¹ * ζ j) = rotate (multiplierFactors hk α) c ζ := by
    funext j
    change (α j (c : ℕ))⁻¹ * ζ j = (phase (multiplierFactors hk α) j c)⁻¹ * ζ j
    rw [multiplier_phase]
  simp_rw [hrot]
  exact integral_rotate (multiplierFactors hk α) c
      (fun ζ => f (sample α v hv N ((c : ℕ) * n) ζ))


theorem dilationLaw : ArrayActionsSpec.dilationLawStatement := by
  intro k hk α v hv N M hN hNlim hlim t c ht
  let E : Set (Record k) := divisible c
  let D := dilate hk α c
  have hc : 0 < (c : ℝ) := Nat.cast_pos.mpr c.property
  have ht' : 0 < (c : ℝ) * t := mul_pos hc ht
  have hD : Continuous D := continuousActions.2 hk α c
  have hE : IsClopen E := clopen_divisible c
  let : IsFiniteMeasure (Measure.map D (M t : Measure (Record k))) :=
    Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure ((c : ℝ≥0∞) • (M ((c : ℝ) * t) : Measure (Record k)).restrict E) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]
        exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  change Measure.map D (M t : Measure (Record k)) =
    (c : ℝ≥0∞) • (M ((c : ℝ) * t) : Measure (Record k)).restrict E
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hg : Continuous (E.indicator f) := hE.continuous_indicator f.continuous
  have hcast : Tendsto (fun l => (N l : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hNlim
  have hl := (cutoff_ratio hcast ht).mul (tendstoTests hlim ht _ (f.continuous.comp hD))
  have hr := ((cutoff_ratio hcast ht').mul
    (tendstoTests hlim ht' _ hg)).const_mul (c : ℝ)
  have heq := tendsto_nhds_unique hl (hr.congr fun l => by
    change (c : ℝ) * (((⌊4 * ((c : ℝ) * t) * (N l : ℝ)⌋₊ : ℝ) /
      (4 * ((c : ℝ) * t) * (N l : ℝ))) *
      (∫ y, E.indicator f y ∂finiteLaw α (v l) (hv l) (N l : ℝ) ((c : ℝ) * t))) =
      ((⌊4 * t * (N l : ℝ)⌋₊ : ℝ) / (4 * t * (N l : ℝ))) *
        (∫ y, f (D y) ∂finiteLaw α (v l) (hv l) (N l : ℝ) t)
    rw [realCutoffTest α (v l) (hv l) _ _ _ hg,
      realCutoffTest α (v l) (hv l) _ _ _ (show Continuous (fun y => f (D y)) from f.continuous.comp hD)]
    have hscale : (c : ℝ) * ((c : ℝ) * (4 * t * (N l : ℝ)))⁻¹ =
        (4 * t * (N l : ℝ))⁻¹ := by
      rw [mul_inv_rev, mul_left_comm (c : ℝ), mul_inv_cancel₀ hc.ne', mul_one]
    rw [show 4 * ((c : ℝ) * t) * (N l : ℝ) = (c : ℝ) * (4 * t * (N l : ℝ)) by ring,
      ← mul_assoc, hscale]
    rw [reindexDilation hk α (v l) (hv l) c (by exact_mod_cast hN l)
      (4 * t * (N l : ℝ)) f])
  rw [one_mul, one_mul, integral_indicator hE.1.measurableSet] at heq
  rw [integral_map hD.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable,
    integral_smul_measure]
  simpa [smul_eq_mul] using heq

theorem dilationConditioned : ArrayActionsSpec.dilationConditionedStatement := by
  intro k hk α v hv N M hN hNlim hlim t c ht
  have h := dilationLaw hk α v hv N M hN hNlim hlim t c ht
  have hm := congrArg (fun μ : Measure (Record k) => μ Set.univ) h
  have hD := (continuousActions.2 hk α c).measurable
  have hm' : (1 : ℝ≥0∞) = (c : ℝ≥0∞) * (M ((c : ℝ) * t) : Measure (Record k)) (divisible c) := by
    simpa only [Measure.map_apply hD MeasurableSet.univ, Set.preimage_univ,
      measure_univ, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter] using hm
  rw [ProbabilityTheory.cond, ← ENNReal.eq_inv_of_mul_eq_one_left hm'.symm]
  exact h

private theorem shiftSampleTail (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    (N : ℝ) (n : ℕ) (ζ : Phases k) :
    (shift (sample α v hv N n ζ)).2 = (sample α v hv N (n + 1) ζ).2 := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change (n : OrdinaryV89.ProfiniteInt) + (1 : ℤ) = ((n + 1 : ℕ) : OrdinaryV89.ProfiniteInt)
    push_cast
    rfl
  · funext j a b
    apply Subtype.ext
    change (ζ j : ℂ) * conj (α j (a : ℕ) : ℂ) *
      zeroExtend (v j) ((a : ℕ) * (n : ℤ) + (b + (a : ℕ) * 1)) =
        (ζ j : ℂ) * conj (α j (a : ℕ) : ℂ) *
          zeroExtend (v j) ((a : ℕ) * ((n + 1 : ℕ) : ℤ) + b)
    congr 2
    push_cast
    ring

private theorem finiteShiftBound (α : Fin k → ShiftSpec.Phase)
    (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    {N t : ℝ} (hN : 0 < N) (f : Record k →ᵇ ℝ) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : ∀ x y : Record k, x.2 = y.2 → dist x.1 y.1 < δ → ‖f x - f y‖ < ε)
    (hsmall : (4 * N)⁻¹ < δ) :
    ‖(∫ y, f (shift y) ∂finiteLaw α v hv N t) -
        ∫ y, f y ∂finiteLaw α v hv N t‖ ≤
      ε + 2 * ‖f‖ * (⌊4 * t * N⌋₊ : ℝ)⁻¹ := by
  let F : Record k →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨f ∘ shift, f.continuous.comp (continuousActions.1 k 1)⟩
  let p (n : ℕ) := ∫ ζ, F (sample α v hv N n ζ) ∂phaseLaw k
  let q (n : ℕ) := ∫ ζ, f (sample α v hv N n ζ) ∂phaseLaw k
  have hpq (n : ℕ) : ‖p n - q (n + 1)‖ ≤ ε := by
    dsimp only [p, q]
    rw [← integral_sub (sampleIntegrable α v hv N n F) (sampleIntegrable α v hv N (n + 1) f)]
    refine (norm_integral_le_of_norm_le_const (C := ε) (ae_of_all _ fun ζ => ?_)).trans_eq (by simp)
    have hd := sample_time_distance (ShiftLimits.VaryingRecordsSpec.oneFactors 2 le_rfl)
      hN n (1 : Phases 2)
    exact (hδ _ _ (shiftSampleTail α v hv N n ζ) (hd.trans_lt hsmall)).le
  have hq (n : ℕ) : ‖q n‖ ≤ ‖f‖ :=
    (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun _ => f.norm_coe_le_norm _)).trans_eq (by simp)
  set x := 4 * t * N
  have hb : ‖q (⌊x⌋₊ + 1) - q 1‖ ≤ 2 * ‖f‖ :=
    (norm_sub_le _ _).trans (by linarith [hq (⌊x⌋₊ + 1), hq 1])
  change ‖(∫ y, F y ∂finiteLaw α v hv N t) - ∫ y, f y ∂finiteLaw α v hv N t‖ ≤ _
  rw [integralFiniteLaw α v hv N t F, integralFiniteLaw α v hv N t f, ← mul_sub]
  change ‖(⌊x⌋₊ : ℝ)⁻¹ * ((∑ n ∈ prefixIndices x, p n) -
    ∑ n ∈ prefixIndices x, q n)‖ ≤ _
  have hsplit : (∑ n ∈ prefixIndices x, p n) - ∑ n ∈ prefixIndices x, q n =
      (∑ n ∈ prefixIndices x, (p n - q (n + 1))) + (q (⌊x⌋₊ + 1) - q 1) := by
    rw [← prefix_sum_shift_sub q x, Finset.sum_sub_distrib]
    ring
  have hsum := (norm_sum_le _ _).trans (Finset.sum_le_sum fun n (_ : n ∈ prefixIndices x) => hpq n)
  rw [Finset.sum_const, prefix_card, nsmul_eq_mul] at hsum
  rw [hsplit, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (⌊x⌋₊ : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hsum hb))
    (by positivity)).trans ?_
  by_cases h : ⌊x⌋₊ = 0
  · simpa [h] using hε
  · have h' : (⌊x⌋₊ : ℝ) ≠ 0 := by exact_mod_cast h
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h', one_mul, mul_comm (⌊x⌋₊ : ℝ)⁻¹]

theorem shiftPreserves : ArrayActionsSpec.shiftPreservesStatement := by
  intro k α v hv N M hN hNlim hlim t ht
  have hS : Continuous (shift : Record k → Record k) := continuousActions.1 k 1
  have hSinv := (continuousActions.1 k (-1)).measurable
  let : IsFiniteMeasure (Measure.map (shift : Record k → Record k) (M t : Measure (Record k))) :=
    Measure.isFiniteMeasure_map _ _
  have hp : Measure.map shift (M t : Measure (Record k)) = M t := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map hS.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    have hcast : Tendsto (fun l => (N l : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hNlim
    have hzero : Tendsto (fun l => ‖(∫ y, f (shift y) ∂rowLaw α v hv N l t) -
        ∫ y, f y ∂rowLaw α v hv N l t‖) atTop (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨δ, hδ, htest⟩ := continuous_time_test f (half_pos hε)
      have hstep := tendsto_inv_atTop_zero.comp
        (hcast.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
      have hfloor : Tendsto (fun l => (⌊4 * t * (N l : ℝ)⌋₊ : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (cutoff_tendsto hcast ht))
      have hend : Tendsto (fun l => 2 * ‖f‖ * (⌊4 * t * (N l : ℝ)⌋₊ : ℝ)⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hfloor).const_mul (2 * ‖f‖)
      filter_upwards [(tendsto_order.1 hstep).2 δ hδ,
          (tendsto_order.1 hend).2 (ε / 2) (half_pos hε)] with l hl hl'
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact (finiteShiftBound α (v l) (hv l) (by exact_mod_cast hN l)
        f (half_pos hε).le htest hl).trans_lt (by linarith)
    have htest := ((tendstoTests hlim ht _ (f.continuous.comp hS)).sub
      (tendstoTests hlim ht _ f.continuous)).norm
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique htest hzero))
  refine ⟨hp, ?_⟩
  rw [← hp, Measure.map_map hSinv hS.measurable,
    (shiftCoordinates k).1.comp_eq_id, Measure.map_id]
  exact hp.symm

end
end ComplexShiftLimits.Companion.ArrayActions
