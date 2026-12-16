import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Mixing.VaryingActions
import MathGenome.Internal.ShiftLimits.ShiftLimits.Mixing.VaryingRecords
import MathGenome.Internal.ShiftLimits.ShiftLimits.Phases.PhaseExtension
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineInverseReadings
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped Topology ENNReal ComplexConjugate BoundedContinuousFunction

namespace ShiftLimits.Mixing.VaryingActions

open OrdinaryV89 AffineRecords
open AffineActions (continuousActions dilationCoordinates)
open AffineActionsSpec (divisible)
open VaryingRecordsSpec (factorsOfPhases PrefixLimits oneFactors rowLaw)
open private clopen_divisible finite_shift_test_bound continuous_time_test cutoff_tendsto
  cutoff_ratio finite_dilate_test from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineActions
open private continuous_reading integral_norm_defect_le sample_scale_reading scaleTime_inv from
  MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineInverseReadings

noncomputable section

variable {k : ℕ}

abbrev restoreSlopes := @VaryingActionsSpec.restoreSlopes

theorem unnormalized_sample : VaryingActionsSpec.unnormalizedSample := by
  intro k hk v N n ζ j a b
  change (v j a : ℂ) * ((sample (factorsOfPhases hk v) N n ζ).2.2.2 j a b : ℂ) = _
  rw [VaryingRecords.sample_reading]
  calc
    _ = ((v j a : ℂ) * conj (v j a : ℂ)) *
        ((ζ j : ℂ) * (v j).zeroExtend ((a : ℕ) * (n : ℤ) + b)) := by ring
    _ = _ := by rw [Complex.mul_conj', Circle.norm_coe]; simp

theorem dilation_shift : VaryingActionsSpec.dilationShift := by
  intro k hk c
  exact (dilationCoordinates (oneFactors k hk)).2.2.1 c

theorem clopen_divisibility : VaryingActionsSpec.clopenDivisibility := by
  intro k c
  exact clopen_divisible c

private theorem atTop_cast {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun l => (N l : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp hN

private theorem eventually_probability (v : ℕ → Factors k) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ l in atTop, IsProbabilityMeasure (rowLaw v N l t) := by
  filter_upwards [(tendsto_atTop.1 (cutoff_tendsto (atTop_cast hN) ht)) 1] with l hl
  exact AffineRecords.finiteLaw_probability (v l) (N l) t ht hl

private theorem continuous_test_limit {v : ℕ → Factors k} {N : ℕ → ℕ}
    {M : ℝ → ProbabilityMeasure (Record k)} (h : PrefixLimits v N M)
    {t : ℝ} (ht : 0 < t) {f : Record k → ℝ} (hf : Continuous f) :
    Tendsto (fun l => ∫ y, f y ∂rowLaw v N l t) atTop
      (𝓝 (∫ y, f y ∂(M t : Measure (Record k)))) :=
  h.converges t ht (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)

private theorem integral_moving_test {A : Type*} [UniformSpace A]
    [WeaklyLocallyCompactSpace A] {p : ℕ → A} {p₀ : A}
    (hp : Tendsto p atTop (𝓝 p₀))
    {μ : ℕ → Measure (Record k)} (hμ : ∀ᶠ l in atTop, IsProbabilityMeasure (μ l))
    {g : A → Record k → ℝ} (hg : Continuous (Function.uncurry g)) {L : ℝ}
    (hL : Tendsto (fun l => ∫ y, g p₀ y ∂μ l) atTop (𝓝 L)) :
    Tendsto (fun l => ∫ y, g (p l) y ∂μ l) atTop (𝓝 L) := by
  have hu : TendstoUniformly (fun l => g (p l)) (g p₀) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact hp.eventually (Metric.tendstoUniformly_iff.mp (hg.tendstoUniformly g p₀) ε hε)
  have hz : Tendsto (fun l => (∫ y, g (p l) y ∂μ l) - ∫ y, g p₀ y ∂μ l)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε / 2) (half_pos hε), hμ]
      with l hl hprob
    let := hprob
    have integrable_section (a : A) : Integrable (g a) (μ l) :=
      (hg.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace (g a))
    rw [← integral_sub (integrable_section (p l)) (integrable_section p₀),
      dist_zero_right]
    refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε / 2) ?_) ?_
    · exact ae_of_all _ fun y => by
        rw [← dist_eq_norm, dist_comm]
        exact (hl y).le
    · simpa using half_lt_self hε
  convert hz.add hL using 1
  · funext l
    exact (sub_add_cancel _ _).symm
  · rw [zero_add]

private theorem slope_tendsto {v : ℕ → Fin k → Phase}
    (hv : ∀ j, Phase.PrimeConvergence (fun l => v l j)) (j : Fin k) (a : ℕ+) :
    Tendsto (fun l => v l j a) atTop (𝓝 (1 : Circle)) :=
  Phase.tendsto_one_of_primeConvergence (fun l => v l j) (hv j) a a.property

private def restoreWith (p : Fin k → ℕ+ → Circle) (y : Record k) : Record k :=
  (y.1, y.2.1, y.2.2.1, fun j a b =>
    ⟨(p j a : ℂ) * (y.2.2.2 j a b : ℂ), by
      change ‖(p j a : ℂ) * (y.2.2.2 j a b : ℂ)‖ ≤ 1
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact (y.2.2.2 j a b).property⟩)

private theorem continuous_restoreWith :
    Continuous (Function.uncurry (restoreWith (k := k))) := by
  refine continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
    (continuous_snd.snd.snd.fst.prodMk ?_))
  exact continuous_pi fun j => continuous_pi fun a => continuous_pi fun b =>
    Continuous.subtype_mk
      ((continuous_subtype_val.comp ((continuous_apply a).comp
        ((continuous_apply j).comp continuous_fst))).mul
        ((continuous_reading j a b).comp continuous_snd)) _

@[simp] private theorem restoreWith_one (y : Record k) :
    restoreWith (fun _ _ => 1) y = y := by
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
  funext j a b
  apply Subtype.ext
  exact one_mul _

theorem same_prefix_limits : VaryingActionsSpec.samePrefixLimits := by
  intro k hk v N M hpos hN hlim hv t ht f
  let w (l : ℕ) := factorsOfPhases hk (v l)
  let p (l : ℕ) (j : Fin k) (a : ℕ+) := v l j a
  have hp : Tendsto p atTop (𝓝 fun (_ : Fin k) (_ : ℕ+) => (1 : Circle)) :=
    tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun a => slope_tendsto hv j a
  have h := integral_moving_test hp (eventually_probability w hN ht)
    (g := fun p y => f (restoreWith p y)) (f.continuous.comp continuous_restoreWith)
    (by simpa only [restoreWith_one] using hlim.converges t ht f)
  refine h.congr fun l => ?_
  have hc : Continuous (restoreSlopes (v l)) :=
    continuous_restoreWith.comp (continuous_const.prodMk continuous_id)
  exact (integral_map hc.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable).symm

theorem shift_invariant : VaryingActionsSpec.shiftInvariant := by
  intro k v N M hpos hN hlim t ht
  have hS : Continuous (shift : Record k → Record k) := continuousActions.1 k 1
  have : IsFiniteMeasure (Measure.map (shift : Record k → Record k) (M t : Measure (Record k))) :=
    Measure.isFiniteMeasure_map _ _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hS.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hzero : Tendsto (fun l => ‖(∫ y, f (shift y) ∂rowLaw v N l t) -
      ∫ y, f y ∂rowLaw v N l t‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, htest⟩ := continuous_time_test f (half_pos hε)
    have hinv := tendsto_inv_atTop_zero.comp ((atTop_cast hN).const_mul_atTop
      (by norm_num : (0 : ℝ) < 4))
    have hfloor : Tendsto (fun l => (⌊4 * t * N l⌋₊ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp
        (cutoff_tendsto (atTop_cast hN) ht))
    have hend : Tendsto (fun l => 2 * ‖f‖ * (⌊4 * t * N l⌋₊ : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hfloor).const_mul (2 * ‖f‖)
    filter_upwards [(tendsto_order.1 hinv).2 δ hδ,
        (tendsto_order.1 hend).2 (ε / 2) (half_pos hε)] with l hl hl'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (finite_shift_test_bound (v l) (by exact_mod_cast hpos l)
      f (half_pos hε).le htest hl).trans_lt (by linarith)
  have hlimit := ((continuous_test_limit hlim ht (f.continuous.comp hS)).sub
    (hlim.converges t ht f)).norm
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hlimit hzero))

private theorem zero_test_ae {v : ℕ → Factors k} {N : ℕ → ℕ}
    {M : ℝ → ProbabilityMeasure (Record k)} (hlim : PrefixLimits v N M)
    {t : ℝ} (ht : 0 < t) {f : Record k → ℝ} (hf : Continuous f) (hnonneg : 0 ≤ f)
    (hzero : Tendsto (fun l => ∫ y, f y ∂rowLaw v N l t) atTop (𝓝 0)) :
    f =ᵐ[(M t : Measure (Record k))] 0 :=
  (integral_eq_zero_iff_of_nonneg hnonneg
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))).mp
      (tendsto_nhds_unique (continuous_test_limit hlim ht hf) hzero)

theorem ae_readings : VaryingActionsSpec.readings := by
  intro k v N M hN hlim t ht
  rw [eventually_and]
  constructor
  · simp only [ae_all_iff]
    intro j a b
    let f : Record k → ℝ := fun y => 1 - ‖(y.2.2.2 j a b : ℂ)‖
    have hf : Continuous f := continuous_const.sub (continuous_reading j a b).norm
    have hnonneg : 0 ≤ f := fun y => sub_nonneg.mpr (y.2.2.2 j a b).property
    have hfloor : Tendsto (fun l => Nat.floor (4 * t * N l)) atTop atTop :=
      tendsto_nat_floor_atTop.comp (cutoff_tendsto (atTop_cast hN) ht)
    have hup := (tendsto_const_div_atTop_nhds_zero_nat ((b.natAbs + 1 : ℕ) : ℝ)).comp hfloor
    have hzero : Tendsto (fun l => ∫ y, f y ∂rowLaw v N l t) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun _ => integral_nonneg hnonneg) (fun l => integral_norm_defect_le (v l) (N l) t j a b)
    exact (zero_test_ae hlim ht hf hnonneg hzero).mono (fun _ hy => (sub_eq_zero.mp hy).symm)
  · simp only [ae_all_iff]
    intro j a c b
    let f : Record k → ℝ := fun y =>
      dist (y.2.2.2 j (a * c) ((c : ℕ) * b) : ℂ) (y.2.2.2 j a b : ℂ)
    have hf : Continuous f := (continuous_reading j (a * c) ((c : ℕ) * b)).dist
      (continuous_reading j a b)
    have hzero : Tendsto (fun l => ∫ y, f y ∂rowLaw v N l t) atTop (𝓝 0) := by
      have heq (l : ℕ) : (∫ y, f y ∂rowLaw v N l t) = 0 := by
        unfold rowLaw finiteLaw
        rw [integral_map (AffineRecords.measurable_sample (v l) (N l)).aemeasurable
          hf.measurable.aestronglyMeasurable]
        simp [f, sample_scale_reading]
      simpa only [heq] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    exact (zero_test_ae hlim ht hf (fun _ => dist_nonneg) hzero).mono
      (fun _ hy => Subtype.ext (dist_eq_zero.mp hy))


private def rotateRecord (p : Phases k) (y : Record k) : Record k :=
  (y.1, y.2.1, fun j => p j * y.2.2.1 j, y.2.2.2)

private theorem continuous_rotateRecord :
    Continuous (Function.uncurry (rotateRecord (k := k))) := by
  refine continuous_snd.fst.prodMk (continuous_snd.snd.fst.prodMk
    ((continuous_pi fun j => ?_).prodMk continuous_snd.snd.snd.snd))
  exact ((continuous_apply j).comp continuous_fst).mul
    ((continuous_apply j).comp continuous_snd.snd.snd.fst)

private theorem rotateRecord_one (y : Record k) : rotateRecord (fun _ => 1) y = y := by
  rcases y with ⟨u, z, ζ, X⟩
  simp [rotateRecord]

theorem dilation_conditioned : VaryingActionsSpec.dilationConditioned := by
  intro k hk v N M hpos hN hlim hv t c ht
  let w (l : ℕ) := factorsOfPhases hk (v l)
  let D := dilate (oneFactors k hk) c
  let E : Set (Record k) := divisible c
  let Q : Measure (Record k) := M ((c : ℝ) * t)
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr c.property
  have ht' : 0 < (c : ℝ) * t := mul_pos hc ht
  have hD : Continuous D := continuousActions.2 _ _
  have hE := clopen_divisible (k := k) c
  have : IsFiniteMeasure (Measure.map D (M t : Measure (Record k))) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ((c : ℝ≥0∞) • Q.restrict E) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  have hscale : Measure.map D (M t : Measure (Record k)) = (c : ℝ≥0∞) • Q.restrict E := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    let p (l : ℕ) (j : Fin k) := (v l j c)⁻¹
    have hp : Tendsto p atTop (𝓝 fun (_ : Fin k) => (1 : Circle)) :=
      tendsto_pi_nhds.2 fun j => by simpa only [inv_one] using (slope_tendsto hv j c).inv
    have hrot (l : ℕ) (y : Record k) : rotateRecord (p l) (D y) = dilate (w l) c y := by
      refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))
      funext j
      change (v l j c)⁻¹ * ((phase (oneFactors k hk) j c)⁻¹ * y.2.2.1 j) = _
      rw [VaryingRecords.oneFactors_phase, inv_one, one_mul]
      rfl
    have hg : Continuous (Function.uncurry (fun p y => f (rotateRecord p (D y)))) :=
      f.continuous.comp (continuous_rotateRecord.comp
        (continuous_fst.prodMk (hD.comp continuous_snd)))
    have hleft := integral_moving_test hp (eventually_probability w hN ht) hg
      (L := ∫ y, f (D y) ∂(M t : Measure (Record k)))
      (by
        simp only [rotateRecord_one]
        exact continuous_test_limit hlim ht (f.continuous.comp hD))
    simp only [hrot] at hleft
    have hright := (cutoff_ratio (atTop_cast hN) ht').mul
      (continuous_test_limit hlim ht' (hE.continuous_indicator f.continuous))
    have heq := tendsto_nhds_unique ((cutoff_ratio (atTop_cast hN) ht).mul hleft)
      ((hright.const_mul (c : ℝ)).congr fun l =>
        (finite_dilate_test (w l) c (by exact_mod_cast hpos l) ht f f.continuous).symm)
    rw [one_mul, one_mul, integral_indicator hE.1.measurableSet] at heq
    rw [integral_map hD.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_smul_measure]
    simpa [Q, smul_eq_mul] using heq
  have hmass : Q E = (c : ℝ≥0∞)⁻¹ := by
    apply ENNReal.eq_inv_of_mul_eq_one_left
    have hu := congrArg (fun μ : Measure (Record k) => μ univ) hscale
    rw [Measure.map_apply hD.measurable MeasurableSet.univ, preimage_univ, measure_univ,
      Measure.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ,
      univ_inter] at hu
    simpa only [mul_comm] using hu.symm
  change Measure.map D (M t : Measure (Record k)) = ProbabilityTheory.cond Q E
  rw [ProbabilityTheory.cond, hmass, inv_inv]
  exact hscale

theorem inverse_on_prefixes : VaryingActionsSpec.inverseOnPrefixes := by
  intro k hk v N M hpos hN hlim hv t c ht
  dsimp only
  let D := dilate (oneFactors k hk) c
  let R := reverseDilation (oneFactors k hk) c
  let E : Set (Record k) := divisible c
  have hD : Continuous D := continuousActions.2 _ _
  have hR : Continuous (fun y : E => R y.val) :=
    (AffineInverseReadings.reverseDilation_regularity (oneFactors k hk) c).1
  have hleft : ∀ᵐ y ∂(M t : Measure (Record k)), R (D y) = y := by
    filter_upwards [ae_readings _ _ _ hN hlim t ht] with y hy
    let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
    apply Prod.ext
    · exact scaleTime_inv (c : ℝ) (Nat.cast_pos.mpr c.property) y.1
    apply Prod.ext
    · exact Function.leftInverse_invFun (ApDivision.image (c : ℕ)).2.1 y.2.1
    apply Prod.ext
    · funext j
      change phase (oneFactors k hk) j c *
        ((phase (oneFactors k hk) j c)⁻¹ * y.2.2.1 j) = y.2.2.1 j
      simp
    · funext j a b
      exact hy.2 j a c b
  refine ⟨hR, hleft, ?_⟩
  rw [← dilation_conditioned hk v N M hpos hN hlim hv t c ht]
  let G : Set E := {y | D (R y.val) = y.val}
  have hG : MeasurableSet G :=
    measurableSet_eq_fun (hD.measurable.comp hR.measurable) measurable_subtype_coe
  let A := Subtype.val '' G
  have hA : MeasurableSet A :=
    (MeasurableEmbedding.subtype_coe (clopen_divisible (k := k) c).1.measurableSet)
      |>.measurableSet_image' hG
  have ha : ∀ᵐ y ∂(M t : Measure (Record k)).map D, y ∈ A := by
    apply (ae_map_iff (μ := (M t : Measure (Record k))) hD.measurable.aemeasurable hA).2
    filter_upwards [hleft] with y hy
    have he : D y ∈ E :=
      AffineInverseReadings.dilate_mem_divisibility (oneFactors k hk) c y
    exact ⟨⟨D y, he⟩, congrArg D hy, rfl⟩
  filter_upwards [ha] with y hy
  obtain ⟨x, hx, rfl⟩ := hy
  exact hx

end

end ShiftLimits.Mixing.VaryingActions
