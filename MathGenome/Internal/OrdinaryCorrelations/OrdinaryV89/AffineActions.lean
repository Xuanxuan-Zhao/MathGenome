import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineActions
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.AffineRecords
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

open Filter MeasureTheory Set
open scoped Topology ENNReal ComplexConjugate NNReal BigOperators Uniformity

namespace OrdinaryV89.AffineActions

open AffineRecords AffineActionsSpec

noncomputable section

variable {k : ℕ}

private theorem scaleDenom_pos (r : ℝ) (hr : 0 < r) (x : unitInterval) :
    0 < 1 - (x : ℝ) + r * (x : ℝ) := by
  rcases lt_or_eq_of_le x.property.2 with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg hr.le x.property.1)
  · rw [h]
    simpa using hr

private theorem continuous_scaleTime (r : ℝ) (hr : 0 < r) :
    Continuous (scaleTime r hr) := by
  apply Continuous.subtype_mk
  exact (continuous_const.mul continuous_subtype_val).div
    ((continuous_const.sub continuous_subtype_val).add
      (continuous_const.mul continuous_subtype_val)) fun x => (scaleDenom_pos r hr x).ne'

theorem continuousActions : continuousActionsStatement := by
  constructor
  · intro k i
    refine continuous_fst.prodMk ((continuous_snd.fst.add continuous_const).prodMk
      (continuous_snd.snd.fst.prodMk ?_))
    exact continuous_pi fun j => continuous_pi fun a => continuous_pi fun b =>
      (continuous_apply _).comp ((continuous_apply a).comp
        ((continuous_apply j).comp continuous_snd.snd.snd))
  · intro k v c
    refine ((continuous_scaleTime _ _).comp continuous_fst).prodMk
      ((continuous_const.mul continuous_snd.fst).prodMk ((?_ : Continuous (fun y =>
        (dilate v c y).2.2.1)).prodMk ?_))
    · exact continuous_pi fun j =>
        continuous_const.mul ((continuous_apply j).comp continuous_snd.snd.fst)
    · exact continuous_pi fun j => continuous_pi fun a => continuous_pi fun b =>
        (continuous_apply b).comp ((continuous_apply (a * c)).comp
          ((continuous_apply j).comp continuous_snd.snd.snd))

private theorem shiftBy_add (i j : ℤ) (y : Record k) :
    shiftBy i (shiftBy j y) = shiftBy (i + j) y := by
  simp only [shiftBy]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · push_cast
    abel
  · funext l a b
    change y.2.2.2 l a _ = y.2.2.2 l a _
    apply congrArg (y.2.2.2 l a)
    ring

private theorem shiftBy_zero (y : Record k) : shiftBy 0 y = y := by
  rcases y with ⟨x,z,ζ,X⟩
  simp [shiftBy]

theorem shiftCoordinates : shiftCoordinatesStatement := by
  intro k
  refine ⟨?_, ?_, fun y => ⟨rfl, rfl, by simp [shift, shiftBy], rfl⟩⟩
  · intro y
    rw [shift, shiftBy_add, show (-1 : ℤ) + 1 = 0 by decide, shiftBy_zero]
  · intro y
    rw [shift, shiftBy_add, show (1 : ℤ) + -1 = 0 by decide, shiftBy_zero]

private theorem shift_iterate (n : ℕ) (y : Record k) :
    shift^[n] y = shiftBy (n : ℤ) y := by
  induction n generalizing y with
  | zero => simp [shiftBy_zero]
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih, shift, shiftBy_add, Nat.cast_succ, add_comm]

private theorem phase_mul (v : Factors k) (j : Fin k) (c d : ℕ+) :
    phase v j (c * d) = phase v j c * phase v j d := by
  apply Subtype.ext
  exact (v.completelyMultiplicative j).2 c d c.property d.property

private theorem phase_one (v : Factors k) (j : Fin k) : phase v j 1 = 1 := by
  apply Subtype.ext
  exact (v.completelyMultiplicative j).1

private theorem scaleTime_one (x : unitInterval) :
    scaleTime 1 one_pos x = x := by
  apply Subtype.ext
  change 1 * (x : ℝ) / (1 - (x : ℝ) + 1 * (x : ℝ)) = x
  rw [one_mul, show 1 - (x : ℝ) + (x : ℝ) = 1 by ring, div_one]

private theorem scaleTime_mul (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (x : unitInterval) :
    scaleTime r hr (scaleTime s hs x) = scaleTime (r * s) (mul_pos hr hs) x := by
  apply Subtype.ext
  change r * (s * (x : ℝ) / (1 - (x : ℝ) + s * (x : ℝ))) /
    (1 - s * (x : ℝ) / (1 - (x : ℝ) + s * (x : ℝ)) +
      r * (s * (x : ℝ) / (1 - (x : ℝ) + s * (x : ℝ)))) = _
  have h₁ := (scaleDenom_pos s hs x).ne'
  have h₂ := (scaleDenom_pos (r*s) (mul_pos hr hs) x).ne'
  have h₃ := (scaleDenom_pos r hr (scaleTime s hs x)).ne'
  change _ = r * s * (x : ℝ) / (1 - (x : ℝ) + r * s * (x : ℝ))
  change 1 - s * (x : ℝ) / (1 - (x : ℝ) + s * (x : ℝ)) +
    r * (s * (x : ℝ) / (1 - (x : ℝ) + s * (x : ℝ))) ≠ 0 at h₃
  apply (div_eq_div_iff h₃ h₂).2
  field_simp
  ring

private theorem time_scaleTime (r : ℝ) (hr : 0 < r) (x : unitInterval)
    (hx : (x : ℝ) < 1) :
    ((scaleTime r hr x : unitInterval) : ℝ) / (1 - (scaleTime r hr x : ℝ)) =
      r * ((x : ℝ) / (1 - (x : ℝ))) := by
  let q := 1 - (x : ℝ) + r * (x : ℝ)
  have hq : q ≠ 0 := (scaleDenom_pos r hr x).ne'
  have hx' := (sub_pos.mpr hx).ne'
  change (r * (x : ℝ) / q) / (1 - r * (x : ℝ) / q) = _
  have h : 1 - r * (x : ℝ) / q = (1 - (x : ℝ)) / q := by
    field_simp
    dsimp [q]
    ring
  rw [h, div_div_div_cancel_right₀ hq]
  ring

theorem dilationCoordinates : dilationCoordinatesStatement := by
  intro k v
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext y
    rcases y with ⟨x,z,ζ,X⟩
    simp [dilate, scaleTime_one, phase_one]
  · intro c d
    funext y
    simp only [Function.comp_apply, dilate]
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · have h : ((↑(c * d) : ℕ) : ℝ) = (c : ℝ) * (d : ℝ) := by
        exact Nat.cast_mul _ _
      simpa only [h] using scaleTime_mul (c : ℝ) (d : ℝ) _ _ y.1
    · simp [Nat.cast_mul, mul_assoc]
    · funext j
      simp [phase_mul, mul_assoc, mul_comm]
    · funext j a b
      simp [mul_assoc]
  · intro c
    funext y
    simp only [Function.comp_apply, shift_iterate, shift, shiftBy, dilate]
    refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
    · push_cast
      ring
    · funext j a b
      change y.2.2.2 j (a * c) _ = y.2.2.2 j (a * c) _
      apply congrArg (y.2.2.2 j (a * c))
      push_cast
      simp
  · intro c y hy
    have hr : (0 : ℝ) < c := Nat.cast_pos.mpr c.property
    refine ⟨?_, time_scaleTime c hr y.1 hy.2, rfl⟩
    change 0 < (c : ℝ) * (y.1 : ℝ) / (1 - (y.1 : ℝ) + (c : ℝ) * (y.1 : ℝ)) ∧ _ < 1
    exact ⟨div_pos (mul_pos hr hy.1) (scaleDenom_pos _ hr _),
      (div_lt_one (scaleDenom_pos _ hr _)).mpr (by linarith [hy.2])⟩

private theorem prefix_card (x : ℝ) : (prefixIndices x).card = ⌊x⌋₊ := by
  simp [prefixIndices, LocalUniformity.initialSegment, Nat.card_Icc]

private theorem uniformOn_finset_eq {P : Finset ℕ} :
    ProbabilityTheory.uniformOn (P : Set ℕ) =
      (P.card : ℝ≥0∞)⁻¹ • ∑ n ∈ P, Measure.dirac n := by
  classical
  ext A hA
  rw [ProbabilityTheory.uniformOn, ProbabilityTheory.cond_apply P.measurableSet,
    Measure.count_apply_finset, Measure.smul_apply, smul_eq_mul]
  congr 1
  have he : (P : Set ℕ) ∩ A = ↑(P.filter (· ∈ A)) := by ext n; simp
  rw [he, Measure.count_apply_finset, Measure.finsetSum_apply]
  simp [Measure.dirac_apply' _ hA, Set.indicator_apply]

private theorem integral_finiteLaw (v : Factors k) (N t : ℝ)
    (f : Record k → ℝ) (hf : Continuous f) :
    (∫ y, f y ∂finiteLaw v N t) = (⌊4 * t * N⌋₊ : ℝ)⁻¹ *
      ∑ n ∈ prefixIndices (4 * t * N), ∫ ζ, f (sample v N n ζ) ∂phaseLaw k := by
  let P := prefixIndices (4 * t * N)
  have : IsFiniteMeasure (ProbabilityTheory.uniformOn (P : Set ℕ)) := inferInstance
  unfold finiteLaw
  rw [integral_map (measurable_sample v N).aemeasurable hf.measurable.aestronglyMeasurable]
  let F : BoundedContinuousFunction (Record k) ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
  have hsample : Integrable (fun p : ℕ × Phases k => f (sample v N p.1 p.2))
      ((ProbabilityTheory.uniformOn (P : Set ℕ)).prod (phaseLaw k)) := by
    exact .of_bound ((hf.measurable.comp (measurable_sample v N)).aestronglyMeasurable)
      ‖F‖ (ae_of_all _ fun p => F.norm_coe_le_norm (sample v N p.1 p.2))
  rw [integral_prod _ hsample, uniformOn_finset_eq, integral_smul_measure, integral_finsetSum_measure]
  · simp [P, prefix_card, smul_eq_mul, integral_dirac]
  · intro n hn
    exact integrable_dirac (by simp)

private theorem clopen_divisible (c : ℕ+) : IsClopen (divisible (k := k) c) := by
  let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  exact ⟨isClosed_singleton.preimage ((ProfiniteInt.continuous_residue c).comp continuous_snd.fst),
    (isOpen_discrete ({0} : Set (ZMod (c : ℕ)))).preimage
      ((ProfiniteInt.continuous_residue c).comp continuous_snd.fst)⟩

private theorem mem_divisible_sample (v : Factors k) (N : ℝ) (n : ℕ)
    (ζ : Phases k) (c : ℕ+) :
    sample v N n ζ ∈ divisible c ↔ (c : ℕ) ∣ n := by
  let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  change ProfiniteInt.residue (c : ℕ) (n : ProfiniteInt) = 0 ↔ _
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

private def rotate (v : Factors k) (c : ℕ+) (ζ : Phases k) : Phases k :=
  fun j => (phase v j c)⁻¹ * ζ j

private theorem rotate_preserves (v : Factors k) (c : ℕ+) :
    MeasurePreserving (rotate v c) (phaseLaw k) (phaseLaw k) := by
  have : Measure.IsMulLeftInvariant circleLaw := by unfold circleLaw; infer_instance
  have h (j : Fin k) :=
    measurePreserving_mul_left circleLaw (phase v j c)⁻¹
  have (j : Fin k) : SigmaFinite (Measure.map
      (fun x : Circle => (phase v j c)⁻¹ * x) circleLaw) := by
    rw [(h j).map_eq]
    infer_instance
  refine ⟨measurable_pi_iff.mpr fun j => (h j).measurable.comp (measurable_pi_apply j), ?_⟩
  unfold rotate phaseLaw
  rw [Measure.pi_map_pi (fun j => (h j).measurable.aemeasurable)]
  congr 1
  funext j
  exact (h j).map_eq

private theorem dilate_sample (v : Factors k) (c : ℕ+) {N : ℝ} (hN : 0 < N)
    (n : ℕ) (ζ : Phases k) :
    dilate v c (sample v N n ζ) = sample v N ((c : ℕ) * n) (rotate v c ζ) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext rfl ?_))
  · apply Subtype.ext
    let x : ℝ := (n : ℝ) / (4 * N)
    have hx : 0 ≤ x := by dsimp [x]; positivity
    have hc : (0 : ℝ) < c := Nat.cast_pos.mpr c.property
    have hx' : 0 ≤ (c : ℝ) * x := mul_nonneg hc.le hx
    have hcast : (((c : ℕ) * n : ℕ) : ℝ) / (4 * N) = (c : ℝ) * x := by
      push_cast
      dsimp [x]
      ring
    change (c : ℝ) * ((Real.toNNReal x : ℝ) / (1 + Real.toNNReal x)) /
        (1 - (Real.toNNReal x : ℝ) / (1 + Real.toNNReal x) +
          (c : ℝ) * ((Real.toNNReal x : ℝ) / (1 + Real.toNNReal x))) =
      (Real.toNNReal ((((c : ℕ) * n : ℕ) : ℝ) / (4 * N)) : ℝ) / _
    rw [hcast, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hx']
    have h₁ : (1 + x) ≠ 0 := by positivity
    have h₂ : (1 + (c : ℝ) * x) ≠ 0 := by positivity
    have h₃ : 1 - x / (1 + x) + (c : ℝ) * (x / (1+x)) =
        (1 + (c : ℝ) * x) / (1 + x) := by
      field_simp
      ring
    rw [h₃, ← mul_div_assoc, div_div_div_cancel_right₀ h₁]
  · exact (Nat.cast_mul _ _).symm
  · funext j a b
    apply Subtype.ext
    change (ζ j : ℂ) * conj (v.seq j ((a : ℕ) * (c : ℕ))) *
      zeroExtend (v.seq j) (↑((a : ℕ) * (c : ℕ)) * (n : ℤ) + b) =
      ((phase v j c)⁻¹ * ζ j : Circle).val * conj (v.seq j a) *
        zeroExtend (v.seq j) ((a : ℕ) * (((c : ℕ) * n : ℕ) : ℤ) + b)
    rw [(v.completelyMultiplicative j).2 a c a.property c.property,
      map_mul, Circle.coe_mul, Circle.coe_inv_eq_conj]
    push_cast
    simp only [mul_assoc, phase]
    ring

private theorem prefix_filter_dvd (c : ℕ+) (x : ℝ) :
    (prefixIndices ((c : ℝ) * x)).filter (fun n => (c : ℕ) ∣ n) =
      (prefixIndices x).image (fun n => (c : ℕ) * n) := by
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr c.property
  ext n
  simp only [Finset.mem_filter, Finset.mem_image]
  rw [show n ∈ prefixIndices ((c : ℝ) * x) ↔ _ from mem_prefixIndices _ _]
  simp_rw [show ∀ m : ℕ, m ∈ prefixIndices x ↔ _ from mem_prefixIndices x]
  constructor
  · rintro ⟨⟨hn, hbound⟩, m, rfl⟩
    refine ⟨m, ⟨Nat.pos_of_ne_zero (fun h => by simp [h] at hn), ?_⟩, rfl⟩
    rw [Nat.cast_mul] at hbound
    exact le_of_mul_le_mul_left hbound hc
  · rintro ⟨m, ⟨hm, hbound⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos c.property hm, by
      rw [Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left hbound hc.le⟩, dvd_mul_right _ _⟩

private theorem integral_rotate (v : Factors k) (c : ℕ+) (g : Phases k → ℝ) :
    (∫ ζ, g (rotate v c ζ) ∂phaseLaw k) = ∫ ζ, g ζ ∂phaseLaw k := by
  have he : MeasurableEmbedding (rotate v c) :=
    measurableEmbedding_mulLeft (fun j : Fin k => (phase v j c)⁻¹)
  exact (rotate_preserves v c).integral_comp he g

private theorem integral_dilate_sample (v : Factors k) (c : ℕ+) {N : ℝ}
    (hN : 0 < N) (n : ℕ) (f : Record k → ℝ) :
    (∫ ζ, f (dilate v c (sample v N n ζ)) ∂phaseLaw k) =
      ∫ ζ, f (sample v N ((c : ℕ) * n) ζ) ∂phaseLaw k := by
  calc
    _ = ∫ ζ, f (sample v N ((c : ℕ) * n) (rotate v c ζ)) ∂phaseLaw k :=
      integral_congr_ae (ae_of_all _ fun ζ => congrArg f (dilate_sample v c hN n ζ))
    _ = _ := integral_rotate v c (fun ζ => f (sample v N ((c : ℕ) * n) ζ))

private theorem integral_indicator_sample (v : Factors k) (N : ℝ) (c : ℕ+)
    (f : Record k → ℝ) (n : ℕ) :
    (∫ ζ, (divisible c).indicator f (sample v N n ζ) ∂phaseLaw k) =
      if (c : ℕ) ∣ n then ∫ ζ, f (sample v N n ζ) ∂phaseLaw k else 0 := by
  split_ifs with hd
  · apply integral_congr_ae
    exact ae_of_all _ fun ζ => indicator_of_mem ((mem_divisible_sample v N n ζ c).2 hd) _
  · calc
      _ = ∫ _ζ : Phases k, (0 : ℝ) ∂phaseLaw k := by
        apply integral_congr_ae
        exact ae_of_all _ fun ζ => indicator_of_notMem
          (fun h => hd ((mem_divisible_sample v N n ζ c).1 h)) _
      _ = 0 := by simp

private theorem realCutoff_integral_finiteLaw (v : Factors k) (N t : ℝ)
    (f : Record k → ℝ) (hf : Continuous f) :
    ((⌊4 * t * N⌋₊ : ℝ) / (4 * t * N)) * (∫ y, f y ∂finiteLaw v N t) =
      (4 * t * N)⁻¹ *
        ∑ n ∈ prefixIndices (4 * t * N), ∫ ζ, f (sample v N n ζ) ∂phaseLaw k := by
  rw [integral_finiteLaw v N t f hf]
  let x := 4 * t * N
  let g (n : ℕ) := ∫ ζ, f (sample v N n ζ) ∂phaseLaw k
  change ((⌊x⌋₊ : ℝ) / x) * ((⌊x⌋₊ : ℝ)⁻¹ * ∑ n ∈ prefixIndices x, g n) =
    x⁻¹ * ∑ n ∈ prefixIndices x, g n
  by_cases hx : ⌊x⌋₊ = 0
  · have hp : prefixIndices x = ∅ := Finset.card_eq_zero.mp ((prefix_card x).trans hx)
    simp [hp]
  · have hn : (⌊x⌋₊ : ℝ) ≠ 0 := by exact_mod_cast hx
    rw [div_eq_mul_inv, mul_comm (⌊x⌋₊ : ℝ) x⁻¹, mul_assoc, ← mul_assoc (⌊x⌋₊ : ℝ),
      mul_inv_cancel₀ hn, one_mul]

private theorem finite_dilate_test (v : Factors k) (c : ℕ+) {N t : ℝ}
    (hN : 0 < N) (ht : 0 < t) (f : Record k → ℝ) (hf : Continuous f) :
    ((⌊4 * t * N⌋₊ : ℝ) / (4 * t * N)) *
        (∫ y, f (dilate v c y) ∂finiteLaw v N t) =
      (c : ℝ) * (((⌊4 * ((c : ℝ) * t) * N⌋₊ : ℝ) / (4 * ((c : ℝ) * t) * N)) *
        (∫ y, (divisible c).indicator f y ∂finiteLaw v N ((c : ℝ) * t))) := by
  classical
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr c.property
  rw [realCutoff_integral_finiteLaw v N t (fun y => f (dilate v c y))
      (hf.comp (continuousActions.2 v c)),
    realCutoff_integral_finiteLaw v N _ _ ((clopen_divisible c).continuous_indicator hf)]
  have hscale : 4 * ((c : ℝ) * t) * N = (c : ℝ) * (4 * t * N) := by ring
  have hs : (c : ℝ) * ((c : ℝ) * (4 * t * N))⁻¹ = (4 * t * N)⁻¹ := by
    rw [mul_inv_rev]
    field_simp
  rw [hscale, ← mul_assoc, hs]
  congr 1
  simp_rw [integral_indicator_sample v N c f]
  rw [← Finset.sum_filter, prefix_filter_dvd]
  rw [Finset.sum_image (g := fun n : ℕ => (c : ℕ) * n)
    (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left c.property h)]
  exact Finset.sum_congr rfl fun n _ => integral_dilate_sample v c hN n f

private theorem cutoff_tendsto {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun l => 4 * t * N l) atTop atTop :=
  hN.const_mul_atTop (by positivity)

private theorem cutoff_ratio {N : ℕ → ℝ} (hN : Tendsto N atTop atTop)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun l => (⌊4 * t * N l⌋₊ : ℝ) / (4 * t * N l)) atTop (𝓝 1) :=
  tendsto_nat_floor_div_atTop.comp (cutoff_tendsto hN ht)

theorem dilationLaw : dilationLawStatement := by
  intro k v N M hlim _hMarginal t c ht
  let E : Set (Record k) := divisible c
  have ht' : 0 < (c : ℝ) * t := mul_pos (Nat.cast_pos.mpr c.property) ht
  have hD := continuousActions.2 v c
  have : IsFiniteMeasure (Measure.map (dilate v c) (M t : Measure (Record k))) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ((c : ℝ≥0∞) • (M ((c : ℝ) * t) : Measure (Record k)).restrict E) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf := f.continuous
  have hg : Continuous (E.indicator f) := (clopen_divisible c).continuous_indicator hf
  have hleft := (cutoff_ratio hlim.2.1 ht).mul (hlim.2.2 t ht _ (hf.comp hD))
  have hright := ((cutoff_ratio hlim.2.1 ht').mul
    (hlim.2.2 ((c : ℝ) * t) ht' _ hg)).const_mul (c : ℝ)
  have heq := tendsto_nhds_unique hleft
    (hright.congr fun l => (finite_dilate_test v c (hlim.1 l) ht f hf).symm)
  rw [one_mul, one_mul, integral_indicator (clopen_divisible (k := k) c).1.measurableSet] at heq
  rw [integral_map hD.measurable.aemeasurable hf.measurable.aestronglyMeasurable,
    integral_smul_measure]
  simpa [E, smul_eq_mul] using heq

theorem dilationConditioned : dilationConditionedStatement := by
  intro k v N M hlim hMarginal t c ht
  have ht' : 0 < (c : ℝ) * t := mul_pos (Nat.cast_pos.mpr c.property) ht
  let Q : Measure (Record k) := M ((c : ℝ) * t)
  let : NeZero (c : ℕ) := ⟨c.property.ne'⟩
  let A : Set ProfiniteInt := {z | ProfiniteInt.residue (c : ℕ) z = 0}
  have hA : MeasurableSet A :=
    (isClosed_singleton.preimage (ProfiniteInt.continuous_residue (c : ℕ))).measurableSet
  have hmass : Q (divisible c) = (c : ℝ≥0∞)⁻¹ := by
    calc
      Q (divisible c) = Measure.map (fun y : Record k => y.2.1) Q A :=
        (Measure.map_apply continuous_snd.fst.measurable hA).symm
      _ = _ := by
        rw [show Measure.map (fun y : Record k => y.2.1) Q = ProfiniteInt.haar from
          hMarginal _ ht']
        exact ProfiniteInt.haar_residue_mass c 0
  rw [ProbabilityTheory.cond, hmass, inv_inv]
  exact dilationLaw v N M hlim hMarginal t c ht

private theorem shift_sample_snd (v : Factors k) (N : ℝ) (n : ℕ) (ζ : Phases k) :
    (shift (sample v N n ζ)).2 = (sample v N (n + 1) ζ).2 := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · change (n : ProfiniteInt) + (1 : ℤ) = ((n + 1 : ℕ) : ProfiniteInt)
    push_cast
    rfl
  · funext j a b
    apply Subtype.ext
    change (ζ j : ℂ) * conj (v.seq j a) *
      zeroExtend (v.seq j) ((a : ℕ) * (n : ℤ) + (b + (a : ℕ) * 1)) =
        (ζ j : ℂ) * conj (v.seq j a) *
          zeroExtend (v.seq j) ((a : ℕ) * ((n + 1 : ℕ) : ℤ) + b)
    push_cast
    congr 2
    ring

private theorem sample_time_distance (v : Factors k) {N : ℝ} (hN : 0 < N)
    (n : ℕ) (ζ : Phases k) :
    dist (sample v N n ζ).1 (sample v N (n + 1) ζ).1 ≤ (4 * N)⁻¹ := by
  let x : ℝ := (n : ℝ) / (4 * N)
  let h : ℝ := (4 * N)⁻¹
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hh : 0 ≤ h := by dsimp [h]; positivity
  have hz : 0 ≤ x + h := add_nonneg hx hh
  have hnext : ((n + 1 : ℕ) : ℝ) / (4 * N) = x + h := by
    simp [x, h, Nat.cast_add, add_div, one_div]
  change |(Real.toNNReal x : ℝ) / (1 + Real.toNNReal x) -
    (Real.toNNReal (((n + 1 : ℕ) : ℝ) / (4 * N)) : ℝ) / _| ≤ h
  rw [hnext, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hz]
  have he : x / (1 + x) - (x + h) / (1 + (x + h)) =
      -(h / ((1 + x) * (1 + (x + h)))) := by
    field_simp
    ring
  rw [he, abs_neg, abs_of_nonneg (by positivity)]
  exact div_le_self hh (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))

private theorem continuous_time_test (f : BoundedContinuousFunction (Record k) ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ x y : Record k,
      x.2 = y.2 → dist x.1 y.1 < δ → ‖f x - f y‖ < ε := by
  have hU : {p : Record k × Record k | dist (f p.1) (f p.2) < ε} ∈ 𝓤 (Record k) :=
    CompactSpace.uniformContinuous_of_continuous f.continuous (Metric.uniformity_basis_dist.mem_iff.mpr
      ⟨ε, hε, Subset.rfl⟩)
  obtain ⟨U, hU, V, hV, hsub⟩ := entourageProd_subset hU
  obtain ⟨δ, hδ, hδU⟩ := Metric.uniformity_basis_dist.mem_iff.mp hU
  refine ⟨δ, hδ, ?_⟩
  intro x y hxy hd
  have he := hsub (show (x, y) ∈ entourageProd U V from
    ⟨hδU hd, hxy ▸ refl_mem_uniformity hV⟩)
  simpa only [Set.mem_ofPred_eq, dist_eq_norm] using he

private theorem sample_integrable (v : Factors k) (N : ℝ) (n : ℕ)
    (f : BoundedContinuousFunction (Record k) ℝ) :
    Integrable (fun ζ => f (sample v N n ζ)) (phaseLaw k) := by
  apply Integrable.of_bound _ ‖f‖ (ae_of_all _ fun ζ => f.norm_coe_le_norm _)
  exact (f.continuous.measurable.comp ((measurable_sample v N).comp
    (measurable_const.prodMk measurable_id))).aestronglyMeasurable

private theorem prefix_sum_shift_sub (g : ℕ → ℝ) (x : ℝ) :
    (∑ n ∈ prefixIndices x, g (n + 1)) - ∑ n ∈ prefixIndices x, g n =
      g (⌊x⌋₊ + 1) - g 1 := by
  have hp : prefixIndices x = (Finset.range ⌊x⌋₊).image (fun n => n + 1) := by
    ext n
    simp only [prefixIndices, LocalUniformity.initialSegment, Finset.mem_Icc,
      Finset.mem_image, Finset.mem_range]
    constructor
    · intro hn
      exact ⟨n - 1, by omega, by omega⟩
    · rintro ⟨m, hm, rfl⟩
      omega
  rw [hp]
  rw [Finset.sum_image (g := fun n : ℕ => n + 1) (fun i _ j _ h => Nat.add_right_cancel h),
    Finset.sum_image (g := fun n : ℕ => n + 1) (fun i _ j _ h => Nat.add_right_cancel h)]
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_range_sub (fun n => g (n+1)) _

private theorem finite_shift_test_bound (v : Factors k) {N t : ℝ} (hN : 0 < N)
    (f : BoundedContinuousFunction (Record k) ℝ) {ε δ : ℝ} (hε : 0 ≤ ε)
    (hδ : ∀ x y : Record k, x.2 = y.2 → dist x.1 y.1 < δ → ‖f x - f y‖ < ε)
    (hsmall : (4 * N)⁻¹ < δ) :
    ‖(∫ y, f (shift y) ∂finiteLaw v N t) - ∫ y, f y ∂finiteLaw v N t‖ ≤
      ε + 2 * ‖f‖ * (⌊4 * t * N⌋₊ : ℝ)⁻¹ := by
  let x := 4 * t * N
  let F := BoundedContinuousFunction.mkOfCompact
    (⟨fun y => f (shift y), f.continuous.comp (continuousActions.1 k 1)⟩ :
      ContinuousMap (Record k) ℝ)
  let p (n : ℕ) := ∫ ζ, f (shift (sample v N n ζ)) ∂phaseLaw k
  let q (n : ℕ) := ∫ ζ, f (sample v N n ζ) ∂phaseLaw k
  have hdiff (n : ℕ) : ‖p n - q (n+1)‖ ≤ ε := by
    change ‖(∫ ζ, f (shift (sample v N n ζ)) ∂phaseLaw k) -
      ∫ ζ, f (sample v N (n+1) ζ) ∂phaseLaw k‖ ≤ ε
    have hpInt : Integrable (fun ζ => f (shift (sample v N n ζ))) (phaseLaw k) :=
      sample_integrable v N n F
    rw [← integral_sub hpInt (sample_integrable v N (n+1) f)]
    refine (norm_integral_le_of_norm_le_const (C := ε) (ae_of_all _ fun ζ => ?_)).trans_eq (by simp)
    exact (hδ _ _ (shift_sample_snd v N n ζ)
      ((sample_time_distance v hN n ζ).trans_lt hsmall)).le
  have hq (n : ℕ) : ‖q n‖ ≤ ‖f‖ :=
    (norm_integral_le_of_norm_le_const
      (ae_of_all _ fun ζ => f.norm_coe_le_norm (sample v N n ζ))).trans_eq (by simp)
  have hend : ‖q (⌊x⌋₊ + 1) - q 1‖ ≤ 2 * ‖f‖ := by
    calc
      _ ≤ ‖q (⌊x⌋₊ + 1)‖ + ‖q 1‖ := norm_sub_le _ _
      _ ≤ _ := by linarith [hq (⌊x⌋₊ + 1), hq 1]
  rw [integral_finiteLaw v N t (fun y => f (shift y))
      (f.continuous.comp (continuousActions.1 k 1)),
    integral_finiteLaw v N t f f.continuous]
  change ‖(⌊x⌋₊ : ℝ)⁻¹ * (∑ n ∈ prefixIndices x, p n) -
      (⌊x⌋₊ : ℝ)⁻¹ * (∑ n ∈ prefixIndices x, q n)‖ ≤ _
  have hsplit :
      (∑ n ∈ prefixIndices x, p n) - ∑ n ∈ prefixIndices x, q n =
        (∑ n ∈ prefixIndices x, (p n - q (n+1))) + (q (⌊x⌋₊ + 1) - q 1) := by
    rw [← prefix_sum_shift_sub q x, Finset.sum_sub_distrib]
    ring
  rw [← mul_sub, hsplit, norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ (⌊x⌋₊ : ℝ)⁻¹)]
  have hsum : ‖∑ n ∈ prefixIndices x, (p n - q (n+1))‖ ≤ (⌊x⌋₊ : ℝ) * ε := by
    calc
      _ ≤ ∑ n ∈ prefixIndices x, ‖p n - q (n+1)‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ prefixIndices x, ε := Finset.sum_le_sum fun n _ => hdiff n
      _ = _ := by simp [prefix_card]
  apply (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hsum hend))
    (by positivity : 0 ≤ (⌊x⌋₊ : ℝ)⁻¹)).trans
  change (⌊x⌋₊ : ℝ)⁻¹ * ((⌊x⌋₊ : ℝ) * ε + 2 * ‖f‖) ≤
    ε + 2 * ‖f‖ * (⌊x⌋₊ : ℝ)⁻¹
  by_cases h : ⌊x⌋₊ = 0
  · simpa [h] using hε
  · have h' : (⌊x⌋₊ : ℝ) ≠ 0 := by exact_mod_cast h
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h', one_mul, mul_comm (⌊x⌋₊ : ℝ)⁻¹]

theorem shiftPreserves : shiftPreservesStatement := by
  intro k v N M hlim t ht
  have hS : Continuous (shift : Record k → Record k) := continuousActions.1 k 1
  have : IsFiniteMeasure (Measure.map (shift : Record k → Record k) (M t : Measure (Record k))) :=
    Measure.isFiniteMeasure_map _ _
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map hS.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
  have hzero : Tendsto (fun l => ‖(∫ y, f (shift y) ∂finiteLaw v (N l) t) -
      ∫ y, f y ∂finiteLaw v (N l) t‖) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, htest⟩ := continuous_time_test f (half_pos hε)
    have hN := tendsto_inv_atTop_zero.comp (hlim.2.1.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
    have hfloor : Tendsto (fun l => (⌊4 * t * N l⌋₊ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_nat_floor_atTop.comp (cutoff_tendsto hlim.2.1 ht))
    have hend : Tendsto (fun l => 2 * ‖f‖ * (⌊4 * t * N l⌋₊ : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp hfloor).const_mul (2 * ‖f‖)
    filter_upwards [(tendsto_order.1 hN).2 δ hδ,
        (tendsto_order.1 hend).2 (ε / 2) (half_pos hε)] with l hl hl'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (finite_shift_test_bound v (hlim.1 l) f (half_pos hε).le htest hl).trans_lt (by linarith)
  have hlimit := ((hlim.2.2 t ht _ (f.continuous.comp hS)).sub
    (hlim.2.2 t ht _ f.continuous)).norm
  exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hlimit hzero))

end

end OrdinaryV89.AffineActions
