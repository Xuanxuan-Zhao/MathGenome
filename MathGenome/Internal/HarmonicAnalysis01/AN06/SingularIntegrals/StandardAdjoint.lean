import MathGenome.Internal.HarmonicAnalysis01.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.StandardAdjoint
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # The Hilbert adjoint of a standard kernel -/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace AN06.SingularIntegrals

open AN06.Fourier (Euclidean)

noncomputable section

/-- Conjugate the kernel and exchange its two arguments. -/
abbrev adjointKernel {d : ℕ} (K : Kernel d) : Kernel d :=
  Specs.AN06.SingularIntegrals.adjointKernel K

@[simp]
theorem adjointKernel_apply {d : ℕ} (K : Kernel d) (x y : Euclidean d) :
    adjointKernel K x y = star (K y x) := rfl

theorem adjointKernel_measurable {d : ℕ} {K : Kernel d}
    (hK : KernelMeasurable K) : KernelMeasurable (adjointKernel K) := by
  rw [kernelMeasurable_iff] at hK ⊢
  have h := continuous_star.measurable.comp (hK.comp measurable_swap)
  convert h using 1
  funext z
  by_cases hz : z.1 = z.2
  · simp [Function.uncurry, Specs.AN06.SingularIntegrals.zeroDiagonal, hz]
  · simp [Function.uncurry, Specs.AN06.SingularIntegrals.zeroDiagonal, hz, Ne.symm hz]

theorem adjointKernel_size {d : ℕ} {K : Kernel d} {A : ℝ≥0}
    (hK : KernelSize K A) : KernelSize (adjointKernel K) A := by
  intro x y hxy
  simpa only [adjointKernel_apply, norm_star, norm_sub_rev y x] using hK y x hxy.symm

theorem adjointKernel_firstRegularity {d : ℕ} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hK : KernelSecondRegularity K α A) : KernelFirstRegularity (adjointKernel K) α A := by
  intro x y x' hxy hsep
  have h := hK y x x' hxy.symm (by rwa [norm_sub_rev y x])
  simpa only [adjointKernel_apply, ← star_sub, norm_star, norm_sub_rev y x] using h

theorem adjointKernel_secondRegularity {d : ℕ} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (hK : KernelFirstRegularity K α A) : KernelSecondRegularity (adjointKernel K) α A := by
  intro x y y' hxy hsep
  have h := hK y x y' hxy.symm (by rwa [norm_sub_rev y x])
  simpa only [adjointKernel_apply, ← star_sub, norm_star, norm_sub_rev y x] using h

/-- The adjoint integrand is absolutely integrable on the product of two
disjoint compact sets, by a uniform bound on the kernel there. -/
private theorem integrable_adjoint_on_product {d : ℕ} {K : Kernel d} {A : ℝ≥0}
    (hK : Measurable (Function.uncurry K)) (hsize : KernelSize K A)
    {b : Euclidean d → ℂ} {S E : Set (Euclidean d)}
    (hb : IntegrableOn b S volume) (hS : IsCompact S) (hE : IsCompact E)
    (hdis : Disjoint S E) :
    Integrable (Function.uncurry (fun x y => adjointKernel K x y * b y))
      ((volume.restrict E).prod (volume.restrict S)) := by
  obtain ⟨r, hr, hsep⟩ := Metric.exists_pos_forall_lt_edist hS hE.isClosed hdis
  let C : ℝ := (A : ℝ) / (r : ℝ) ^ d
  have hbound (x : Euclidean d) (hx : x ∈ E) (y : Euclidean d) (hy : y ∈ S) :
      ‖K y x‖ ≤ C := by
    have hr' : (r : ℝ) < ‖y - x‖ := by
      rw [← dist_eq_norm, dist_edist]
      exact (ENNReal.toReal_lt_toReal ENNReal.coe_ne_top (edist_ne_top y x)).2 (hsep y hy x hx)
    calc
      ‖K y x‖ ≤ (A : ℝ) / ‖y - x‖ ^ d := hsize y x (fun h => Set.disjoint_left.mp hdis hy (h ▸ hx))
      _ ≤ C := div_le_div_of_nonneg_left A.coe_nonneg (pow_pos (NNReal.coe_pos.mpr hr) _)
        (pow_le_pow_left₀ r.coe_nonneg hr'.le _)
  let : IsFiniteMeasure (volume.restrict E) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using hE.measure_lt_top⟩
  have hC : Integrable (fun _ : Euclidean d => C) (volume.restrict E) := integrable_const C
  have hm : Measurable (Function.uncurry (adjointKernel K)) :=
    continuous_star.measurable.comp (hK.comp measurable_swap)
  refine (hC.mul_prod hb.norm).mono' (hm.aestronglyMeasurable.mul
    hb.aestronglyMeasurable.comp_snd) ?_
  have hmem : ∀ᵐ z ∂(volume.restrict E).prod (volume.restrict S), z ∈ E ×ˢ S :=
    (Measure.ae_prod_mem_iff_ae_ae_mem (hE.measurableSet.prod hS.measurableSet)).2 <| by
      filter_upwards [ae_restrict_mem hE.measurableSet] with x hx
      filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
      exact ⟨hx, hy⟩
  filter_upwards [hmem] with z hz
  change ‖star (K z.2 z.1) * b z.2‖ ≤ C * ‖b z.2‖
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_right (hbound z.1 hz.1 z.2 hz.2) (norm_nonneg _)

/-- Indicator tests identify the adjoint almost everywhere on a compact
set disjoint from the input support. -/
private theorem adjoint_representation_on_compact {d : ℕ} {T : Operator d}
    {K : Kernel d} {A : ℝ≥0} (hK : Measurable (Function.uncurry K))
    (hsize : KernelSize K A) (hoff : OffSupport T K)
    (b : Euclidean d → ℂ) (h2 : MemLp b 2 volume) {S E : Set (Euclidean d)}
    (hS : IsCompact S) (hE : IsCompact E) (hdis : Disjoint S E)
    (hb0 : ∀ᵐ y ∂volume, y ∉ S → b y = 0) :
    (fun x => T.adjoint (h2.toLp b) x) =ᵐ[volume.restrict E]
      (fun x => ∫ y, adjointKernel K x y * b y ∂volume) := by
  have hb : IntegrableOn b S volume :=
    (integrableOn_Lp_of_measure_ne_top (h2.toLp b) (by norm_num) hS.measure_lt_top.ne).congr
      (ae_restrict_of_ae h2.coeFn_toLp)
  let F : Euclidean d → ℂ := fun x => ∫ y in S, adjointKernel K x y * b y ∂volume
  have hInt := integrable_adjoint_on_product hK hsize hb hS hE hdis
  have hFi : IntegrableOn F E volume := hInt.integral_prod_left
  have hPair (s : Set (Euclidean d)) (hs : MeasurableSet s) (hsE : s ⊆ E) :
      (∫ x in s, T.adjoint (h2.toLp b) x ∂volume) = ∫ x in s, F x ∂volume := by
    have hsf : volume s ≠ ∞ := ((measure_mono hsE).trans_lt hE.measure_lt_top).ne
    let g := indicatorConstLp 2 hs hsf (1 : ℂ)
    have hg : MemLp (s.indicator (fun _ => (1 : ℂ))) 2 volume :=
      memLp_indicator_const 2 hs.nullMeasurableSet 1 (.inr hsf)
    have hTg := hoff _ hg E hE
      (Eventually.of_forall fun _ hy => indicator_of_notMem (fun h => hy (hsE h)) _)
    change ∀ᵐ y ∂volume, y ∉ E → T g y = ∫ x, K y x * s.indicator (fun _ => (1 : ℂ)) x at hTg
    have hInner := T.adjoint_inner_right g (h2.toLp b)
    rw [L2.inner_indicatorConstLp_eq_setIntegral_inner ℂ _ hs 1 hsf, L2.inner_def] at hInner
    have hIntegral : (∫ x in s, T.adjoint (h2.toLp b) x ∂volume) =
        ∫ y, star (T g y) * (h2.toLp b) y ∂volume := by
      simpa only [RCLike.inner_apply, starRingEnd_apply, star_one, mul_one, one_mul, mul_comm]
        using hInner
    have hInt' := hInt.mono_measure (Measure.prod_mono
      (Measure.restrict_mono hsE le_rfl) le_rfl)
    calc
      (∫ x in s, T.adjoint (h2.toLp b) x ∂volume) =
          ∫ y, star (T g y) * (h2.toLp b) y ∂volume := hIntegral
      _ = ∫ y in S, star (T g y) * b y ∂volume := by
        rw [← integral_indicator hS.measurableSet]
        apply integral_congr_ae
        filter_upwards [h2.coeFn_toLp, hb0] with y hy hy0
        rw [hy]
        by_cases hyS : y ∈ S
        · rw [indicator_of_mem hyS]
        · rw [indicator_of_notMem hyS, hy0 hyS, mul_zero]
      _ = ∫ y in S, ∫ x in s, adjointKernel K x y * b y ∂volume ∂volume := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hTg, ae_restrict_mem hS.measurableSet] with y hy hyS
        rw [hy (Set.disjoint_left.mp hdis hyS), integral_mul_const]
        simp only [adjointKernel_apply]
        apply congrArg (fun z : ℂ => z * b y)
        have hIndicator : (∫ x, K y x * s.indicator (fun _ => (1 : ℂ)) x ∂volume) =
            ∫ x in s, K y x ∂volume := by
          rw [← integral_indicator hs]
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            by_cases hx : x ∈ s <;> simp [hx]
        rw [hIndicator]
        exact (integral_conj (f := fun x => K y x)).symm
      _ = ∫ x in s, F x ∂volume := (integral_integral_swap hInt').symm
  have hTf : IntegrableOn (fun x => T.adjoint (h2.toLp b) x) E volume :=
    integrableOn_Lp_of_measure_ne_top _ (by norm_num) hE.measure_lt_top.ne
  have heq : (fun x => T.adjoint (h2.toLp b) x) =ᵐ[volume.restrict E] F := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ hTf hFi
    intro s hs _
    rw [Measure.restrict_restrict hs]
    exact hPair (s ∩ E) (hs.inter hE.measurableSet) inter_subset_right
  refine heq.trans (ae_of_all _ fun x => ?_)
  rw [show F x = ∫ y in S, adjointKernel K x y * b y ∂volume from rfl,
    ← integral_indicator hS.measurableSet]
  apply integral_congr_ae
  filter_upwards [hb0] with y hy
  by_cases hyS : y ∈ S
  · rw [indicator_of_mem hyS]
  · rw [indicator_of_notMem hyS, hy hyS, mul_zero]

/-- The size estimate and the off-support identity give the corresponding
off-support identity for the Hilbert adjoint. -/
theorem offSupport_adjoint {d : ℕ} {T : Operator d} {K : Kernel d} {A : ℝ≥0}
    (hK : KernelMeasurable K) (hsize : KernelSize K A) (hoff : OffSupport T K) :
    OffSupport T.adjoint (adjointKernel K) := by
  let L := zeroDiagonal K
  have hLK : ∀ x y, x ≠ y → L x y = K x y :=
    fun x y hxy => ite_eq_right hxy
  have hLm := (kernelMeasurable_iff K).1 hK
  have hLs : KernelSize L A := fun x y hxy => hLK x y hxy ▸ hsize x y hxy
  have hLo := (offSupport_congr T hLK).2 hoff
  apply (offSupport_congr T.adjoint
    (K := adjointKernel L) (L := adjointKernel K)
    (fun x y hxy => congrArg star (hLK y x hxy.symm))).1
  intro b h2 S hS hb0
  let U := (Sᶜ : Set (Euclidean d))
  let : LocallyCompactSpace U := hS.isClosed.isOpen_compl.locallyCompactSpace
  let E : ℕ → Set (Euclidean d) := fun n => Subtype.val '' compactCovering U n
  have hE (n : ℕ) : IsCompact (E n) :=
    (isCompact_compactCovering U n).image continuous_subtype_val
  have hdis (n : ℕ) : Disjoint S (E n) := by
    apply Set.disjoint_left.mpr
    rintro x hx ⟨y, _, rfl⟩
    exact y.property hx
  have hcover : ⋃ n, E n = Sᶜ := by
    simp only [E, ← image_iUnion, iUnion_compactCovering, image_univ, Subtype.range_coe, U]
  apply (ae_restrict_iff' hS.measurableSet.compl).mp
  change (fun x => T.adjoint (h2.toLp b) x) =ᵐ[volume.restrict Sᶜ]
    (fun x => ∫ y, adjointKernel L x y * b y ∂volume)
  rw [← hcover, ae_eq_restrict_iUnion_iff]
  intro n
  exact adjoint_representation_on_compact hLm hLs hLo b h2 hS (hE n) (hdis n) hb0

/-- The standard-kernel assumptions hold for the Hilbert adjoint with the
same constants and the two Hölder estimates exchanged. -/
theorem standardKernel_adjoint {d : ℕ} {T : Operator d} {K : Kernel d} {α : ℝ} {A : ℝ≥0}
    (h : StandardKernel T K α A) : StandardKernel T.adjoint (adjointKernel K) α A :=
  ⟨adjointKernel_measurable h.measurable, offSupport_adjoint h.measurable h.size h.offSupport,
    h.alpha_pos, h.alpha_le_one, adjointKernel_size h.size,
    adjointKernel_firstRegularity h.secondRegularity,
    adjointKernel_secondRegularity h.firstRegularity⟩

end

end AN06.SingularIntegrals
