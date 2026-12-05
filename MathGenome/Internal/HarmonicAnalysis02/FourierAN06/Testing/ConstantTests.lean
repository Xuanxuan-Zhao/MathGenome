import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.FormData
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ConstantTests
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! # Constant-test actions of standard kernel forms -/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace FourierAN06.Testing

open Specs.AN06.SingularIntegrals

noncomputable section

variable {d : ℕ}

private abbrev prodVolume (d : ℕ) : Measure (Euclidean d × Euclidean d) :=
  (volume : Measure (Euclidean d)).prod volume

private theorem measurable_zeroDiagonal (T : StandardKernelForm d) :
    Measurable (uncurry (zeroDiagonal T.kernel)) := by
  classical
  let off : Set (Euclidean d × Euclidean d) := {z | z.1 ≠ z.2}
  have hoff : MeasurableSet off := (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  apply measurable_of_restrict_of_restrict_compl hoff
  · have h : off.domRestrict (uncurry (zeroDiagonal T.kernel)) =
        (fun z : off => T.kernel z.val.1 z.val.2) := by
      funext z
      exact ite_eq_right z.property
    rw [h]
    exact T.measurable
  · have h : offᶜ.domRestrict (uncurry (zeroDiagonal T.kernel)) =
        (fun _ : (offᶜ : Set (Euclidean d × Euclidean d)) => (0 : ℂ)) := by
      funext z
      exact ite_eq_left (not_not.mp z.property)
    rw [h]
    exact measurable_const

private theorem test_integrable (f : Test d) : Integrable (f : Euclidean d → ℂ) volume :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

private theorem integral_star {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : X → ℂ) : (∫ x, star (f x) ∂μ) = star (∫ x, f x ∂μ) :=
  integral_conj

private theorem pairing_zeroDiagonal (T : StandardKernelForm d) {f g : Test d}
    (h : SeparatedSupports f g) :
    kernelPairing T.kernel f g = kernelPairing (zeroDiagonal T.kernel) f g := by
  simp only [kernelPairing, Specs.FourierAN06.Testing.kernelPairing]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  by_cases hxy : x = y
  · subst y
    by_cases hf : f x = 0
    · simp [hf]
    · have hg : g x = 0 := by
        by_contra hne
        exact Set.disjoint_left.mp h (subset_tsupport _ hf) (subset_tsupport _ hne)
      simp [hg]
  · simp [zeroDiagonal, hxy]

private theorem integrable_kernel_pairing (T : StandardKernelForm d) {f g : Test d}
    (h : SeparatedSupports f g) :
    Integrable (fun z : Euclidean d × Euclidean d =>
      zeroDiagonal T.kernel z.1 z.2 * f z.2 * star (g z.1)) (prodVolume d) := by
  obtain ⟨ε, hε, hdist⟩ := exists_pos_forall_lt_edist g.hasCompactSupport
    f.hasCompactSupport.isClosed h.symm
  let C : ℝ := (T.kernelConstant : ℝ) / (ε : ℝ) ^ d
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmeas : Measurable (fun z : Euclidean d × Euclidean d =>
      zeroDiagonal T.kernel z.1 z.2 * f z.2 * star (g z.1)) :=
    ((measurable_zeroDiagonal T).mul (f.continuous.measurable.comp measurable_snd)).mul
      (continuous_star.measurable.comp (g.continuous.measurable.comp measurable_fst))
  have hb : Integrable (fun z : Euclidean d × Euclidean d => C * (‖g z.1‖ * ‖f z.2‖))
      (prodVolume d) :=
    (((test_integrable g).norm.smul_prod (test_integrable f).norm).const_mul C)
  refine hb.mono' hmeas.aestronglyMeasurable (.of_forall ?_)
  intro ⟨x, y⟩
  by_cases hx : g x = 0
  · simp [hx]
  by_cases hy : f y = 0
  · simp [hy]
  have hxy := hdist x (subset_tsupport _ hx) y (subset_tsupport _ hy)
  have he : (ε : ℝ) < ‖x - y‖ := by
    rw [edist_dist, dist_eq_norm, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff_of_nonneg ε.coe_nonneg] at hxy
    exact hxy
  have hne : x ≠ y := by
    intro heq
    subst y
    simp at he
  have hsize : ‖T.kernel x y‖ ≤ C := by
    refine (T.size x y hne).trans ?_
    exact div_le_div_of_nonneg_left T.kernelConstant.coe_nonneg
      (pow_pos (NNReal.coe_pos.mpr hε) _) (pow_le_pow_left₀ ε.coe_nonneg he.le _)
  simp only [zeroDiagonal, ite_eq_right hne, norm_mul, norm_star]
  calc
    ‖T.kernel x y‖ * ‖f y‖ * ‖g x‖ ≤ C * ‖f y‖ * ‖g x‖ := by gcongr
    _ = C * (‖g x‖ * ‖f y‖) := by ring

/-- The adjoint form with its conjugate transposed kernel. -/
def standardKernelAdjoint (T : StandardKernelForm d) : StandardKernelForm d where
  toTestForm := T.toTestForm.adjoint
  dimension_pos := T.dimension_pos
  kernel x y := star (T.kernel y x)
  α := T.α
  kernelConstant := T.kernelConstant
  alpha_pos := T.alpha_pos
  alpha_le_one := T.alpha_le_one
  measurable := by
    let swapOff : {z : Euclidean d × Euclidean d // z.1 ≠ z.2} →
        {z : Euclidean d × Euclidean d // z.1 ≠ z.2} :=
      fun z => ⟨z.val.swap, Ne.symm z.property⟩
    have hs : Measurable swapOff :=
      (measurable_swap.comp measurable_subtype_coe).subtype_mk
    exact continuous_star.measurable.comp (T.measurable.comp hs)
  size := by
    intro x y hxy
    simpa only [norm_star, norm_sub_rev y x] using T.size y x hxy.symm
  firstRegularity := by
    intro x y x' hxy hdist
    rw [← star_sub, norm_star, norm_sub_rev x y]
    exact T.secondRegularity y x x' hxy.symm (by rwa [norm_sub_rev y x])
  secondRegularity := by
    intro x y y' hxy hdist
    rw [← star_sub, norm_star, norm_sub_rev x y]
    exact T.firstRegularity y x y' hxy.symm (by rwa [norm_sub_rev y x])
  representation := by
    intro f g h
    change star (T g f) = kernelPairing (fun x y => star (T.kernel y x)) f g
    rw [T.representation g f h.symm]
    change star (kernelPairing T.kernel g f) = _
    rw [pairing_zeroDiagonal T h.symm]
    simp only [kernelPairing, Specs.FourierAN06.Testing.kernelPairing]
    rw [integral_integral_swap (integrable_kernel_pairing T h.symm)]
    simp_rw [← integral_star]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    by_cases he : x = y
    · subst y
      by_cases hf : f x = 0
      · simp [hf]
      · have hg : g x = 0 := by
          by_contra hn
          exact Set.disjoint_left.mp h (subset_tsupport _ hf) (subset_tsupport _ hn)
        simp [hg]
    · simp only [zeroDiagonal, ite_eq_right (Ne.symm he), star_mul, star_star]
      ring

theorem adjointStandardKernelForm : Specs.FourierAN06.Testing.adjointStandardKernelFormType :=
  fun T => ⟨standardKernelAdjoint T, rfl, fun _ _ => rfl, rfl, rfl⟩

theorem existsIntegralOneTest : Specs.FourierAN06.Testing.existsIntegralOneTestType := by
  intro d
  let b : ContDiffBump (0 : Euclidean d) := ⟨1, 2, by norm_num, by norm_num⟩
  let f : Test d := scaleCutoff (referenceCutoff d) 1
  have hf (x : Euclidean d) : f x = (b x : ℂ) := by
    rw [show f = scaleCutoff (referenceCutoff d) 1 from rfl, scaleCutoff_apply _ one_ne_zero]
    simp only [inv_one, one_smul]
    rfl
  have hb : (0 : ℝ) < ∫ x, b x ∂volume := by
    apply b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero b.hasCompactSupport
      (fun x => b.nonneg)
    exact (b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)).trans_ne one_ne_zero
  have hi : testIntegral f ≠ 0 := by
    rw [testIntegral_apply, integral_congr_ae (.of_forall hf), integral_complex_ofReal]
    exact_mod_cast hb.ne'
  exact ⟨(testIntegral f)⁻¹ • f, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hi]⟩

private def meanZeroProjection (u : Test d) (hu : testIntegral u = 1) :
    Test d →ₗ[ℂ] meanZeroTests d where
  toFun f := ⟨f - testIntegral f • u, by
    change testIntegral (f - testIntegral f • u) = 0
    simp only [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]⟩
  map_add' f g := by
    apply Subtype.ext
    change f + g - testIntegral (f + g) • u = (f - testIntegral f • u) + (g - testIntegral g • u)
    rw [map_add, add_smul]
    abel
  map_smul' c f := by
    apply Subtype.ext
    change c • f - testIntegral (c • f) • u = c • (f - testIntegral f • u)
    simp [smul_sub, smul_smul, smul_eq_mul]

theorem distributionDifferenceConstant :
    Specs.FourierAN06.Testing.distributionDifferenceConstantType := by
  intro d A B
  constructor
  · intro h
    obtain ⟨u, hu⟩ := existsIntegralOneTest d
    use A u - B u
    intro f
    have hp := h (meanZeroProjection u hu f)
    change A (f - testIntegral f • u) = B (f - testIntegral f • u) at hp
    simp only [map_sub, map_smulₛₗ, starRingEnd_apply, smul_eq_mul] at hp
    linear_combination hp
  · rintro ⟨c, hc⟩ h
    have hz : testIntegral h.val = 0 := h.property
    apply sub_eq_zero.mp
    simpa [hz] using hc h.val

private theorem scaleCutoff_eventually_eq_one (χ : Cutoff d) (s : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ x : Euclidean d, ‖x‖ ≤ s → scaleCutoff χ R x = 1 := by
  obtain ⟨ε, hε, heq⟩ := Metric.mem_nhds_iff.mp χ.property
  filter_upwards [eventually_ge_atTop (max 1 (s / ε + 1))] with R hR
  have hRp : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hs : s / ε + 1 ≤ R := (le_max_right _ _).trans hR
  intro x hx
  have hmem : R⁻¹ • x ∈ ball (0 : Euclidean d) ε := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp),
      inv_mul_eq_div, div_lt_iff₀ hRp]
    have h' : s / ε < R := by linarith
    have h'' := (div_lt_iff₀ hε).mp h'
    linarith
  have hv := heq hmem
  change χ.val (R⁻¹ • x) = 1 at hv
  rw [scaleCutoff_apply χ hRp.ne', hv, Complex.ofReal_one]

private theorem scaleCutoff_norm_le (χ : Cutoff d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℝ) (x : Euclidean d), ‖scaleCutoff χ R x‖ ≤ C := by
  obtain ⟨C, hC⟩ := χ.val.continuous.bounded_above_of_compact_support χ.val.hasCompactSupport
  have hn := (norm_nonneg _).trans (hC 0)
  refine ⟨C, hn, ?_⟩
  intro R x
  by_cases hR : R = 0
  · simpa [hR, Specs.FourierAN06.Testing.scaleCutoff] using hn
  · simpa only [scaleCutoff_apply χ hR, Complex.norm_real] using hC (R⁻¹ • x)

private theorem separated_of_eq_on_ball {f g : Test d} {r : ℝ} (hr : 0 < r)
    (hg : ∀ x ∈ tsupport (g : Euclidean d → ℂ), ‖x‖ ≤ r)
    (hf : ∀ x : Euclidean d, ‖x‖ ≤ 2 * r → f x = 0) :
    SeparatedSupports f g := by
  have hsub : tsupport (f : Euclidean d → ℂ) ⊆ (ball (0 : Euclidean d) (2 * r))ᶜ :=
    closure_minimal (by
      intro x hx hx'
      exact hx (hf x (mem_ball_zero_iff.mp hx').le)) isOpen_ball.isClosed_compl
  exact Set.disjoint_left.mpr fun x hx hx' =>
    hsub hx (mem_ball_zero_iff.mpr (lt_of_le_of_lt (hg x hx') (by linarith)))

private def decay (d : ℕ) (α r : ℝ) (y : Euclidean d) : ℝ :=
  if 2 * r < ‖y‖ then ‖y‖ ^ (-(d + α)) else 0

private theorem decay_nonneg (α r : ℝ) (y : Euclidean d) : 0 ≤ decay d α r y := by
  unfold decay
  split <;> positivity

private theorem decay_integrable (hd : 0 < d) {α r : ℝ} (hα : 0 < α) (hr : 0 < r) :
    Integrable (decay d α r) volume := by
  have hdim : Module.finrank ℝ (Euclidean d) = d := finrank_euclideanSpace_fin
  let : Nontrivial (Euclidean d) := Module.nontrivial_of_finrank_pos (R := ℝ) (by rwa [hdim])
  apply (integrable_fun_norm_addHaar (volume : Measure (Euclidean d))
    (f := fun t : ℝ => if 2 * r < t then t ^ (-((d : ℝ) + α)) else 0)).mpr
  rw [hdim]
  have hI : IntegrableOn (fun t : ℝ => t ^ (-1 - α)) (Ioi (2 * r)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) (by positivity)
  have hJ := (integrable_indicator_iff measurableSet_Ioi).2 hI
  refine hJ.integrableOn.congr_fun ?_ measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  by_cases hb : 2 * r < t
  · have hn : (1 : ℕ) ≤ d := hd
    simp only [indicator_of_mem (mem_Ioi.mpr hb), ite_eq_left hb, smul_eq_mul]
    rw [← Real.rpow_natCast, ← Real.rpow_add ht', Nat.cast_sub hn, Nat.cast_one]
    congr 1
    ring
  · simp [hb]

private def tailKernel (T : StandardKernelForm d) (r : ℝ) (x y : Euclidean d) : ℂ :=
  if ‖x‖ ≤ r ∧ 2 * r < ‖y‖ then zeroDiagonal T.kernel x y - zeroDiagonal T.kernel 0 y else 0

private theorem measurable_tailKernel (T : StandardKernelForm d) (r : ℝ) :
    Measurable (uncurry (tailKernel T r)) := by
  have hm := measurable_zeroDiagonal T
  have h0 : Measurable (fun z : Euclidean d × Euclidean d => zeroDiagonal T.kernel 0 z.2) :=
    hm.comp (measurable_const.prodMk measurable_snd)
  have hx : MeasurableSet {z : Euclidean d × Euclidean d | ‖z.1‖ ≤ r} :=
    measurableSet_le (measurable_fst.norm) measurable_const
  have hy : MeasurableSet {z : Euclidean d × Euclidean d | 2 * r < ‖z.2‖} :=
    measurableSet_lt measurable_const (measurable_snd.norm)
  exact (hm.sub h0).ite (hx.inter hy) measurable_const

private theorem tailKernel_bound (T : StandardKernelForm d) {r : ℝ} (hr : 0 < r)
    (x y : Euclidean d) :
    ‖tailKernel T r x y‖ ≤ ((T.kernelConstant : ℝ) * r ^ T.α) * decay d T.α r y := by
  have hc : 0 ≤ (T.kernelConstant : ℝ) * r ^ T.α := by positivity
  by_cases h : ‖x‖ ≤ r ∧ 2 * r < ‖y‖
  · have hy : 0 < ‖y‖ := by linarith [h.2]
    have hy0 : (0 : Euclidean d) ≠ y := by
      intro heq
      simp [← heq] at hy
    have hxy : x ≠ y := by
      intro heq
      rw [heq] at h
      linarith [h.1, h.2]
    have hδ : 2 * ‖(0 : Euclidean d) - x‖ ≤ ‖(0 : Euclidean d) - y‖ := by
      simp only [zero_sub, norm_neg]
      linarith [h.1, h.2]
    have hb := T.firstRegularity 0 y x hy0 hδ
    simp only [zero_sub, norm_neg] at hb
    rw [tailKernel, ite_eq_left h, zeroDiagonal, zeroDiagonal, ite_eq_right hxy, ite_eq_right hy0,
      norm_sub_rev, decay, ite_eq_left h.2, Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h.1 T.alpha_pos.le)
        T.kernelConstant.coe_nonneg) (by positivity))
  · simp only [tailKernel, ite_eq_right h, norm_zero]
    exact mul_nonneg hc (decay_nonneg _ _ _)

private def tailIntegrand (T : StandardKernelForm d) (r : ℝ) (v : Euclidean d → ℂ)
    (g : Test d) (z : Euclidean d × Euclidean d) : ℂ :=
  tailKernel T r z.1 z.2 * v z.2 * star (g z.1)

private theorem measurable_tailIntegrand (T : StandardKernelForm d) (r : ℝ)
    {v : Euclidean d → ℂ} (hv : Measurable v) (g : Test d) :
    Measurable (tailIntegrand T r v g) :=
  ((measurable_tailKernel T r).mul (hv.comp measurable_snd)).mul
    (continuous_star.measurable.comp (g.continuous.measurable.comp measurable_fst))

private theorem tailIntegrand_bound (T : StandardKernelForm d) {r : ℝ} (hr : 0 < r)
    {v : Euclidean d → ℂ} {C : ℝ} (hC : ∀ y, ‖v y‖ ≤ C) (g : Test d)
    (z : Euclidean d × Euclidean d) :
    ‖tailIntegrand T r v g z‖ ≤ ((T.kernelConstant : ℝ) * r ^ T.α * C) *
      (‖g z.1‖ * decay d T.α r z.2) := by
  simp only [tailIntegrand, norm_mul, norm_star]
  calc
    _ ≤ (((T.kernelConstant : ℝ) * r ^ T.α) * decay d T.α r z.2) * C * ‖g z.1‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (tailKernel_bound T hr _ _) (hC _) (norm_nonneg _)
          (by have := decay_nonneg (d := d) T.α r z.2; positivity)) (norm_nonneg _)
    _ = _ := by ring

private theorem tailBound_integrable (T : StandardKernelForm d) {r : ℝ} (hr : 0 < r)
    (C : ℝ) (g : Test d) :
    Integrable (fun z : Euclidean d × Euclidean d =>
      ((T.kernelConstant : ℝ) * r ^ T.α * C) * (‖g z.1‖ * decay d T.α r z.2)) (prodVolume d) :=
  ((test_integrable g).norm.smul_prod (decay_integrable T.dimension_pos T.alpha_pos hr)).const_mul _

private theorem tailIntegrand_integrable (T : StandardKernelForm d) {r : ℝ} (hr : 0 < r)
    {v : Euclidean d → ℂ} (hv : Measurable v) {C : ℝ} (hC : ∀ y, ‖v y‖ ≤ C) (g : Test d) :
    Integrable (tailIntegrand T r v g) (prodVolume d) :=
  (tailBound_integrable T hr C g).mono' (measurable_tailIntegrand T r hv g).aestronglyMeasurable
    (.of_forall (tailIntegrand_bound T hr hC g))

private theorem form_eq_tail (T : StandardKernelForm d) {r : ℝ} (hr : 0 < r)
    (f : Test d) (g : meanZeroTests d)
    (hg : ∀ x ∈ tsupport (g.val : Euclidean d → ℂ), ‖x‖ ≤ r)
    (hf : ∀ x : Euclidean d, ‖x‖ ≤ 2 * r → f x = 0) :
    T f g.val = ∫ z, tailIntegrand T r f g.val z ∂prodVolume d := by
  have hs := separated_of_eq_on_ball hr hg hf
  let P : Euclidean d × Euclidean d → ℂ :=
    fun z => zeroDiagonal T.kernel z.1 z.2 * f z.2 * star (g.val z.1)
  let Q := tailIntegrand T r f g.val
  have hP : Integrable P (prodVolume d) := integrable_kernel_pairing T hs
  obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hQ : Integrable Q (prodVolume d) :=
    tailIntegrand_integrable T hr f.continuous.measurable hC g.val
  have hdiff (x y : Euclidean d) :
      P (x, y) - Q (x, y) = (zeroDiagonal T.kernel 0 y * f y) * star (g.val x) := by
    by_cases hy : 2 * r < ‖y‖
    · by_cases hx : g.val x = 0
      · simp [P, Q, tailIntegrand, hx]
      · have hx' := hg x (subset_tsupport _ hx)
        simp only [P, Q, tailIntegrand, tailKernel, hx', hy, and_self, ite_true]
        ring
    · simp [P, Q, tailIntegrand, hf y (le_of_not_gt hy)]
  have hcancel : (∫ z, P z - Q z ∂prodVolume d) = 0 := by
    change (∫ z, (P - Q) z ∂prodVolume d) = 0
    rw [integral_prod_symm _ (hP.sub hQ)]
    apply integral_eq_zero_of_ae
    refine .of_forall fun y => ?_
    change (∫ x, P (x, y) - Q (x, y) ∂volume) = 0
    simp_rw [hdiff, integral_const_mul, integral_star, ← testIntegral_apply]
    have hg0 : testIntegral g.val = 0 := g.property
    simp [hg0]
  rw [integral_sub hP hQ, sub_eq_zero] at hcancel
  change T f g.val = ∫ z, Q z ∂prodVolume d
  rw [T.representation f g.val hs]
  change kernelPairing T.kernel f g.val = _
  rw [pairing_zeroDiagonal T hs, ← hcancel]
  exact (integral_prod P hP).symm

private def tailRepresentative (T : StandardKernelForm d) (r : ℝ) (η : Test d)
    (x : Euclidean d) : ℂ :=
  ∫ y, tailKernel T r x y * (1 - η y) ∂volume

private theorem tailRepresentative_integrable (T : StandardKernelForm d) {r : ℝ} (hr : 0 < r)
    (η : Test d) : Integrable (tailRepresentative T r η) volume := by
  obtain ⟨C, hC⟩ := η.continuous.bounded_above_of_compact_support η.hasCompactSupport
  let D := (T.kernelConstant : ℝ) * r ^ T.α * (1 + C)
  have hm : Measurable (fun z : Euclidean d × Euclidean d =>
      tailKernel T r z.1 z.2 * (1 - η z.2)) :=
    (measurable_tailKernel T r).mul (measurable_const.sub (η.continuous.measurable.comp measurable_snd))
  have hmeas : StronglyMeasurable (tailRepresentative T r η) :=
    hm.stronglyMeasurable.integral_prod_right'
  have hi : Integrable (fun y => D * decay d T.α r y) volume :=
    (decay_integrable T.dimension_pos T.alpha_pos hr).const_mul D
  have hball : Integrable ((closedBall (0 : Euclidean d) r).indicator
      (fun _ => ∫ y, D * decay d T.α r y ∂volume)) volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall (0 : Euclidean d) r).measure_ne_top)
  apply hball.mono' hmeas.aestronglyMeasurable
  refine .of_forall fun x => ?_
  by_cases hx : ‖x‖ ≤ r
  · rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hx)]
    apply (norm_integral_le_integral_norm _).trans
    refine integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) hi (.of_forall fun y => ?_)
    change ‖tailKernel T r x y * (1 - η y)‖ ≤ D * decay d T.α r y
    rw [norm_mul]
    have hv : ‖1 - η y‖ ≤ 1 + C :=
      (norm_sub_le _ _).trans (by simpa using add_le_add_left (hC y) 1)
    unfold D
    rw [mul_right_comm]
    exact mul_le_mul (tailKernel_bound T hr x y) hv (norm_nonneg _)
      (mul_nonneg (by positivity) (decay_nonneg _ _ _))
  · rw [indicator_of_notMem (fun h => hx (mem_closedBall_zero_iff.mp h))]
    simp [tailRepresentative, tailKernel, hx]


/-- A single compact-scale decomposition works on all tests supported in a fixed ball.
The expression on the right does not depend on the cutoff taken to infinity. -/
private theorem tendsto_fixed_ball_pairing (T : StandardKernelForm d) {r : ℝ} (hr : 0 < r)
    (η : Test d) (hη : ∀ y : Euclidean d, ‖y‖ ≤ 2 * r → η y = 1)
    (g : meanZeroTests d) (hg : ∀ x ∈ tsupport (g.val : Euclidean d → ℂ), ‖x‖ ≤ r)
    (χ : Cutoff d) :
    HasConstantTestLimit T.toTestForm χ g
      (T η g.val + ∫ x, tailRepresentative T r η x * star (g.val x) ∂volume) := by
  obtain ⟨C, _, hC⟩ := scaleCutoff_norm_le χ
  obtain ⟨Cη, hCη⟩ := η.continuous.bounded_above_of_compact_support η.hasCompactSupport
  let v : ℝ → Euclidean d → ℂ := fun R y => scaleCutoff χ R y - η y
  let w : Euclidean d → ℂ := fun y => 1 - η y
  have hw : Measurable w := measurable_const.sub η.continuous.measurable
  have hconv : Tendsto (fun R : ℝ => ∫ z, tailIntegrand T r (v R) g.val z ∂prodVolume d)
      atTop (𝓝 (∫ z, tailIntegrand T r w g.val z ∂prodVolume d)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun R => (measurable_tailIntegrand T r
        ((scaleCutoff χ R).continuous.measurable.sub η.continuous.measurable) g.val).aestronglyMeasurable)
      (.of_forall fun R => .of_forall (tailIntegrand_bound T hr (C := C + Cη) ?_ g.val))
      (tailBound_integrable T hr (C + Cη) g.val) (.of_forall fun z => ?_)
    · intro y
      exact (norm_sub_le _ _).trans (add_le_add (hC R y) (hCη y))
    · apply tendsto_const_nhds.congr'
      filter_upwards [scaleCutoff_eventually_eq_one χ ‖z.2‖] with R hR
      simp only [v, w, tailIntegrand, hR z.2 le_rfl]
  have hw_bound (y : Euclidean d) : ‖w y‖ ≤ 1 + Cη :=
    (norm_sub_le _ _).trans (by simpa using add_le_add_left (hCη y) 1)
  rw [integral_prod _ (tailIntegrand_integrable T hr hw hw_bound g.val)] at hconv
  simp_rw [tailIntegrand, integral_mul_const] at hconv
  change Tendsto (fun R : ℝ => ∫ z, tailIntegrand T r (v R) g.val z ∂prodVolume d) atTop
    (𝓝 (∫ x, tailRepresentative T r η x * star (g.val x) ∂volume)) at hconv
  change Tendsto (fun R => T (scaleCutoff χ R) g.val) atTop _
  refine (tendsto_const_nhds.add hconv).congr' ?_
  filter_upwards [scaleCutoff_eventually_eq_one χ (2 * r)] with R hR
  let f := scaleCutoff χ R - η
  have hf : ∀ y : Euclidean d, ‖y‖ ≤ 2 * r → f y = 0 := by
    intro y hy
    change scaleCutoff χ R y - η y = 0
    rw [hR y hy, hη y hy, sub_self]
  change T η g.val + (∫ z, tailIntegrand T r f g.val z ∂prodVolume d) = T (scaleCutoff χ R) g.val
  rw [← form_eq_tail T hr f g hg hf, ← T.add_left]
  congr 1
  dsimp [f]
  abel

private theorem constantAction_eq_fixed_ball (T : StandardKernelForm d) {r : ℝ} (hr : 0 < r)
    (η : Test d) (hη : ∀ y : Euclidean d, ‖y‖ ≤ 2 * r → η y = 1)
    (g : meanZeroTests d) (hg : ∀ x ∈ tsupport (g.val : Euclidean d → ℂ), ‖x‖ ≤ r) :
    constantTestAction T.toTestForm g =
      T η g.val + ∫ x, tailRepresentative T r η x * star (g.val x) ∂volume :=
  (tendsto_fixed_ball_pairing T hr η hη g hg (referenceCutoff d)).limUnder_eq

private theorem hasConstantActionLimit (T : StandardKernelForm d) (χ : Cutoff d)
    (g : meanZeroTests d) :
    HasConstantTestLimit T.toTestForm χ g (constantTestAction T.toTestForm g) := by
  obtain ⟨r, hr, hg⟩ := g.val.hasCompactSupport.isBounded.exists_pos_norm_lt
  obtain ⟨R, hR⟩ := (scaleCutoff_eventually_eq_one (referenceCutoff d) (2 * r)).exists
  let η := scaleCutoff (referenceCutoff d) R
  have hg' : ∀ x ∈ tsupport (g.val : Euclidean d → ℂ), ‖x‖ ≤ r := fun x hx => (hg x hx).le
  rw [constantAction_eq_fixed_ball T hr η hR g hg']
  exact tendsto_fixed_ball_pairing T hr η hR g hg' χ

theorem constantTestLimits : Specs.FourierAN06.Testing.constantTestLimitsType := by
  intro d T χ g
  exact ⟨hasConstantActionLimit T χ g, hasConstantActionLimit (standardKernelAdjoint T) χ g⟩

theorem representsConstantTestIff : Specs.FourierAN06.Testing.representsConstantTestIffType := by
  intro d T b
  constructor
  · rintro ⟨hb, h⟩
    refine ⟨hb, fun χ g => ?_⟩
    rw [← h g]
    exact hasConstantActionLimit T χ g
  · rintro ⟨hb, h⟩
    exact ⟨hb, fun g => tendsto_nhds_unique (hasConstantActionLimit T (referenceCutoff d) g)
      (h (referenceCutoff d) g)⟩


/-- Cancellation modulo constants is vanishing against every mean-zero test. -/
theorem representsZeroIff (T : TestForm d) :
    RepresentsConstantTest T (0 : Euclidean d → ℂ) ↔
      ∀ g : meanZeroTests d, constantTestAction T g = 0 := by
  constructor
  · rintro ⟨_, h⟩ g
    simpa using h g
  · intro h
    exact ⟨locallyIntegrable_const 0, fun g => by simpa using h g⟩

private def constantActionSemilinear (T : StandardKernelForm d) :
    meanZeroTests d →ₗ⋆[ℂ] ℂ where
  toFun := constantTestAction T.toTestForm
  map_add' f g := by
    have hf := hasConstantActionLimit T (referenceCutoff d) f
    have hg := hasConstantActionLimit T (referenceCutoff d) g
    have hfg := hasConstantActionLimit T (referenceCutoff d) (f + g)
    change Tendsto (fun R => T (scaleCutoff (referenceCutoff d) R) (f.val + g.val)) atTop _ at hfg
    simp only [T.add_right] at hfg
    exact tendsto_nhds_unique hfg (hf.add hg)
  map_smul' c g := by
    have hg := hasConstantActionLimit T (referenceCutoff d) g
    have hcg := hasConstantActionLimit T (referenceCutoff d) (c • g)
    change Tendsto (fun R => T (scaleCutoff (referenceCutoff d) R) (c • g.val)) atTop _ at hcg
    simp only [T.smul_right] at hcg
    exact tendsto_nhds_unique hcg (tendsto_const_nhds.mul hg)

private theorem continuous_testIntegral : Continuous (testIntegral (d := d)) := by
  let L : Test d →L[ℂ] ℂ := TestFunction.integralAgainstBilinCLM
    (ContinuousLinearMap.mul ℂ ℂ) volume (fun _ : Euclidean d => (1 : ℂ))
  exact L.continuous.congr (fun f => by
    have hφ : LocallyIntegrableOn (fun _ : Euclidean d => (1 : ℂ)) Set.univ volume :=
      (locallyIntegrable_const _).locallyIntegrableOn _
    rw [testIntegral_apply, TestFunction.integralAgainstBilinCLM_eq_integral hφ]
    simp)

private theorem continuous_meanZeroProjection (u : Test d) (hu : testIntegral u = 1) :
    Continuous (meanZeroProjection u hu) := by
  have hsmul : Continuous (fun z : ℂ => z • u) := by
    have hre := Complex.continuous_re.smul (continuous_const (y := u))
    have him := Complex.continuous_im.smul (continuous_const (y := Complex.I • u))
    refine (hre.add him).congr (fun z => ?_)
    change z.re • u + z.im • (Complex.I • u) = z • u
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ) z.re,
      RCLike.real_smul_eq_coe_smul (K := ℂ) z.im]
    change (z.re : ℂ) • u + (z.im : ℂ) • (Complex.I • u) = z • u
    rw [← mul_smul, ← add_smul, Complex.re_add_im]
  exact (continuous_id.sub (hsmul.comp continuous_testIntegral)).subtype_mk _

private theorem continuous_integral_pairing {b : Euclidean d → ℂ} (hb : Integrable b volume) :
    Continuous (fun g : Test d => ∫ x, b x * star (g x) ∂volume) := by
  let L : Test d →L[ℂ] ℂ := TestFunction.integralAgainstBilinCLM
    (ContinuousLinearMap.mul ℂ ℂ) volume (fun x => star (b x))
  have hc : Integrable (fun x => star (b x)) volume :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hb
  refine (continuous_star.comp L.continuous).congr fun g => ?_
  change star (L g) = _
  have hφ : LocallyIntegrableOn (fun x => star (b x)) Set.univ volume :=
    hc.locallyIntegrable.locallyIntegrableOn _
  rw [TestFunction.integralAgainstBilinCLM_eq_integral hφ, ← integral_star]
  apply integral_congr_ae
  exact .of_forall fun x => by simp [star_mul, mul_comm]

private theorem continuous_extendedConstantAction (T : StandardKernelForm d)
    (u : Test d) (hu : testIntegral u = 1) :
    Continuous ((constantActionSemilinear T).comp (meanZeroProjection u hu)) := by
  let A := (constantActionSemilinear T).comp (meanZeroProjection u hu)
  let L : Test d →ₗ[ℂ] ℂ := (starLinearEquiv ℂ : ℂ ≃ₗ⋆[ℂ] ℂ).toLinearMap.comp A
  have hL : Continuous L := by
    rw [TestFunction.continuous_iff_continuous_comp]
    intro K hK
    obtain ⟨r, hr, hball⟩ := (K.isCompact.union u.hasCompactSupport).isBounded.exists_pos_norm_lt
    obtain ⟨R, hR⟩ := (scaleCutoff_eventually_eq_one (referenceCutoff d) (2 * r)).exists
    let η := scaleCutoff (referenceCutoff d) R
    have hc : Continuous (fun g : Test d =>
        T η g + ∫ x, tailRepresentative T r η x * star (g x) ∂volume) :=
      (T.continuous_right η).add (continuous_integral_pairing (tailRepresentative_integrable T hr η))
    let ι := TestFunction.ofSupportedInCLM ℂ (F := ℂ) (n := ⊤) hK
    have hproj : Continuous (fun f => (meanZeroProjection u hu (ι f)).val) :=
      continuous_subtype_val.comp ((continuous_meanZeroProjection u hu).comp ι.continuous)
    refine (continuous_star.comp (hc.comp hproj)).congr fun f => ?_
    let g := meanZeroProjection u hu (ι f)
    change star (T η g.val + ∫ x, tailRepresentative T r η x * star (g.val x) ∂volume) =
      star (constantTestAction T.toTestForm g)
    congr 1
    symm
    apply constantAction_eq_fixed_ball T hr η hR g
    intro x hx
    apply le_of_lt (hball x ?_)
    apply tsupport_sub (f : Euclidean d → ℂ) ((testIntegral (ι f)) • (u : Euclidean d → ℂ)) at hx
    rcases hx with hx | hx
    · exact Or.inl (f.tsupport_subset hx)
    · exact Or.inr (tsupport_smul_subset_right (fun _ => testIntegral (ι f)) u hx)
  exact (continuous_star.comp hL).congr (by intro f; change star (star (A f)) = A f; simp)

private def extendConstantAction (T : StandardKernelForm d) (u : Test d)
    (hu : testIntegral u = 1) : Test d →L⋆[ℂ] ℂ where
  toLinearMap := (constantActionSemilinear T).comp (meanZeroProjection u hu)
  cont := continuous_extendedConstantAction T u hu

theorem extendConstantTests : Specs.FourierAN06.Testing.extendConstantTestsType := by
  intro d T u hu
  exact ⟨extendConstantAction T u hu, extendConstantAction (standardKernelAdjoint T) u hu,
    fun _ => ⟨rfl, rfl⟩⟩

private def constantActionFunctional (T : StandardKernelForm d) (u : Test d)
    (hu : testIntegral u = 1) : meanZeroTests d →L⋆[ℂ] ℂ where
  toLinearMap := constantActionSemilinear T
  cont := ((extendConstantAction T u hu).continuous.comp continuous_subtype_val).congr (by
    intro g
    have hg : testIntegral g.val = 0 := g.property
    have hproj : meanZeroProjection u hu g.val = g := by
      apply Subtype.ext
      change g.val - testIntegral g.val • u = _
      rw [hg, zero_smul, sub_zero]
    change constantTestAction T.toTestForm (meanZeroProjection u hu g.val) =
      constantTestAction T.toTestForm g
    rw [hproj])

theorem constantTestFunctionals : Specs.FourierAN06.Testing.constantTestFunctionalsType := by
  intro d T
  obtain ⟨u, hu⟩ := existsIntegralOneTest d
  exact ⟨constantActionFunctional T u hu, constantActionFunctional (standardKernelAdjoint T) u hu,
    fun _ => ⟨rfl, rfl⟩⟩

end

end FourierAN06.Testing
