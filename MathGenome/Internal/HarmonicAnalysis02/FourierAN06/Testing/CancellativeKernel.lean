import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.CancellativeKernel
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ConstantTests
import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! # The cancellative kernel estimate -/

open Filter Function MeasureTheory Metric Set
open scoped BigOperators NNReal Topology

namespace FourierAN06.Testing

open Specs.AN06.SingularIntegrals (zeroDiagonal)
open Reproducing (IsNormalizedKernel)

noncomputable section

abbrev centeredDilate := @Specs.FourierAN06.Testing.centeredDilate

variable {d : ℕ}

theorem centeredDilate_apply (ψ : Reproducing.Kernel d) (hψ : HasCompactSupport ψ)
    {s : ℝ} (hs : s ≠ 0) (x u : Euclidean d) :
    centeredDilate ψ hψ s x u = Reproducing.scale ψ s (u - x) := by
  simp [centeredDilate, Specs.FourierAN06.Testing.centeredDilate, hs, Reproducing.scale]

private theorem centeredDilate_support (ψ : Reproducing.Kernel d)
    (hψ : IsNormalizedKernel ψ) {s : ℝ} (hs : 0 < s) (x : Euclidean d) :
    tsupport (centeredDilate ψ (Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ)
      s x : Euclidean d → ℂ) ⊆ closedBall x s := by
  apply closure_minimal _ isClosed_closedBall
  intro u hu
  by_contra hu'
  have hnorm : s < ‖u - x‖ := by
    rwa [mem_closedBall, dist_eq_norm, not_le] at hu'
  have hnot : s⁻¹ • (u - x) ∉ closedBall (0 : Euclidean d) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le),
      inv_mul_eq_div, not_le, lt_div_iff₀ hs, one_mul]
    exact hnorm
  have hz : ψ (s⁻¹ • (u - x)) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hmem => hnot (hψ.support hmem))
  exact hu (by simp [centeredDilate_apply _ _ hs.ne', Reproducing.scale, hz])

open private integral_scale_pair integral_norm_scale from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ReproducingKernels

private theorem centeredDilate_meanZero (ψ : Reproducing.Kernel d) (hψ : IsNormalizedKernel ψ)
    {s : ℝ} (hs : 0 < s) (x : Euclidean d) :
    centeredDilate ψ (Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ) s x ∈
      meanZeroTests d := by
  rw [mem_meanZeroTests]
  simp only [centeredDilate_apply _ _ hs.ne', integral_sub_right_eq_self]
  simpa using (integral_scale_pair ψ hs (fun _ => 1)).trans (by simpa using hψ.meanZero)

private theorem centeredDilate_integral_norm (ψ : Reproducing.Kernel d)
    (hψ : HasCompactSupport ψ) {s : ℝ} (hs : 0 < s) (x : Euclidean d) :
    (∫ u, ‖centeredDilate ψ hψ s x u‖) = ∫ u, ‖ψ u‖ := by
  simp only [centeredDilate_apply _ _ hs.ne']
  rw [integral_sub_right_eq_self (fun u => ‖Reproducing.scale ψ s u‖)]
  exact integral_norm_scale ψ hs

open private integral_star measurable_zeroDiagonal test_integrable pairing_zeroDiagonal integrable_kernel_pairing
  scaleCutoff_eventually_eq_one scaleCutoff_norm_le decay decay_integrable decay_nonneg
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Testing.ConstantTests

private abbrev formProdVolume (d : ℕ) : Measure (Euclidean d × Euclidean d) :=
  (volume : Measure (Euclidean d)).prod volume

private def centeredTailKernel (T : StandardKernelForm d) (x : Euclidean d) (s : ℝ)
    (u v : Euclidean d) : ℂ :=
  if ‖u - x‖ ≤ s ∧ 2 * s < ‖v - x‖ then
    zeroDiagonal T.kernel u v - zeroDiagonal T.kernel x v else 0

private theorem measurable_centeredTailKernel (T : StandardKernelForm d)
    (x : Euclidean d) (s : ℝ) :
    Measurable (uncurry (centeredTailKernel T x s)) := by
  have hm := measurable_zeroDiagonal T
  have hx : Measurable (fun z : Euclidean d × Euclidean d => zeroDiagonal T.kernel x z.2) :=
    hm.comp (measurable_const.prodMk measurable_snd)
  exact (hm.sub hx).ite
    ((measurableSet_le (measurable_fst.sub_const x).norm measurable_const).inter
      (measurableSet_lt measurable_const (measurable_snd.sub_const x).norm)) measurable_const

private theorem centeredTailKernel_bound (T : StandardKernelForm d) {s : ℝ} (hs : 0 < s)
    (x u v : Euclidean d) :
    ‖centeredTailKernel T x s u v‖ ≤
      ((T.kernelConstant : ℝ) * s ^ T.α) * decay d T.α s (v - x) := by
  by_cases h : ‖u - x‖ ≤ s ∧ 2 * s < ‖v - x‖
  · have hp : 0 < ‖v - x‖ := by linarith [h.2]
    have hxv : x ≠ v := by
      intro he
      simp [he] at hp
    have huv : u ≠ v := by
      intro he
      rw [he] at h
      linarith [h.1, h.2]
    have hδ : 2 * ‖x - u‖ ≤ ‖x - v‖ := by
      rw [norm_sub_rev x u, norm_sub_rev x v]
      linarith [h.1, h.2]
    have hb := T.firstRegularity x v u hxv hδ
    rw [norm_sub_rev x u, norm_sub_rev x v] at hb
    rw [centeredTailKernel, ite_eq_left h, zeroDiagonal, zeroDiagonal, ite_eq_right huv, ite_eq_right hxv,
      norm_sub_rev, decay, ite_eq_left h.2, Real.rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
    exact hb.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) h.1 T.alpha_pos.le) T.kernelConstant.coe_nonneg)
      (by positivity))
  · simp only [centeredTailKernel, ite_eq_right h, norm_zero]
    exact mul_nonneg (by positivity) (decay_nonneg _ _ _)

private def centeredTailIntegrand (T : StandardKernelForm d) (x : Euclidean d) (s : ℝ)
    (f : Euclidean d → ℂ) (g : Test d) (z : Euclidean d × Euclidean d) : ℂ :=
  centeredTailKernel T x s z.1 z.2 * f z.2 * star (g z.1)

private theorem measurable_centeredTailIntegrand (T : StandardKernelForm d)
    (x : Euclidean d) (s : ℝ) {f : Euclidean d → ℂ} (hf : Measurable f) (g : Test d) :
    Measurable (centeredTailIntegrand T x s f g) :=
  ((measurable_centeredTailKernel T x s).mul (hf.comp measurable_snd)).mul
    (continuous_star.measurable.comp (g.continuous.measurable.comp measurable_fst))

private theorem centeredTailIntegrand_bound (T : StandardKernelForm d)
    (x : Euclidean d) {s : ℝ} (hs : 0 < s) {f : Euclidean d → ℂ}
    (B : Euclidean d → ℝ) (hB : ∀ v, ‖f v‖ ≤ B v) (g : Test d) (z : Euclidean d × Euclidean d) :
    ‖centeredTailIntegrand T x s f g z‖ ≤
      ((T.kernelConstant : ℝ) * s ^ T.α) *
        (‖g z.1‖ * (decay d T.α s (z.2 - x) * B z.2)) := by
  simp only [centeredTailIntegrand, norm_mul, norm_star]
  calc
    _ ≤ (((T.kernelConstant : ℝ) * s ^ T.α) * decay d T.α s (z.2 - x)) * B z.2 *
        ‖g z.1‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul (centeredTailKernel_bound T hs x _ _) (hB _) (norm_nonneg _)
        (mul_nonneg (by positivity) (decay_nonneg _ _ _))) (norm_nonneg _)
    _ = _ := by ring

private theorem centeredTailBound_integrable (T : StandardKernelForm d)
    (x : Euclidean d) {s : ℝ} (hs : 0 < s) (B : ℝ) (g : Test d) :
    Integrable (fun z : Euclidean d × Euclidean d =>
      ((T.kernelConstant : ℝ) * s ^ T.α) * (‖g z.1‖ * (decay d T.α s (z.2 - x) * B)))
      (formProdVolume d) :=
  ((test_integrable g).norm.smul_prod
    (((decay_integrable T.dimension_pos T.alpha_pos hs).comp_sub_right x).mul_const B)).const_mul _

private theorem form_eq_centeredTail (T : StandardKernelForm d) (x : Euclidean d)
    {s : ℝ} (hs : 0 < s) (f : Test d) (g : meanZeroTests d)
    (hg : tsupport (g.val : Euclidean d → ℂ) ⊆ closedBall x s)
    (hf : ∀ v : Euclidean d, ‖v - x‖ ≤ 2 * s → f v = 0) :
    T f g.val = ∫ z, centeredTailIntegrand T x s f g.val z ∂formProdVolume d := by
  have hsep : SeparatedSupports f g.val := by
    have hsub : tsupport (f : Euclidean d → ℂ) ⊆ (ball x (2 * s))ᶜ :=
      closure_minimal (fun v hv hv' => hv (hf v (by
        rw [mem_ball, dist_eq_norm] at hv'
        exact hv'.le))) isOpen_ball.isClosed_compl
    exact Set.disjoint_left.mpr fun u hu hu' => hsub hu (by
      rw [mem_ball, dist_eq_norm]
      have hb := hg hu'
      rw [mem_closedBall, dist_eq_norm] at hb
      linarith)
  let P : Euclidean d × Euclidean d → ℂ :=
    fun z => zeroDiagonal T.kernel z.1 z.2 * f z.2 * star (g.val z.1)
  let Q := centeredTailIntegrand T x s f g.val
  have hP : Integrable P (formProdVolume d) := integrable_kernel_pairing T hsep
  obtain ⟨B, hB⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  have hQ : Integrable Q (formProdVolume d) :=
    (centeredTailBound_integrable T x hs B g.val).mono'
      (measurable_centeredTailIntegrand T x s f.continuous.measurable g.val).aestronglyMeasurable
      (.of_forall (centeredTailIntegrand_bound T x hs (fun _ => B) hB g.val))
  have hdiff (u v : Euclidean d) :
      P (u, v) - Q (u, v) = (zeroDiagonal T.kernel x v * f v) * star (g.val u) := by
    by_cases hv : 2 * s < ‖v - x‖
    · by_cases hu : g.val u = 0
      · simp [P, Q, centeredTailIntegrand, hu]
      · have hu' := hg (subset_tsupport _ hu)
        rw [mem_closedBall, dist_eq_norm] at hu'
        simp only [P, Q, centeredTailIntegrand, centeredTailKernel, hu', hv, and_self, ite_true]
        ring
    · simp [P, Q, centeredTailIntegrand, hf v (le_of_not_gt hv)]
  have hcancel : (∫ z, P z - Q z ∂formProdVolume d) = 0 := by
    change (∫ z, (P - Q) z ∂formProdVolume d) = 0
    rw [integral_prod_symm _ (hP.sub hQ)]
    apply integral_eq_zero_of_ae
    refine .of_forall fun v => ?_
    change (∫ u, P (u, v) - Q (u, v) ∂volume) = 0
    simp_rw [hdiff, integral_const_mul, integral_star, ← testIntegral_apply]
    have hg0 : testIntegral g.val = 0 := g.property
    simp [hg0]
  rw [integral_sub hP hQ, sub_eq_zero] at hcancel
  change T f g.val = ∫ z, Q z ∂formProdVolume d
  rw [T.representation f g.val hsep]
  change kernelPairing T.kernel f g.val = _
  rw [pairing_zeroDiagonal T hsep, ← hcancel]
  exact (integral_prod P hP).symm

private theorem form_eq_local_add_tail (T : StandardKernelForm d) (x : Euclidean d)
    {s : ℝ} (hs : 0 < s) (h θ near : Test d) (g : meanZeroTests d)
    (hg : tsupport (g.val : Euclidean d → ℂ) ⊆ closedBall x s)
    (hθ : ∀ v, ‖v - x‖ ≤ 2 * s → θ v = 1)
    (hnear : ∀ v, near v = θ v * (h v - h x))
    (hcancel : constantTestAction T.toTestForm g = 0) :
    T h g.val = T near g.val + ∫ z, centeredTailIntegrand T x s
      (fun v => (1 - θ v) * (h v - h x)) g.val z ∂formProdVolume d := by
  let χ := referenceCutoff d
  let f : ℝ → Test d := fun R => h - h x • scaleCutoff χ R - near
  let w : Euclidean d → ℂ := fun v => (1 - θ v) * (h v - h x)
  obtain ⟨Ch, hCh⟩ := h.continuous.bounded_above_of_compact_support h.hasCompactSupport
  obtain ⟨Cn, hCn⟩ := near.continuous.bounded_above_of_compact_support near.hasCompactSupport
  obtain ⟨Cχ, _, hCχ⟩ := scaleCutoff_norm_le χ
  have hfB (R : ℝ) (v : Euclidean d) : ‖f R v‖ ≤ Ch + ‖h x‖ * Cχ + Cn := by
    change ‖h v - h x * scaleCutoff χ R v - near v‖ ≤ _
    apply (norm_sub_le _ _).trans
    exact add_le_add
      ((norm_sub_le _ _).trans (by
        rw [norm_mul]
        exact add_le_add (hCh v) (mul_le_mul_of_nonneg_left (hCχ R v) (norm_nonneg _))))
      (hCn v)
  have hconv : Tendsto (fun R : ℝ => ∫ z, centeredTailIntegrand T x s (f R) g.val z
      ∂formProdVolume d) atTop
      (𝓝 (∫ z, centeredTailIntegrand T x s w g.val z ∂formProdVolume d)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun R => (measurable_centeredTailIntegrand T x s
        (f R).continuous.measurable g.val).aestronglyMeasurable)
      (.of_forall fun R => .of_forall (centeredTailIntegrand_bound T x hs _ (hfB R) g.val))
      (centeredTailBound_integrable T x hs (Ch + ‖h x‖ * Cχ + Cn) g.val) (.of_forall fun z => ?_)
    apply tendsto_const_nhds.congr'
    filter_upwards [scaleCutoff_eventually_eq_one χ ‖z.2‖] with R hR
    have he : w z.2 = f R z.2 := by
      change (1 - θ z.2) * (h z.2 - h x) = h z.2 - h x * scaleCutoff χ R z.2 - near z.2
      rw [hR z.2 le_rfl, hnear, mul_one]
      ring
    simp only [centeredTailIntegrand, he]
  have hcut : Tendsto (fun R => T.toTestForm (scaleCutoff χ R) g.val) atTop (𝓝 0) := by
    rw [← hcancel]
    exact (constantTestLimits T χ g).1
  have hconv' : Tendsto (fun R => T near g.val + h x * T.toTestForm (scaleCutoff χ R) g.val +
      ∫ z, centeredTailIntegrand T x s (f R) g.val z ∂formProdVolume d) atTop
      (𝓝 (T near g.val + ∫ z, centeredTailIntegrand T x s w g.val z ∂formProdVolume d)) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hcut)).add hconv
  have hconst : Tendsto (fun _ : ℝ => T h g.val) atTop
      (𝓝 (T near g.val + ∫ z, centeredTailIntegrand T x s w g.val z ∂formProdVolume d)) := by
    refine hconv'.congr' ?_
    filter_upwards [scaleCutoff_eventually_eq_one χ (‖x‖ + 2 * s)] with R hR
    have hf : ∀ v : Euclidean d, ‖v - x‖ ≤ 2 * s → f R v = 0 := by
      intro v hv
      have hv' : ‖v‖ ≤ ‖x‖ + 2 * s := by
        calc
          ‖v‖ = ‖v - x + x‖ := by rw [sub_add_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (by linarith)
      change h v - h x * scaleCutoff χ R v - near v = 0
      rw [hR v hv', hnear, hθ v hv, mul_one, one_mul, sub_self]
    rw [← form_eq_centeredTail T x hs (f R) g hg hf]
    change T.toTestForm near g.val + h x * T.toTestForm (scaleCutoff χ R) g.val +
      T.toTestForm (f R) g.val = T.toTestForm h g.val
    rw [← T.smul_left, ← T.add_left, ← T.add_left]
    congr 1
    dsimp [f]
    abel
  exact tendsto_nhds_unique tendsto_const_nhds hconst

private theorem integral_centered_decay {β s : ℝ} (hs : 0 < s)
    (x : Euclidean d) :
    (∫ v, decay d β s (v - x)) = s ^ (-β) * ∫ v, decay d β 1 v := by
  rw [integral_sub_right_eq_self (decay d β s)]
  have hdil (v : Euclidean d) :
      decay d β s v = s ^ (-((d : ℝ) + β)) • decay d β 1 (s⁻¹ • v) := by
    unfold decay
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hs.le), inv_mul_eq_div]
    have hh : 2 * (1 : ℝ) < ‖v‖ / s ↔ 2 * s < ‖v‖ := by
      rw [lt_div_iff₀ hs, mul_one]
    by_cases hv : 2 * s < ‖v‖
    · rw [ite_eq_left hv, ite_eq_left (hh.mpr hv), smul_eq_mul,
        Real.div_rpow (norm_nonneg _) hs.le]
      field_simp [Real.rpow_pos_of_pos hs _ |>.ne']
    · rw [ite_eq_right hv, ite_eq_right (mt hh.mp hv), smul_zero]
  simp_rw [hdil]
  rw [integral_smul, Measure.integral_comp_inv_smul_of_nonneg volume _ hs.le,
    finrank_euclideanSpace_fin, smul_smul, smul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_add hs]
  rw [show -((d : ℝ) + β) + (d : ℝ) = -β by ring]

private theorem separated_centeredDilate_bound (T : StandardKernelForm d)
    (ψ : Reproducing.Kernel d) (hψ : IsNormalizedKernel ψ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t)
    (x y : Euclidean d) (hxy : 8 * t < ‖x - y‖) :
    let hc := Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ
    ‖T (centeredDilate ψ hc t y) (centeredDilate ψ hc s x)‖ ≤
      ((T.kernelConstant : ℝ) * 2 ^ ((d : ℝ) + T.α) * (∫ u, ‖ψ u‖) ^ 2) *
        (s ^ T.α / ‖x - y‖ ^ ((d : ℝ) + T.α)) := by
  let hc := Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ
  let f := centeredDilate ψ hc t y
  let g : meanZeroTests d := ⟨centeredDilate ψ hc s x, centeredDilate_meanZero ψ hψ hs x⟩
  have hg := centeredDilate_support ψ hψ hs x
  have hf := centeredDilate_support ψ hψ ht y
  have hdist (v : Euclidean d) (hv : f v ≠ 0) : ‖x - y‖ / 2 ≤ ‖v - x‖ := by
    have hv' := hf (subset_tsupport _ hv)
    rw [mem_closedBall, dist_eq_norm] at hv'
    have hh := norm_sub_le_norm_sub_add_norm_sub x v y
    rw [norm_sub_rev x v] at hh
    linarith
  change ‖T f g.val‖ ≤ _
  rw [form_eq_centeredTail T x hs f g hg (fun v hv => by
    by_contra hne
    linarith [hdist v hne])]
  let p : ℝ := (d : ℝ) + T.α
  let B : ℝ := ((T.kernelConstant : ℝ) * s ^ T.α) * (‖x - y‖ / 2) ^ (-p)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hb (z : Euclidean d × Euclidean d) :
      ‖centeredTailIntegrand T x s f g.val z‖ ≤ B * (‖g.val z.1‖ * ‖f z.2‖) := by
    by_cases hv : f z.2 = 0
    · simp [centeredTailIntegrand, hv]
    have hv' := hdist z.2 hv
    have hpos : 0 < ‖x - y‖ / 2 := by linarith
    have hdec : decay d T.α s (z.2 - x) ≤ (‖x - y‖ / 2) ^ (-p) := by
      rw [decay]
      by_cases hz : 2 * s < ‖z.2 - x‖
      · rw [ite_eq_left hz]
        exact Real.rpow_le_rpow_of_nonpos hpos hv' (by linarith [T.alpha_pos, Nat.cast_nonneg (α := ℝ) d])
      · rw [ite_eq_right hz]
        positivity
    apply (centeredTailIntegrand_bound T x hs (fun v => ‖f v‖) (fun _ => le_rfl) g.val z).trans
    calc
      _ ≤ ((T.kernelConstant : ℝ) * s ^ T.α) *
          (‖g.val z.1‖ * ((‖x - y‖ / 2) ^ (-p) * ‖f z.2‖)) := by gcongr
      _ = _ := by unfold B; ring
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (((test_integrable g.val).norm.smul_prod (test_integrable f).norm).const_mul B)
    (.of_forall hb)).trans ?_
  rw [integral_const_mul]
  simp only [smul_eq_mul]
  rw [integral_prod_mul (fun u : Euclidean d => ‖g.val u‖) (fun v : Euclidean d => ‖f v‖)]
  change B * ((∫ u, ‖centeredDilate ψ hc s x u‖) * ∫ u, ‖centeredDilate ψ hc t y u‖) ≤ _
  rw [centeredDilate_integral_norm ψ hc hs x, centeredDilate_integral_norm ψ hc ht y]
  dsimp [B, p]
  rw [Real.rpow_neg (by positivity : 0 ≤ ‖x - y‖ / 2), Real.div_rpow (norm_nonneg _) (by norm_num)]
  have hpow : ‖x - y‖ ^ ((d : ℝ) + T.α) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  have htwo : (2 : ℝ) ^ ((d : ℝ) + T.α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  apply le_of_eq
  field_simp

private theorem iteratedFDeriv_lineDeriv_le (f : Test d) (i : Fin d) (n : ℕ)
    (u : Euclidean d) :
    ‖iteratedFDeriv ℝ n
      (TestFunction.lineDerivCLM ℂ (EuclideanSpace.single i 1) f : Test d) u‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f u‖ := by
  let e : Euclidean d := EuclideanSpace.single i 1
  let A : (Euclidean d →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ e
  have he : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  have hA : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro v
    change ‖v e‖ ≤ 1 * ‖v‖
    simpa [he] using v.le_opNorm e
  have hfun : ((TestFunction.lineDerivCLM ℂ e f : Test d) : Euclidean d → ℂ) =
      A ∘ fderiv ℝ f := by
    funext u
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp : (⊤ : ℕ∞) + 1 ≤ ⊤)]
    change lineDeriv ℝ f u e = fderiv ℝ f u e
    exact (f.contDiff.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv
  have hdiff : ContDiff ℝ (n : ℕ∞) (fderiv ℝ f) :=
    f.contDiff.fderiv_right (by simp)
  rw [hfun, A.iteratedFDeriv_comp_left hdiff.contDiffAt le_rfl, ← norm_iteratedFDeriv_fderiv]
  apply (A.norm_compContinuousMultilinearMap_le _).trans
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hA (norm_nonneg (iteratedFDeriv ℝ n (fderiv ℝ f) u))

private theorem coordinateDerivative_le_iterated (f : Test d) (β : Fin d → ℕ)
    (u : Euclidean d) :
    ‖coordinateDerivative β f u‖ ≤ ‖iteratedFDeriv ℝ (∑ i, β i) f u‖ := by
  let D (i : Fin d) (g : Test d) : Test d := TestFunction.lineDerivCLM ℂ (EuclideanSpace.single i 1) g
  have hfold (L : List (Fin d)) (n : ℕ) :
      ‖iteratedFDeriv ℝ n (↑(L.foldr D f) : Euclidean d → ℂ) u‖ ≤
        ‖iteratedFDeriv ℝ (n + L.length) f u‖ := by
    induction L generalizing n with
    | nil => simp
    | cons i L ih =>
      change ‖iteratedFDeriv ℝ n (↑(D i (L.foldr D f)) : Euclidean d → ℂ) u‖ ≤ _
      apply (iteratedFDeriv_lineDeriv_le _ _ _ _).trans
      rw [show n + (i :: L).length = (n + 1) + L.length by simp; omega]
      exact ih (n + 1)
  let L := (List.ofFn fun i : Fin d => List.replicate (β i) i).flatten
  have hL : L.length = ∑ i, β i := by simp [L, List.map_ofFn, List.sum_ofFn]
  change ‖(L.foldr D f) u‖ ≤ _
  have h := hfold L 0
  rw [Nat.zero_add, hL] at h
  simpa only [norm_iteratedFDeriv_zero] using h

private theorem norm_iteratedFDeriv_affine (f : Euclidean d → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (n : ℕ) (a b : ℝ) (x y u : Euclidean d) :
    ‖iteratedFDeriv ℝ n (fun v => a • f (b • (v - x) + y)) u‖ =
      |a| * |b| ^ n * ‖iteratedFDeriv ℝ n f (b • (u - x) + y)‖ := by
  let q : Euclidean d → ℂ := fun v => f (v + y)
  have hq : ContDiff ℝ (n : ℕ∞) q := hf.of_le (by simp) |>.comp (contDiff_id.add contDiff_const)
  have hinner : ContDiff ℝ (n : ℕ∞) (fun v : Euclidean d => q (b • (v - x))) :=
    hq.comp ((contDiff_id.sub contDiff_const).const_smul b)
  change ‖iteratedFDeriv ℝ n (fun v => a • q (b • (v - x))) u‖ = _
  rw [iteratedFDeriv_const_smul_apply' hinner.contDiffAt, norm_smul, Real.norm_eq_abs]
  rw [iteratedFDeriv_comp_sub n x u (f := fun v => q (b • v))]
  rw [iteratedFDeriv_comp_const_smul b hq, norm_smul, Real.norm_eq_abs, abs_pow]
  rw [iteratedFDeriv_comp_add_right n y (b • (u - x)) (f := f), mul_assoc]

private theorem uniform_iteratedFDeriv_bound (f : Euclidean d → ℂ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hc : HasCompactSupport f) (N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n ≤ N, ∀ u, ‖iteratedFDeriv ℝ n f u‖ ≤ C := by
  have h (n : ℕ) : ∃ C : ℝ, ∀ u, ‖iteratedFDeriv ℝ n f u‖ ≤ C :=
    (hf.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support (hc.iteratedFDeriv _)
  choose C hC using h
  let B : ℝ := 1 + ∑ n ∈ Finset.range (N + 1), C n
  have hn (n : ℕ) : 0 ≤ C n := (norm_nonneg _).trans (hC n 0)
  refine ⟨B, by unfold B; linarith [Finset.sum_nonneg (fun j _ => hn j) (s := Finset.range (N + 1))], ?_⟩
  intro n hn' u
  exact (hC n u).trans ((Finset.single_le_sum (fun j _ => hn j)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hn'))).trans (by unfold B; linarith))

private theorem norm_sub_le_fderiv_bound (ψ : Reproducing.Kernel d) {C : ℝ}
    (hC : ∀ u, ‖fderiv ℝ ψ u‖ ≤ C) (u v : Euclidean d) :
    ‖ψ u - ψ v‖ ≤ C * ‖u - v‖ :=
  (convex_univ : Convex ℝ (univ : Set (Euclidean d))).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => ψ.differentiable.differentiableAt) (fun z _ => hC z) (mem_univ v) (mem_univ u)

private def localBump (d : ℕ) : ContDiffBump (0 : Euclidean d) :=
  ⟨2, 4, by norm_num, by norm_num⟩

private def localBumpFunction (d : ℕ) (u : Euclidean d) : ℂ :=
  (localBump d u : ℂ)

private theorem contDiff_localBumpFunction (d : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (localBumpFunction d) :=
  Complex.ofRealCLM.contDiff.comp (localBump d).contDiff

private theorem hasCompactSupport_localBumpFunction (d : ℕ) :
    HasCompactSupport (localBumpFunction d) :=
  (localBump d).hasCompactSupport.comp_left Complex.ofReal_zero

private def localCutoff (x : Euclidean d) {s : ℝ} (hs : 0 < s) : Test d :=
  let e := (Homeomorph.subRight x).trans
    (Homeomorph.smulOfNeZero (α := Euclidean d) s⁻¹ (inv_ne_zero hs.ne'))
  ⟨fun u => localBumpFunction d (s⁻¹ • (u - x)),
    (contDiff_localBumpFunction d).comp ((contDiff_id.sub contDiff_const).const_smul s⁻¹),
    (hasCompactSupport_localBumpFunction d).comp_isClosedEmbedding e.isClosedEmbedding,
    subset_univ _⟩

private theorem localCutoff_eq_one (x : Euclidean d) {s : ℝ} (hs : 0 < s)
    (v : Euclidean d) (hv : ‖v - x‖ ≤ 2 * s) :
    localCutoff x hs v = 1 := by
  change (localBump d (s⁻¹ • (v - x)) : ℂ) = 1
  rw [(localBump d).one_of_mem_closedBall, Complex.ofReal_one]
  change s⁻¹ • (v - x) ∈ closedBall (0 : Euclidean d) 2
  rwa [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_eq_div,
    div_le_iff₀ hs]

private theorem localCutoff_norm_sub (x : Euclidean d) {s : ℝ} (hs : 0 < s)
    (v : Euclidean d) : ‖1 - localCutoff x hs v‖ ≤ 1 := by
  change ‖1 - (localBump d (s⁻¹ • (v - x)) : ℂ)‖ ≤ 1
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (localBump d).le_one)]
  linarith [(localBump d).nonneg' (s⁻¹ • (v - x))]

private theorem localCutoff_support (x : Euclidean d) {s : ℝ} (hs : 0 < s) :
    tsupport (localCutoff x hs : Euclidean d → ℂ) ⊆ closedBall x (4 * s) := by
  apply closure_minimal _ isClosed_closedBall
  intro v hv
  contrapose! hv
  rw [Function.notMem_support]
  change (localBump d (s⁻¹ • (v - x)) : ℂ) = 0
  suffices hh : s⁻¹ • (v - x) ∉ Function.support (localBump d) by
    rw [Function.notMem_support.mp hh, Complex.ofReal_zero]
  rw [(localBump d).support_eq, mem_ball_zero_iff, not_lt, norm_smul,
    Real.norm_of_nonneg (by positivity), inv_mul_eq_div, le_div_iff₀ hs]
  rw [mem_closedBall, dist_eq_norm, not_le] at hv
  exact hv.le

private theorem localCutoff_iterated_bound (x : Euclidean d) {s : ℝ} (hs : 0 < s)
    {n : ℕ} {C : ℝ} (hC : ∀ u, ‖iteratedFDeriv ℝ n (localBumpFunction d) u‖ ≤ C)
    (v : Euclidean d) : ‖iteratedFDeriv ℝ n (localCutoff x hs : Test d) v‖ ≤ C * s⁻¹ ^ n := by
  have he : (localCutoff x hs : Euclidean d → ℂ) =
      fun v => (1 : ℝ) • localBumpFunction d (s⁻¹ • (v - x) + 0) := by ext v; simp [localCutoff]
  rw [he, norm_iteratedFDeriv_affine _ (contDiff_localBumpFunction d), abs_one, one_mul,
    abs_of_pos (inv_pos.mpr hs), mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _) (by positivity)

private theorem centeredDilate_iterated_bound (ψ : Reproducing.Kernel d)
    (hψ : HasCompactSupport ψ) {s : ℝ} (hs : 0 < s) {n : ℕ} {C : ℝ}
    (hC : ∀ u, ‖iteratedFDeriv ℝ n ψ u‖ ≤ C) (x v : Euclidean d) :
    ‖iteratedFDeriv ℝ n (centeredDilate ψ hψ s x : Test d) v‖ ≤
      C * (s ^ d)⁻¹ * s⁻¹ ^ n := by
  have he : (centeredDilate ψ hψ s x : Euclidean d → ℂ) =
      fun v => (s ^ d)⁻¹ • ψ (s⁻¹ • (v - x) + 0) := by
    ext v
    simp [centeredDilate_apply _ _ hs.ne', Reproducing.scale]
  rw [he, norm_iteratedFDeriv_affine _ (ψ.smooth ⊤), abs_of_pos (by positivity),
    abs_of_pos (inv_pos.mpr hs)]
  calc
    _ ≤ (s ^ d)⁻¹ * s⁻¹ ^ n * C := mul_le_mul_of_nonneg_left (hC _) (by positivity)
    _ = _ := by ring

private theorem centeredDilate_difference_bound (ψ : Reproducing.Kernel d)
    (hψ : HasCompactSupport ψ) {t : ℝ} (ht : 0 < t)
    {C : ℝ} (hC : ∀ u, ‖fderiv ℝ ψ u‖ ≤ C) (x y v : Euclidean d) :
    ‖centeredDilate ψ hψ t y v - centeredDilate ψ hψ t y x‖ ≤
      C * (t ^ d)⁻¹ * (‖v - x‖ / t) := by
  simp only [centeredDilate_apply _ _ ht.ne', Reproducing.scale, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (t ^ d)⁻¹)]
  have he : t⁻¹ • (v - y) - t⁻¹ • (x - y) = t⁻¹ • (v - x) := by
    rw [← smul_sub, sub_sub_sub_cancel_right]
  calc
    _ ≤ (t ^ d)⁻¹ * (C * ‖t⁻¹ • (v - y) - t⁻¹ • (x - y)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le_fderiv_bound ψ hC _ _) (by positivity)
    _ = _ := by
      rw [he, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ t⁻¹)]
      ring

private def localizedDifference (θ h : Test d) (x : Euclidean d) : Test d :=
  ⟨fun v => θ v * (h v - h x),
    θ.contDiff.mul (h.contDiff.sub contDiff_const),
    θ.hasCompactSupport.mul_right, subset_univ _⟩

private theorem localizedDifference_support (θ h : Test d) (x : Euclidean d) :
    tsupport (localizedDifference θ h x : Euclidean d → ℂ) ⊆ tsupport (θ : Euclidean d → ℂ) :=
  closure_mono (fun _ hv hzero => hv (by simp [localizedDifference, hzero]))

private theorem local_difference_iterated_bound (ψ : Reproducing.Kernel d)
    (hψ : HasCompactSupport ψ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s ≤ t)
    (x y : Euclidean d) {N : ℕ} (hN : 1 ≤ N) {C B : ℝ} (hC : 0 < C) (hB : 0 < B)
    (hψC : ∀ n ≤ N, ∀ u, ‖iteratedFDeriv ℝ n ψ u‖ ≤ C)
    (hθB : ∀ n ≤ N, ∀ u, ‖iteratedFDeriv ℝ n (localBumpFunction d) u‖ ≤ B)
    (n : ℕ) (hn : n ≤ N) (v : Euclidean d) :
    ‖iteratedFDeriv ℝ n
      (localizedDifference (localCutoff x hs) (centeredDilate ψ hψ t y) x : Test d) v‖ ≤
      B * (4 * C) * 2 ^ N * (t ^ d)⁻¹ * (s / t) * s⁻¹ ^ n := by
  let θ := localCutoff x hs
  let h := centeredDilate ψ hψ t y
  let q : Euclidean d → ℂ := fun v => h v - h x
  have hq : ContDiff ℝ (⊤ : ℕ∞) q := h.contDiff.sub contDiff_const
  by_cases hv : v ∈ closedBall x (4 * s)
  · have hv' : ‖v - x‖ ≤ 4 * s := by rwa [mem_closedBall, dist_eq_norm] at hv
    have hdiff (j : ℕ) (hj : j ≤ N) :
        ‖iteratedFDeriv ℝ j q v‖ ≤ 4 * C * (t ^ d)⁻¹ * (s / t) * s⁻¹ ^ j := by
      by_cases hj0 : j = 0
      · subst j
        simp only [norm_iteratedFDeriv_zero, pow_zero, mul_one]
        have hC₁ (u : Euclidean d) : ‖fderiv ℝ ψ u‖ ≤ C := by simpa using hψC 1 hN u
        change ‖h v - h x‖ ≤ _
        apply (centeredDilate_difference_bound ψ hψ ht hC₁ x y v).trans
        calc
          _ ≤ C * (t ^ d)⁻¹ * ((4 * s) / t) := by gcongr
          _ = _ := by ring
      · have hh (u : Euclidean d) : ContDiffAt ℝ j (h : Euclidean d → ℂ) u :=
          (h.contDiff.of_le (by simp)).contDiffAt
        change ‖iteratedFDeriv ℝ j ((h : Euclidean d → ℂ) - fun _ => h x) v‖ ≤ _
        rw [iteratedFDeriv_sub_apply (hh v) contDiffAt_const,
          iteratedFDeriv_const_of_ne hj0, Pi.zero_apply, sub_zero]
        have htj : t⁻¹ ^ j ≤ (s / t) * s⁻¹ ^ j := by
          have hfrac : (s / t) ^ j ≤ s / t := by
            simpa using pow_le_pow_of_le_one (by positivity : 0 ≤ s / t)
              ((div_le_one ht).mpr hst) (Nat.one_le_iff_ne_zero.mpr hj0)
          calc
            _ = (s / t) ^ j * s⁻¹ ^ j := by
              rw [← mul_pow, div_mul_eq_mul_div, mul_inv_cancel₀ hs.ne', one_div]
            _ ≤ _ := by gcongr
        apply (centeredDilate_iterated_bound ψ hψ ht (hψC j hj) y v).trans
        calc
          _ ≤ C * (t ^ d)⁻¹ * ((s / t) * s⁻¹ ^ j) := by gcongr
          _ ≤ _ := by rw [mul_assoc (4 * C * (t ^ d)⁻¹)]; gcongr; linarith
    change ‖iteratedFDeriv ℝ n (fun v => θ v * q v) v‖ ≤ _
    apply (norm_iteratedFDeriv_mul_le θ.contDiff hq v (by simp)).trans
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1),
          (n.choose i : ℝ) * (B * s⁻¹ ^ i) *
            (4 * C * (t ^ d)⁻¹ * (s / t) * s⁻¹ ^ (n - i)) := by
          apply Finset.sum_le_sum
          intro i hi
          have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          gcongr
          · exact localCutoff_iterated_bound x hs (hθB i (hin.trans hn)) v
          · exact hdiff _ (Nat.sub_le _ _ |>.trans hn)
      _ = (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) *
            (B * (4 * C) * (t ^ d)⁻¹ * (s / t) * s⁻¹ ^ n) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i hi
          have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
          have he : s⁻¹ ^ i * s⁻¹ ^ (n - i) = s⁻¹ ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hin]
          linear_combination (n.choose i : ℝ) * B * (4 * C) * (t ^ d)⁻¹ * (s / t) * he
      _ ≤ _ := by
          rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
          calc
            _ ≤ 2 ^ N * (B * (4 * C) * (t ^ d)⁻¹ * (s / t) * s⁻¹ ^ n) := by
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn) (by positivity)
            _ = _ := by ring
  · have hu : v ∉ tsupport (localizedDifference θ h x : Euclidean d → ℂ) :=
      fun hu => hv (localCutoff_support x hs (localizedDifference_support θ h x hu))
    rw [image_eq_zero_of_notMem_tsupport (fun hw => hu (tsupport_iteratedFDeriv_subset n hw)),
      norm_zero]
    positivity

private theorem normalized_inverse_smul {N : ℕ} {x : Euclidean d} {r M : ℝ}
    (hM : 0 < M) (f : Test d) (hsupp : tsupport (f : Euclidean d → ℂ) ⊆ ball x r)
    (hderiv : ∀ n ≤ N, ∀ v, ‖iteratedFDeriv ℝ n f v‖ ≤ M * r⁻¹ ^ n) :
    NormalizedTest N x r ((M⁻¹ : ℝ) • f) := by
  constructor
  · exact (tsupport_smul_subset_right (fun _ => M⁻¹) (f : Euclidean d → ℂ)).trans hsupp
  · intro β hβ v
    apply (coordinateDerivative_le_iterated _ _ _).trans
    change ‖iteratedFDeriv ℝ (∑ i, β i) (M⁻¹ • (f : Euclidean d → ℂ)) v‖ ≤ _
    have hDiff : ContDiffAt ℝ (↑(∑ i, β i) : ℕ∞) (f : Euclidean d → ℂ) v :=
      (f.contDiff.of_le (by simp)).contDiffAt
    rw [iteratedFDeriv_const_smul_apply hDiff, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hM.le), zpow_neg, zpow_natCast, ← inv_pow]
    calc
      _ ≤ M⁻¹ * (M * r⁻¹ ^ (∑ i, β i)) :=
        mul_le_mul_of_nonneg_left (hderiv _ hβ v) (by positivity)
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]

private theorem weak_bound_of_iterated {T : TestForm d} {N : ℕ} {C : ℝ≥0}
    (hWB : ∀ (x : Euclidean d) (r : ℝ), 0 < r → ∀ f g : Test d,
      NormalizedTest N x r f → NormalizedTest N x r g → ‖T f g‖ ≤ (C : ℝ) * r ^ d)
    {x : Euclidean d} {r A B : ℝ} (hr : 0 < r) (hA : 0 < A) (hB : 0 < B)
    (f g : Test d)
    (hf : tsupport (f : Euclidean d → ℂ) ⊆ ball x r)
    (hg : tsupport (g : Euclidean d → ℂ) ⊆ ball x r)
    (hfd : ∀ n ≤ N, ∀ v, ‖iteratedFDeriv ℝ n f v‖ ≤ A * r⁻¹ ^ n)
    (hgd : ∀ n ≤ N, ∀ v, ‖iteratedFDeriv ℝ n g v‖ ≤ B * r⁻¹ ^ n) :
    ‖T f g‖ ≤ A * B * ((C : ℝ) * r ^ d) := by
  let f' := A⁻¹ • f
  let g' := B⁻¹ • g
  have hf' : A • f' = f := by rw [show f' = A⁻¹ • f from rfl, smul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have hg' : B • g' = g := by rw [show g' = B⁻¹ • g from rfl, smul_smul, mul_inv_cancel₀ hB.ne', one_smul]
  have hval : T f g = (A : ℂ) * ((B : ℂ) * T f' g') := by
    calc
      _ = T ((A : ℂ) • f') ((B : ℂ) • g') := by
        change T f g = T (A • f') (B • g')
        rw [hf', hg']
      _ = _ := by rw [T.smul_left, T.smul_right]; simp
  have hw := hWB x r hr f' g' (normalized_inverse_smul hA f hf hfd)
    (normalized_inverse_smul hB g hg hgd)
  rw [hval, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hA.le, Real.norm_of_nonneg hB.le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hw (by positivity)

private theorem change_normalization_radius {N n : ℕ} (hn : n ≤ N)
    {s : ℝ} (hs : 0 < s) :
    s⁻¹ ^ n ≤ (5 : ℝ) ^ N * (5 * s)⁻¹ ^ n := by
  calc
    _ = (5 : ℝ) ^ n * (5 * s)⁻¹ ^ n := by
      rw [← mul_pow, mul_inv_rev, mul_comm s⁻¹, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (5 : ℝ) ≠ 0),
        one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (by positivity)

private theorem local_form_bound (T : TestForm d) (hWB : WeakBoundedness T)
    (ψ : Reproducing.Kernel d) (hψ : IsNormalizedKernel ψ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (s t : ℝ) (hs : 0 < s), 0 < t → s ≤ t →
    ∀ x y : Euclidean d,
      let hc := Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ
      ‖T (localizedDifference (localCutoff x hs) (centeredDilate ψ hc t y) x)
        (centeredDilate ψ hc s x)‖ ≤ L * (t ^ d)⁻¹ * (s / t) := by
  obtain ⟨N, hN, W, hW⟩ := hWB
  let hc := Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ
  obtain ⟨C, hC, hCd⟩ := uniform_iteratedFDeriv_bound ψ (ψ.smooth ⊤) hc N
  obtain ⟨B, hB, hBd⟩ := uniform_iteratedFDeriv_bound (localBumpFunction d)
    (contDiff_localBumpFunction d) (hasCompactSupport_localBumpFunction d) N
  let U : ℝ := B * (4 * C) * 2 ^ N
  let L : ℝ := U * C * (5 : ℝ) ^ N * 5 ^ N * (W : ℝ) * 5 ^ d
  have hU : 0 < U := by dsimp [U]; positivity
  refine ⟨L, by dsimp [L]; positivity, ?_⟩
  intro s t hs ht hst x y
  let f := localizedDifference (localCutoff x hs) (centeredDilate ψ hc t y) x
  let g := centeredDilate ψ hc s x
  let A : ℝ := U * (t ^ d)⁻¹ * (s / t) * 5 ^ N
  let D : ℝ := C * (s ^ d)⁻¹ * 5 ^ N
  have hA : 0 < A := by dsimp [A]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hr : 0 < 5 * s := by positivity
  change ‖T f g‖ ≤ _
  have hfs : tsupport (f : Euclidean d → ℂ) ⊆ ball x (5 * s) :=
    (localizedDifference_support _ _ _).trans ((localCutoff_support x hs).trans
      (closedBall_subset_ball (by linarith)))
  have hgs : tsupport (g : Euclidean d → ℂ) ⊆ ball x (5 * s) :=
    (centeredDilate_support ψ hψ hs x).trans (closedBall_subset_ball (by linarith))
  have hfd (n : ℕ) (hn : n ≤ N) (v : Euclidean d) :
      ‖iteratedFDeriv ℝ n f v‖ ≤ A * (5 * s)⁻¹ ^ n := by
    apply (local_difference_iterated_bound ψ hc hs ht hst x y hN hC hB hCd hBd n hn v).trans
    change U * (t ^ d)⁻¹ * (s / t) * s⁻¹ ^ n ≤ _
    unfold A
    rw [mul_assoc (U * (t ^ d)⁻¹ * (s / t))]
    exact mul_le_mul_of_nonneg_left (change_normalization_radius hn hs) (by positivity)
  have hgd (n : ℕ) (hn : n ≤ N) (v : Euclidean d) :
      ‖iteratedFDeriv ℝ n g v‖ ≤ D * (5 * s)⁻¹ ^ n := by
    apply (centeredDilate_iterated_bound ψ hc hs (hCd n hn) x v).trans
    unfold D
    rw [mul_assoc (C * (s ^ d)⁻¹)]
    exact mul_le_mul_of_nonneg_left (change_normalization_radius hn hs) (by positivity)
  apply (weak_bound_of_iterated hW hr hA hD f g hfs hgs hfd hgd).trans
  apply le_of_eq
  unfold A D L
  rw [mul_pow]
  have hs' : s ^ d ≠ 0 := pow_ne_zero _ hs.ne'
  field_simp

private theorem local_tail_bound (T : StandardKernelForm d)
    (ψ : Reproducing.Kernel d) (hψ : IsNormalizedKernel ψ)
    {η : ℝ} (hη : 0 < η) (hηα : η < T.α) (hη1 : η < 1) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (s t : ℝ) (hs : 0 < s), 0 < t → ∀ x y : Euclidean d,
      let hc := Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ
      let h := centeredDilate ψ hc t y
      let g := centeredDilate ψ hc s x
      let θ := localCutoff x hs
      ‖∫ z, centeredTailIntegrand T x s (fun v => (1 - θ v) * (h v - h x)) g z
        ∂formProdVolume d‖ ≤ J * (t ^ d)⁻¹ * (s / t) ^ η := by
  let hc := Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ
  obtain ⟨C, hC, hCd⟩ := uniform_iteratedFDeriv_bound ψ (ψ.smooth ⊤) hc 1
  let β := T.α - η
  have hβ : 0 < β := sub_pos.mpr hηα
  let J : ℝ := (T.kernelConstant : ℝ) * (2 * C) * (∫ u, ‖ψ u‖) * ∫ v, decay d β 1 v
  have hM : 0 ≤ ∫ u, ‖ψ u‖ := integral_nonneg (fun _ => norm_nonneg _)
  have hD : 0 ≤ ∫ v, decay d β 1 v := integral_nonneg (decay_nonneg _ _)
  refine ⟨J, by dsimp only [J]; positivity, ?_⟩
  intro s t hs ht x y
  let g := centeredDilate ψ hc s x
  let h := centeredDilate ψ hc t y
  let θ := localCutoff x hs
  let w : Euclidean d → ℂ := fun v => (1 - θ v) * (h v - h x)
  let B : ℝ := 2 * C * (t ^ d)⁻¹
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hw (v : Euclidean d) : ‖w v‖ ≤ B * (‖v - x‖ / t) ^ η := by
    have hθ := localCutoff_norm_sub x hs v
    have hw1 : ‖w v‖ ≤ ‖h v - h x‖ := by
      rw [show ‖w v‖ = ‖1 - θ v‖ * ‖h v - h x‖ from norm_mul _ _]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hθ (norm_nonneg (h v - h x))
    by_cases hv : ‖v - x‖ / t ≤ 1
    · have hC₁ (u : Euclidean d) : ‖fderiv ℝ ψ u‖ ≤ C := by simpa using hCd 1 le_rfl u
      have hp := Real.rpow_le_rpow_of_exponent_ge' (by positivity : 0 ≤ ‖v - x‖ / t)
        hv hη.le hη1.le
      rw [Real.rpow_one] at hp
      refine hw1.trans ((centeredDilate_difference_bound ψ hc ht hC₁ x y v).trans ?_)
      calc
        _ ≤ C * (t ^ d)⁻¹ * (‖v - x‖ / t) ^ η :=
          mul_le_mul_of_nonneg_left hp (by positivity)
        _ ≤ _ := by
          unfold B
          gcongr
          linarith
    · have hz (u : Euclidean d) : ‖h u‖ ≤ C * (t ^ d)⁻¹ := by
        simp only [h, centeredDilate_apply _ _ ht.ne', Reproducing.scale, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ (t ^ d)⁻¹)]
        have hC₀ (v : Euclidean d) : ‖ψ v‖ ≤ C := by
          simpa only [norm_iteratedFDeriv_zero] using hCd 0 (by omega) v
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (hC₀ _) (by positivity)
      have hpow : 1 ≤ (‖v - x‖ / t) ^ η :=
        Real.one_le_rpow (le_of_lt (lt_of_not_ge hv)) hη.le
      calc
        ‖w v‖ ≤ ‖h v‖ + ‖h x‖ := hw1.trans (norm_sub_le _ _)
        _ ≤ C * (t ^ d)⁻¹ + C * (t ^ d)⁻¹ := add_le_add (hz _) (hz _)
        _ = B := by unfold B; ring
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow hB
  let D := ((T.kernelConstant : ℝ) * s ^ T.α) * B * (t ^ η)⁻¹
  have hweight (v : Euclidean d) :
      decay d T.α s (v - x) * (B * (‖v - x‖ / t) ^ η) =
        B * (t ^ η)⁻¹ * decay d β s (v - x) := by
    by_cases hv : 2 * s < ‖v - x‖
    · have hv' : 0 < ‖v - x‖ := by linarith
      rw [decay, decay, ite_eq_left hv, ite_eq_left hv, Real.div_rpow hv'.le ht.le, div_eq_mul_inv]
      rw [show -((d : ℝ) + β) = -((d : ℝ) + T.α) + η by unfold β; ring, Real.rpow_add hv']
      ring
    · simp [decay, hv]
  have hh (z : Euclidean d × Euclidean d) :
      ‖centeredTailIntegrand T x s w g z‖ ≤ D * (‖g z.1‖ * decay d β s (z.2 - x)) := by
    apply (centeredTailIntegrand_bound T x hs _ hw g z).trans
    rw [hweight]
    unfold D
    ring_nf
    rfl
  change ‖∫ z, centeredTailIntegrand T x s w g z ∂formProdVolume d‖ ≤ _
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (((test_integrable g).norm.smul_prod
      ((decay_integrable T.dimension_pos hβ hs).comp_sub_right x)).const_mul D)
    (.of_forall hh)).trans ?_
  rw [integral_const_mul]
  simp only [smul_eq_mul]
  rw [integral_prod_mul (fun u : Euclidean d => ‖g u‖) (fun v : Euclidean d => decay d β s (v - x))]
  change D * ((∫ u, ‖centeredDilate ψ hc s x u‖) * ∫ v, decay d β s (v - x)) ≤ _
  rw [centeredDilate_integral_norm ψ hc hs x, integral_centered_decay hs x,
    Real.div_rpow hs.le ht.le, div_eq_mul_inv]
  have hsη : s ^ T.α * s ^ (-β) = s ^ η := by
    rw [← Real.rpow_add hs, show T.α + -β = η by unfold β; ring]
  apply le_of_eq
  unfold D B J
  linear_combination (T.kernelConstant : ℝ) * (2 * C) * (t ^ d)⁻¹ * (t ^ η)⁻¹ *
    (∫ u, ‖ψ u‖) * (∫ v, decay d β 1 v) * hsη

private theorem one_cancellation_estimate (T : StandardKernelForm d)
    (hWB : WeakBoundedness T.toTestForm)
    (hcancel : ∀ g : meanZeroTests d, constantTestAction T.toTestForm g = 0)
    (ψ : Reproducing.Kernel d) (hψ : IsNormalizedKernel ψ)
    {η : ℝ} (hη : 0 < η) (hηα : η < T.α) (hη1 : η < 1) :
    ∃ C : ℝ≥0, ∀ (s t : ℝ), 0 < s → 0 < t → s ≤ t → ∀ x y : Euclidean d,
      let hc := Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ
      ‖T (centeredDilate ψ hc t y) (centeredDilate ψ hc s x)‖ ≤
        (C : ℝ) * (s / t) ^ η * (t ^ T.α / (t + ‖x - y‖) ^ ((d : ℝ) + T.α)) := by
  let hc := Specs.FourierAN06.Testing.normalizedKernel_hasCompactSupport hψ
  obtain ⟨L, hL, hlocal⟩ := local_form_bound T.toTestForm hWB ψ hψ
  obtain ⟨J, hJ, htail⟩ := local_tail_bound T ψ hψ hη hηα hη1
  let p : ℝ := (d : ℝ) + T.α
  have hp : 0 ≤ p := add_nonneg (Nat.cast_nonneg _) T.alpha_pos.le
  let F : ℝ := (T.kernelConstant : ℝ) * 2 ^ p * (∫ u, ‖ψ u‖) ^ 2
  have hF : 0 ≤ F := by dsimp [F]; positivity
  let C : ℝ≥0 := ⟨F * 2 ^ p + (L + J) * 9 ^ p, by positivity⟩
  refine ⟨C, ?_⟩
  intro s t hs ht hst x y
  let D := ‖x - y‖
  have hD : 0 ≤ D := norm_nonneg _
  have hden : 0 < t + D := by positivity
  have hfrac : s / t ≤ 1 := (div_le_one ht).mpr hst
  have hfracp : 0 < s / t := div_pos hs ht
  have hfarC : F * 2 ^ p ≤ (C : ℝ) := le_add_of_nonneg_right (by positivity)
  have hnearC : (L + J) * 9 ^ p ≤ (C : ℝ) := le_add_of_nonneg_left (by positivity)
  change ‖T (centeredDilate ψ hc t y) (centeredDilate ψ hc s x)‖ ≤
    (C : ℝ) * (s / t) ^ η * (t ^ T.α / (t + D) ^ p)
  by_cases hfar : 8 * t < D
  · have hDp : 0 < D := by linarith
    have hden_le : (t + D) ^ p ≤ 2 ^ p * D ^ p := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hD]
      exact Real.rpow_le_rpow hden.le (by linarith) hp
    have hdiv : (D ^ p)⁻¹ ≤ 2 ^ p * ((t + D) ^ p)⁻¹ := by
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hden p)).mpr
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ (Real.rpow_pos_of_pos hDp p)).mpr hden_le
    have hsc : s ^ T.α ≤ (s / t) ^ η * t ^ T.α := by
      calc
        _ = (s / t) ^ T.α * t ^ T.α := by
          rw [Real.div_rpow hs.le ht.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos ht _).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hfracp hfrac hηα.le) (by positivity)
    apply (separated_centeredDilate_bound T ψ hψ hs ht hst x y hfar).trans
    change F * (s ^ T.α / D ^ p) ≤ _
    calc
      _ ≤ F * (((s / t) ^ η * t ^ T.α) * (2 ^ p * ((t + D) ^ p)⁻¹)) := by
        rw [div_eq_mul_inv]
        gcongr
      _ = (F * 2 ^ p) * (s / t) ^ η * (t ^ T.α / (t + D) ^ p) := by ring
      _ ≤ _ := by gcongr
  · let f := centeredDilate ψ hc t y
    let g : meanZeroTests d := ⟨centeredDilate ψ hc s x, centeredDilate_meanZero ψ hψ hs x⟩
    let θ := localCutoff x hs
    let near := localizedDifference θ f x
    have hg := centeredDilate_support ψ hψ hs x
    change ‖T f g.val‖ ≤ _
    rw [form_eq_local_add_tail T x hs f θ near g hg (localCutoff_eq_one x hs)
      (fun _ => rfl) (hcancel g)]
    have hsc : s / t ≤ (s / t) ^ η := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hfracp hfrac hη1.le
    have hsum :
        L * (t ^ d)⁻¹ * (s / t) + J * (t ^ d)⁻¹ * (s / t) ^ η ≤
          (L + J) * (t ^ d)⁻¹ * (s / t) ^ η := by
      rw [add_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hsc (by positivity : 0 ≤ L * (t ^ d)⁻¹)) le_rfl
    have hden_le : (t + D) ^ p ≤ 9 ^ p * t ^ p := by
      rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) ht.le]
      exact Real.rpow_le_rpow hden.le (by linarith [le_of_not_gt hfar]) hp
    have hdiv : (t ^ d)⁻¹ ≤ 9 ^ p * (t ^ T.α / (t + D) ^ p) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (Real.rpow_pos_of_pos hden p)).mpr
      rw [inv_mul_eq_div]
      apply (div_le_iff₀ (pow_pos ht d)).mpr
      rw [show t ^ p = t ^ T.α * t ^ d by
        rw [show p = T.α + (d : ℝ) by dsimp [p]; ring, Real.rpow_add ht, Real.rpow_natCast]] at hden_le
      simpa only [mul_assoc] using hden_le
    apply (norm_add_le _ _).trans
    apply (add_le_add (hlocal s t hs ht hst x y) (htail s t hs ht x y)).trans
    apply hsum.trans
    calc
      _ ≤ (L + J) * (9 ^ p * (t ^ T.α / (t + D) ^ p)) * (s / t) ^ η := by gcongr
      _ = ((L + J) * 9 ^ p) * (s / t) ^ η * (t ^ T.α / (t + D) ^ p) := by ring
      _ ≤ _ := by gcongr

private theorem weakBoundedness_adjoint (T : TestForm d) (hWB : WeakBoundedness T) :
    WeakBoundedness T.adjoint := by
  obtain ⟨N, hN, C, hC⟩ := hWB
  refine ⟨N, hN, C, ?_⟩
  intro x r hr f g hf hg
  change ‖star (T g f)‖ ≤ _
  rw [norm_star]
  exact hC x r hr g f hg hf

/-- The cancellative form has almost orthogonality in both position and scale. -/
theorem cancellativeKernelEstimate : Specs.FourierAN06.Testing.cancellativeKernelEstimateType := by
  intro d T hWB hcancel hcancelAdj ψ hψ η hη hηα hη1
  let T' := standardKernelAdjoint T
  have hWB' : WeakBoundedness T'.toTestForm := weakBoundedness_adjoint T.toTestForm hWB
  have hcancel' : ∀ g : meanZeroTests d, constantTestAction T'.toTestForm g = 0 := hcancelAdj
  have hηα' : η < T'.α := hηα
  obtain ⟨C, hC⟩ := one_cancellation_estimate T hWB hcancel ψ hψ hη hηα hη1
  obtain ⟨C', hC'⟩ := one_cancellation_estimate T' hWB' hcancel' ψ hψ hη hηα' hη1
  refine ⟨max C C', ?_⟩
  intro s t hs ht x y
  dsimp only
  rcases le_total s t with hst | hts
  · rw [max_eq_right hst, min_eq_left hst]
    refine (hC s t hs ht hst x y).trans ?_
    have hle : (C : ℝ) ≤ (max C C' : ℝ≥0) := NNReal.coe_le_coe.mpr (le_max_left _ _)
    gcongr
  · rw [max_eq_left hts, min_eq_right hts]
    have hh := hC' t s ht hs hts y x
    change ‖star (T (centeredDilate ψ _ t y) (centeredDilate ψ _ s x))‖ ≤
      (C' : ℝ) * (t / s) ^ η * (s ^ T.α / (s + ‖y - x‖) ^ ((d : ℝ) + T.α)) at hh
    rw [norm_star, norm_sub_rev y x] at hh
    refine hh.trans ?_
    have hle : (C' : ℝ) ≤ (max C C' : ℝ≥0) := NNReal.coe_le_coe.mpr (le_max_right _ _)
    gcongr

end

end FourierAN06.Testing
