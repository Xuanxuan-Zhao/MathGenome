import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Eigen
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.Holder
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.HeatExpansion
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
namespace FourVolumes.EQ01.HeatExpansion
open Spec Time Filter MeasureTheory Set Triple.Spec Forms.Spec
open scoped ContDiff Topology
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false

variable {𝕜 V H : Type} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  (T : {t : ℝ // 0 < t})

local instance finiteTime : IsFiniteMeasure (timeMeasure T) := by
  change IsFiniteMeasure (volume.restrict (Ioo 0 T.val))
  infer_instance

private theorem inside : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T.val :=
  (ae_restrict_mem measurableSet_Ioo).mono fun _ h => Ioo_subset_Icc_self h

private theorem pathMem {E : Type} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) : MemLp f 2 (timeMeasure T) := by
  obtain ⟨C,h⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T.val)).exists_bound_of_continuousOn
    hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C ((inside T).mono h)

variable [NormedSpace ℝ V] [IsScalarTower ℝ 𝕜 V]
private theorem energyBound (i : V →L[𝕜] H) (C : ℝ) (hC : 0 < C)
    (u v : ℝ → V) (hd : ∀ t, HasDerivAt u (v t) t)
    (he : ∀ t, ‖u t‖ ^ 2 ≤ C * (-2 * RCLike.re (inner 𝕜 (i (u t)) (i (v t)))))
    {b : ℝ} (hb : 0 ≤ b) :
    (∫ t in Ioo 0 b, ‖u t‖ ^ 2) ≤ C * (‖i (u 0)‖ ^ 2 - ‖i (u b)‖ ^ 2) := by
  letI := InnerProductSpace.rclikeToReal 𝕜 H
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have hi := (hc.norm.pow 2).intervalIntegrable (μ := volume) 0 b
  have hmono : MonotoneOn (fun t => -(C * ‖i (u t)‖ ^ 2) - ∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2)
      (Icc 0 b) := by
    have der (t : ℝ) := (((((i.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (hd t)).norm_sq.const_mul C).neg).sub
      (intervalIntegral.integral_hasDerivAt_right ((hc.norm.pow 2).intervalIntegrable 0 t)
        (hc.norm.pow 2).stronglyMeasurable.stronglyMeasurableAtFilter
        (hc.norm.pow 2).continuousAt))
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact (continuous_iff_continuousAt.mpr fun t => (der t).continuousAt).continuousOn
    · exact fun t _ => (der t).differentiableAt.differentiableWithinAt
    intro t _
    refine le_of_le_of_eq ?_ (der t).deriv.symm
    rw [real_inner_eq_re_inner 𝕜]
    change 0 ≤ -(C * (2 * RCLike.re (inner 𝕜 (i (u t)) (i (v t))))) - ‖u t‖ ^ 2
    linarith [he t]
  have h := hmono (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb
  dsimp only at h
  rw [intervalIntegral.integral_same, intervalIntegral.integral_of_le hb,
    integral_Ioc_eq_integral_Ioo] at h
  linarith

include 𝕜 in
private theorem pathNorm (s : Lp V 2 (timeMeasure T)) (u : ℝ → V)
    (h : ∀ᵐ t ∂timeMeasure T, s t = u t) :
    ‖s‖ ^ 2 = ∫ t in Ioo 0 T.val, ‖u t‖ ^ 2 := by
  letI := InnerProductSpace.rclikeToReal 𝕜 V
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht, real_inner_self_eq_norm_sq]

private theorem convergence (i : HilbertTriple 𝕜 V H) (A : Form 𝕜 V V)
    (C : ℝ) (hC : 0 < C) (ha : ∀ v, ‖v‖ ^ 2 ≤ C * (2 * RCLike.re (A v v)))
    (u v : ℕ → ℝ → V) (hd : ∀ m t, HasDerivAt (u m) (v m t) t)
    (he : ∀ m t, J i (v m t) = -A (u m t))
    (g : H) (hg : Tendsto (fun m => i.val (u m 0)) atTop (𝓝 g)) :
    ∃ (x : Lp V 2 (timeMeasure T)) (r : ℝ → H),
    IsRepresentative i T x r ∧ r 0 = g ∧
    TendstoUniformlyOn (fun m t => i.val (u m t)) r atTop (Icc 0 T.val) ∧
    ∃ s : ℕ → Lp V 2 (timeMeasure T), (∀ m, ∀ᵐ t ∂timeMeasure T, s m t = u m t) ∧
      Tendsto s atTop (𝓝 x) := by
  have hc (m) : Continuous (u m) := continuous_iff_continuousAt.mpr fun t => (hd m t).continuousAt
  have bnd (m n : ℕ) (b : ℝ) (hb : 0 ≤ b) :
      (∫ t in Ioo 0 b, ‖u m t - u n t‖ ^ 2) ≤
      C * (dist (i.val (u m 0)) (i.val (u n 0)) ^ 2 -
        dist (i.val (u m b)) (i.val (u n b)) ^ 2) := by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub]
    refine energyBound i.val C hC (fun t => u m t - u n t) (fun t => v m t - v n t)
      (fun t => (hd m t).sub (hd n t)) (fun t => ?_) hb
    have h : J i (v m t - v n t) = -A (u m t - u n t) := by
      rw [map_sub, he, he, map_sub, neg_sub_neg, neg_sub]
    change ‖u m t - u n t‖ ^ 2 ≤ C * (-2 * RCLike.re (J i (v m t - v n t) (u m t - u n t)))
    rw [h, ContinuousLinearMap.neg_apply, map_neg, neg_mul_neg]
    exact ha _
  have hu : UniformCauchySeqOn (fun m t => i.val (u m t)) atTop (Icc 0 T.val) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq ε hε
    refine ⟨N, fun m hm n hn t ht => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    have h := le_trans (integral_nonneg fun t => sq_nonneg _) (bnd m n t ht.1)
    have h' := nonneg_of_mul_nonneg_right h hC
    exact le_of_sq_le_sq (sub_nonneg.mp h') dist_nonneg
  let r := fun t => limUnder atTop (fun m => i.val (u m t))
  have hr : TendstoUniformlyOn (fun m t => i.val (u m t)) r atTop (Icc 0 T.val) :=
    hu.tendstoUniformlyOn_of_tendsto fun t ht =>
      tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hu.cauchySeq ht))
  let s := fun m => (pathMem T (hc m)).toLp (u m)
  have hs (m) : ∀ᵐ t ∂timeMeasure T, s m t = u m t := (pathMem T (hc m)).coeFn_toLp
  have cs : CauchySeq s := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hg.cauchySeq (ε / Real.sqrt C) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hn' := (lt_div_iff₀' (Real.sqrt_pos.mpr hC)).mp (hN m hm n hn)
    have hsq := pow_lt_pow_left₀ hn' (by positivity) (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt hC.le] at hsq
    rw [dist_eq_norm]
    apply lt_of_pow_lt_pow_left₀ 2 hε.le
    rw [pathNorm (𝕜 := 𝕜) T (s m - s n) (fun t => u m t - u n t) (by
      filter_upwards [Lp.coeFn_sub (s m) (s n), hs m, hs n] with t h a b
      rw [h, Pi.sub_apply, a, b])]
    exact lt_of_le_of_lt ((bnd m n _ T.property.le).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hC.le)) hsq
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete cs
  refine ⟨x,r,⟨hr.continuousOn (Eventually.frequently (Eventually.of_forall fun m =>
    (i.val.continuous.comp (hc m)).continuousOn)), ?_⟩,
    tendsto_nhds_unique (hr.tendsto_at (left_mem_Icc.mpr T.property.le)) hg,hr,s,hs,hx⟩
  obtain ⟨k,hk,hae⟩ := (tendstoInMeasure_of_tendsto_Lp hx).exists_seq_tendsto_ae
  filter_upwards [inside T, hae, ae_all_iff.mpr hs] with t ht h hst
  exact tendsto_nhds_unique ((hr.tendsto_at ht).comp hk.tendsto_atTop)
    (((i.val.continuous.tendsto _).comp h).congr' (Eventually.of_forall fun m =>
      congrArg i.val (hst (k m))))

private theorem weightedContinuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B : V →L[ℝ] E) {η : ℝ → ℝ} (hη : Continuous η) :
    Continuous (fun x : Lp V 2 (timeMeasure T) => ∫ t, η t • B (x t) ∂timeMeasure T) := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight B
  let a := (pathMem T hη).toLp η
  have h : ∀ x : Lp V 2 (timeMeasure T),
      L.lpPairing (timeMeasure T) 2 2 a x = ∫ t, η t • B (x t) ∂timeMeasure T := by
    intro x
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(pathMem T hη).coeFn_toLp] with t ht
    change a t = η t at ht
    rw [ht]
    rfl
  exact (L.lpPairing (timeMeasure T) 2 2 a).continuous.congr fun x => h x

private theorem testEnds {η : ℝ → ℝ} (h : IsTimeTest T η) : η 0 = 0 ∧ η T.val = 0 := by
  constructor
  · by_contra hn
    exact (lt_irrefl _) (h.2.2 (subset_tsupport η hn)).1
  · by_contra hn
    exact (lt_irrefl _) (h.2.2 (subset_tsupport η hn)).2

private theorem finiteWeak (i : HilbertTriple 𝕜 V H) (A : Form 𝕜 V V)
    (u v : ℝ → V) (hd : ∀ t, HasDerivAt u (v t) t) (he : ∀ t, J i (v t) = -A (u t))
    {η : ℝ → ℝ} (h : IsTimeTest T η) :
    (∫ t, deriv η t • J i (u t) ∂timeMeasure T) =
    ∫ t, η t • A (u t) ∂timeMeasure T := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  have h₁ : Continuous (fun t => deriv η t • J i (u t)) :=
    (h.1.continuous_deriv (by simp)).smul ((J i).continuous.comp hc)
  have h₂ : Continuous (fun t => η t • A (u t)) := h.1.continuous.smul (A.continuous.comp hc)
  have der (t : ℝ) : HasDerivAt (fun t => η t • J i (u t))
      (deriv η t • J i (u t) - η t • A (u t)) t := by
    have hh := ((h.1.differentiable (by simp) t).hasDerivAt).smul
      (((J i).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hd t))
    rw [add_comm] at hh
    change HasDerivAt _ (deriv η t • J i (u t) + η t • J i (v t)) t at hh
    rw [he, smul_neg, ← sub_eq_add_neg] at hh
    exact hh
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := T.val)
    (fun t _ => der t) ((h₁.sub h₂).intervalIntegrable 0 T.val)
  rw [intervalIntegral.integral_of_le T.property.le, integral_Ioc_eq_integral_Ioo] at eq
  change (∫ t, deriv η t • J i (u t) - η t • A (u t) ∂timeMeasure T) = _ at eq
  rw [
    integral_sub (μ := timeMeasure T) ((pathMem T h₁).integrable (by norm_num)) ((pathMem T h₂).integrable (by norm_num)),
    (testEnds T h).1, (testEnds T h).2] at eq
  apply sub_eq_zero.mp
  refine eq.trans ?_
  ext w
  change (0 : ℝ) • J i (u T.val) w - (0 : ℝ) • J i (u 0) w = (0 : 𝕜)
  simp

private theorem limitWeak (i : HilbertTriple 𝕜 V H) (A : Form 𝕜 V V)
    (u v : ℕ → ℝ → V) (hd : ∀ m t, HasDerivAt (u m) (v m t) t)
    (he : ∀ m t, J i (v m t) = -A (u m t))
    (x : Lp V 2 (timeMeasure T)) (s : ℕ → Lp V 2 (timeMeasure T))
    (hs : ∀ m, ∀ᵐ t ∂timeMeasure T, s m t = u m t) (hx : Tendsto s atTop (𝓝 x))
    (η : ℝ → ℝ) (h : IsTimeTest T η) :
    (∫ t, deriv η t • J i (x t) ∂timeMeasure T) =
    ∫ t, η t • A (x t) ∂timeMeasure T := by
  have l := (weightedContinuous T ((J i).restrictScalars ℝ)
    (h.1.continuous_deriv (by simp))).continuousAt.tendsto.comp hx
  have r := (weightedContinuous T (A.restrictScalars ℝ) h.1.continuous).continuousAt.tendsto.comp hx
  refine tendsto_nhds_unique (l.congr' ?_) r
  refine Eventually.of_forall fun m => ?_
  refine Eq.trans ?_ ((finiteWeak T i A _ _ (hd m) (he m) h).trans ?_)
  · exact integral_congr_ae ((hs m).mono fun t ht => by dsimp only; rw [ht]; rfl)
  · exact integral_congr_ae ((hs m).mono fun t ht => by dsimp only; rw [ht]; rfl)

private theorem primitive {f : ℝ → ℝ} (h : IsTimeTest T f)
    (hz : (∫ t, f t ∂timeMeasure T) = 0) :
    ∃ g, IsTimeTest T g ∧ deriv g = f := by
  let g := fun x => ∫ t in (0 : ℝ)..x, f t
  have hc := h.1.continuous
  have hd (t : ℝ) : HasDerivAt g (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hg : deriv g = f := funext fun t => (hd t).deriv
  refine ⟨g,⟨contDiff_infty_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,
    hg.symm ▸ h.1⟩, ?_⟩,hg⟩
  obtain ⟨z,hz₁,hz₂⟩ := exists_between T.property
  have hs := h.2.1.isCompact.insert z
  have hs' : insert z (tsupport f) ⊆ Ioo 0 T.val :=
    insert_subset ⟨hz₁,hz₂⟩ h.2.2
  obtain ⟨a,ha⟩ := hs.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b,hb⟩ := hs.exists_isGreatest (insert_nonempty _ _)
  have sub : tsupport g ⊆ Icc a b := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    change g x ≠ 0 at hx
    constructor
    · by_contra! hxa
      apply hx
      have eq : EqOn f (fun _ => 0) (uIcc 0 x) := by
        intro y hy
        by_contra hn
        exact (not_lt.mpr (ha.2 (mem_insert_of_mem _ (subset_tsupport f hn))))
          (lt_of_le_of_lt hy.2 (max_lt (hs' ha.1).1 hxa))
      exact (intervalIntegral.integral_congr eq).trans (by simp)
    · by_contra! hbx
      have eq : EqOn f (fun _ => 0) (uIcc x T.val) := by
        intro y hy
        by_contra hn
        exact (not_lt.mpr (hb.2 (mem_insert_of_mem _ (subset_tsupport f hn))))
          (lt_of_lt_of_le (lt_min hbx (hs' hb.1).2) hy.1)
      have hi := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 x) (hc.intervalIntegrable x T.val)
      rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_of_le T.property.le,
        integral_Ioc_eq_integral_Ioo] at hi
      apply hx
      simpa [g] using hi.trans hz
  exact ⟨isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) sub,
    sub.trans (Icc_subset_Ioo (hs' ha.1).1 (hs' hb.1).2)⟩

private theorem testDetermines {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T.val))
    (h : ∀ η, IsTimeTest T η → (∫ t, η t • f t ∂timeMeasure T) = 0) :
    EqOn f (fun _ => 0) (Icc 0 T.val) := by
  have hi : IntegrableOn f (Ioo 0 T.val) volume :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrableOn
    (fun η hη hη' hη'' => by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo 0 T.val)]
      · exact h η ⟨hη,hη',hη''⟩
      · intro t ht
        rw [show η t = 0 from by_contra fun hn => ht (hη'' (subset_tsupport η hn)), zero_smul])
  refine Measure.eqOn_Icc_of_ae_eq (μ := volume) T.property.ne ?_ hf continuousOn_const
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr hz

private theorem intOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T.val)) :
    Integrable f (timeMeasure T) :=
  (hf.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

private theorem weakConstant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : ContinuousOn f (Icc 0 T.val))
    (h : ∀ η, IsTimeTest T η → (∫ t, deriv η t • f t ∂timeMeasure T) = 0) :
    ∀ t ∈ Icc 0 T.val, f t = f 0 := by
  obtain ⟨ψ,hψ,hp⟩ : ∃ ψ, IsTimeTest T ψ ∧ (∫ t, ψ t ∂timeMeasure T) ≠ 0 := by
    by_contra! hn
    have eq := testDetermines T (f := fun _ => (1 : ℝ)) continuousOn_const
      (fun η hη => by simpa [smul_eq_mul] using hn η hη)
    exact one_ne_zero (eq (left_mem_Icc.mpr T.property.le))
  let p := ∫ t, ψ t ∂timeMeasure T
  let c := p⁻¹ • ∫ t, ψ t • f t ∂timeMeasure T
  have eq : EqOn (fun t => f t - c) (fun _ => 0) (Icc 0 T.val) := by
    apply testDetermines T (hf.sub continuousOn_const)
    intro η hη
    let a := ∫ t, η t ∂timeMeasure T
    let b := a * p⁻¹
    have hb : IsTimeTest T (fun t => η t - b * ψ t) :=
      ⟨hη.1.sub (contDiff_const.mul hψ.1), hη.2.1.sub (hψ.2.1.mul_left),
       (tsupport_sub _ _).trans (union_subset hη.2.2 (tsupport_mul_subset_right.trans hψ.2.2))⟩
    have hz : (∫ t, η t - b * ψ t ∂timeMeasure T) = 0 := by
      rw [integral_sub (g := fun t => b * ψ t) (intOn T hη.1.continuous.continuousOn)
        (intOn T (continuous_const.mul hψ.1.continuous).continuousOn), integral_const_mul]
      change a - a * p⁻¹ * p = 0
      rw [mul_assoc, inv_mul_cancel₀ hp, mul_one, sub_self]
    obtain ⟨g,hg,dg⟩ := primitive T hb hz
    have he := h g hg
    rw [dg] at he
    simp only [sub_smul, mul_smul] at he
    have hi := intOn T (hη.1.continuous.continuousOn.smul hf)
    have hj := intOn T (hψ.1.continuous.continuousOn.smul hf)
    rw [integral_sub (f := fun t => η t • f t) (g := fun t => b • (ψ t • f t)) hi (hj.smul b), integral_smul] at he
    change (∫ t, η t • (f t - c) ∂timeMeasure T) = 0
    simp only [smul_sub]
    rw [integral_sub (f := fun t => η t • f t) (g := fun t => η t • c) hi (intOn T (hη.1.continuous.continuousOn.smul continuousOn_const)),
      integral_smul_const]
    unfold c
    rw [smul_smul]
    exact he
  intro t ht
  exact (sub_eq_zero.mp (eq ht)).trans (sub_eq_zero.mp (eq (left_mem_Icc.mpr T.property.le))).symm

private theorem odeUnique {f : ℝ → 𝕜} (hf : ContinuousOn f (Icc 0 T.val)) (lam : ℝ)
    (h : ∀ η, IsTimeTest T η → (∫ t, deriv η t • f t ∂timeMeasure T) =
      ∫ t, η t • ((lam : 𝕜) * f t) ∂timeMeasure T) :
    ∀ t ∈ Icc 0 T.val, Real.exp (lam * t) • f t = f 0 := by
  let w := fun t => Real.exp (lam * t)
  have hw : ContDiff ℝ ∞ w := (contDiff_const.mul contDiff_id).exp
  have hc := hw.continuous
  have aux : ∀ η, IsTimeTest T η →
      (∫ t, deriv η t • (w t • f t) ∂timeMeasure T) = 0 := by
    intro η hη
    have ht : IsTimeTest T (fun t => w t * η t) :=
      ⟨hw.mul hη.1, hη.2.1.mul_left, tsupport_mul_subset_right.trans hη.2.2⟩
    have he := h _ ht
    have hd (t) : deriv (fun t => w t * η t) t =
        w t * lam * η t + w t * deriv η t := by
      have dw : HasDerivAt w (w t * lam) t := by
        simpa [w] using (((hasDerivAt_id' t).const_mul lam).exp)
      exact (dw.mul ((hη.1.differentiable (by simp) t).hasDerivAt)).deriv
    simp only [hd, add_smul] at he
    rw [integral_add (f := fun t => (w t * lam * η t) • f t) (g := fun t => (w t * deriv η t) • f t) (intOn T (((hc.mul continuous_const).mul hη.1.continuous).continuousOn.smul hf))
      (intOn T ((hc.mul (hη.1.continuous_deriv (by simp))).continuousOn.smul hf))] at he
    have e₁ : (fun t => (w t * lam * η t) • f t) =
        (fun t => (w t * η t) • ((lam : 𝕜) * f t)) := by
      funext t
      rw [mul_right_comm, mul_smul, RCLike.real_smul_eq_coe_mul lam]
    rw [e₁, add_eq_left] at he
    simpa only [smul_smul, mul_comm] using he
  intro t ht
  simpa [w] using weakConstant T (hc.continuousOn.smul hf) aux t ht

private theorem modal (i : HilbertTriple 𝕜 V H) (A : Form 𝕜 V V) (tests : Set V)
    (dense : Dense tests) (e : V) (lam : ℝ)
    (eig : ∀ v, A v e = (lam : 𝕜) * inner 𝕜 (i.val e) (i.val v))
    (x : Lp V 2 (timeMeasure T)) (u : ℝ → H) (hr : IsRepresentative i T x u)
    (hw : Interior i A tests T x) (η : ℝ → ℝ) (h : IsTimeTest T η) :
    (∫ t, deriv η t • inner 𝕜 (i.val e) (u t) ∂timeMeasure T) =
    ∫ t, η t • ((lam : 𝕜) * inner 𝕜 (i.val e) (u t)) ∂timeMeasure T := by
  let L : Antidual 𝕜 V →L[𝕜] 𝕜 := ContinuousLinearMap.apply' 𝕜 (starRingEnd 𝕜) e
  have aux (B : Form 𝕜 V V) (a : ℝ → ℝ) (ha : Continuous a) :
      (∫ t, a t • B (x t) ∂timeMeasure T) e = ∫ t, a t • B (x t) e ∂timeMeasure T := by
    have hi : Integrable (fun t => a t • B (x t)) (timeMeasure T) :=
      memLp_one_iff_integrable.mp ((pathMem T ha).smul (B.comp_memLp x))
    exact (L.integral_comp_comm hi).symm
  have eq : (∫ t, deriv η t • J i (x t) ∂timeMeasure T) e =
      (∫ t, η t • A (x t) ∂timeMeasure T) e :=
    EqOn.closure (f := ⇑(∫ t, deriv η t • J i (x t) ∂timeMeasure T))
      (g := ⇑(∫ t, η t • A (x t) ∂timeMeasure T)) (fun v hv => hw η h v hv)
      (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) (dense e)
  rw [aux _ _ (h.1.continuous_deriv (by simp)), aux _ _ h.1.continuous] at eq
  refine Eq.trans (integral_congr_ae ?_) (eq.trans (integral_congr_ae ?_))
  · filter_upwards [hr.2] with t ht
    rw [ht]
    rfl
  · filter_upwards [hr.2] with t ht
    rw [ht, eig]

private theorem assemble (i : HilbertTriple 𝕜 V H) (A : Form 𝕜 V V) (tests : Set V)
    (dense : Dense tests) (e : ℕ → V) (ev : ℕ → ℝ)
    (eig : ∀ j v, A v (e j) = (ev j : 𝕜) * inner 𝕜 (i.val (e j)) (i.val v))
    (total : ∀ z : H, (∀ j, inner 𝕜 (i.val (e j)) z = 0) → z = 0)
    (C : ℝ) (hC : 0 < C) (ha : ∀ v, ‖v‖ ^ 2 ≤ C * (2 * RCLike.re (A v v)))
    (u v : ℕ → ℝ → V) (hd : ∀ m t, HasDerivAt (u m) (v m t) t)
    (he : ∀ m t, J i (v m t) = -A (u m t))
    (g : H) (hg : Tendsto (fun m => i.val (u m 0)) atTop (𝓝 g)) :
    Conclusion i A tests T g u (fun z j => inner 𝕜 (i.val (e j)) z) ev := by
  obtain ⟨x,r,hr,h0,hu,s,hs,hx⟩ := convergence T i A C hC ha u v hd he g hg
  have hw := limitWeak T i A u v hd he x s hs hx
  have hint : Interior i A tests T x := fun η h z _ => DFunLike.congr_fun (hw η h) z
  let d := (-A).compLp x
  have de : ∀ᵐ t ∂timeMeasure T, d t = -A (x t) := (-A).coeFn_compLp x
  let p : EnergyPair 𝕜 V T := WithLp.toLp 2 (x,d)
  refine ⟨p,r,hr,h0,hu,⟨s,hs,hx⟩,hint,⟨?_,?_,r,hr,h0⟩,?_⟩
  · change HasEnergyDeriv i T x d
    have hi : IntegrableOn (fun t => J i (x t)) (timeInterval T) volume :=
      ((J i).comp_memLp x).integrable (by norm_num)
    have hj : IntegrableOn (⇑d) (timeInterval T) volume := (Lp.memLp d).integrable (by norm_num)
    refine ⟨hi.locallyIntegrableOn,hj.locallyIntegrableOn,fun η h => ?_⟩
    rw [hw η h, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [de] with t ht
    rw [ht, smul_neg]
  · filter_upwards [de] with t ht
    exact (congrArg (· + A (x t)) ht).trans (neg_add_cancel _)
  intro y w hy hw0 hw'
  have ode := fun j => modal T i A tests dense (e j) (ev j) (eig j) y w hy hw'
  have eq : EqOn w r (Icc 0 T.val) := by
    intro t ht
    apply sub_eq_zero.mp
    apply total
    intro j
    rw [inner_sub_right]
    apply sub_eq_zero.mpr
    have a := odeUnique T (continuousOn_const.inner (𝕜 := 𝕜) hy.1) _ (ode j) t ht
    have b := odeUnique T (continuousOn_const.inner (𝕜 := 𝕜) hr.1) _
      (modal T i A tests dense (e j) (ev j) (eig j) x r hr hint) t ht
    rw [hw0] at a
    rw [h0] at b
    exact smul_right_injective _ (Real.exp_pos _).ne' (a.trans b.symm)
  refine ⟨ode,eq,?_⟩
  apply Lp.ext
  filter_upwards [inside T,hy.2,hr.2] with t ht a b
  exact i.property.1 (a.symm.trans ((eq ht).trans b))

private theorem series (i : HilbertTriple 𝕜 V H) (A : Form 𝕜 V V) (tests : Set V)
    (dense : Dense tests) (e : ℕ → V) (ev : ℕ → ℝ)
    (symm : ∀ x y, A x y = star (A y x))
    (eig : ∀ j v, A v (e j) = (ev j : 𝕜) * inner 𝕜 (i.val (e j)) (i.val v))
    (total : ∀ z : H, (∀ j, inner 𝕜 (i.val (e j)) z = 0) → z = 0)
    (C : ℝ) (hC : 0 < C) (ha : ∀ v, ‖v‖ ^ 2 ≤ C * (2 * RCLike.re (A v v)))
    (g : H) (c : ℕ → 𝕜)
    (hg : Tendsto (fun m => i.val (∑ j ∈ Finset.range m, c j • e j)) atTop (𝓝 g)) :
    Conclusion i A tests T g
      (fun m t => ∑ j ∈ Finset.range m, Real.exp (-ev j * t) • (c j • e j))
      (fun z j => inner 𝕜 (i.val (e j)) z) ev := by
  have hmode (j) : A (e j) = ev j • J i (e j) := by
    ext z
    rw [symm,eig]
    change star ((ev j : 𝕜) * inner 𝕜 (i.val (e j)) (i.val z)) =
      ev j • inner 𝕜 (i.val z) (i.val (e j))
    rw [star_mul, RCLike.star_def, inner_conj_symm,
      RCLike.conj_ofReal, RCLike.real_smul_eq_coe_mul, mul_comm]
  refine assemble T i A tests dense e ev eig total C hC ha _
    (fun m t => ∑ j ∈ Finset.range m, (Real.exp (-ev j * t) * -ev j) • (c j • e j))
    ?_ ?_ g ?_
  · intro m t
    refine HasDerivAt.fun_sum (A := fun j t => Real.exp (-ev j * t) • (c j • e j)) ?_
    intro j _
    have h : HasDerivAt (fun t => Real.exp (-ev j * t)) (Real.exp (-ev j * t) * -ev j) t := by
      simpa using (((hasDerivAt_id' t).const_mul (-ev j)).exp)
    exact h.smul_const _
  · intro m t
    rw [map_sum, map_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [(J i).map_smul_of_tower (Real.exp (-ev j * t) * -ev j),
      A.map_smul_of_tower (Real.exp (-ev j * t)), (J i).map_smul (c j), A.map_smul (c j), hmode]
    ext z
    change (Real.exp (-ev j * t) * -ev j) • (c j • J i (e j) z) =
      -(Real.exp (-ev j * t) • (c j • (ev j • J i (e j) z)))
    rw [mul_smul, neg_smul, smul_neg, smul_comm (ev j) (c j)]
  · simpa only [mul_zero, Real.exp_zero, one_smul] using hg

open Spatial.Spec Modes.Spec GradientNorm.Spec
open private vanishes from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Eigen

set_option maxHeartbeats 5000000 in
theorem heatSeries : Spec.HeatSeries := by
  intro d K inst Ω e ev hb g T
  obtain ⟨_,_,_,_,hinj,hdense,_⟩ := DirichletEmbedding.embedding K Ω
  let i : HilbertTriple K (H10 K Ω) (Spatial.Spec.Lp K Ω 2) :=
    ⟨P201.hZeroUnderlying Ω,hinj,hdense⟩
  refine ⟨i,rfl,?_⟩
  obtain ⟨C,hC,hbnd⟩ := GradientNorm.poincare (Nat.succ_pos d) K Ω
    (P201.Dirichlet.lipschitz_isBounded Ω hb.2.1)
  have stiffness_eq (x y : H10 K Ω) : stiffness K Ω x y =
      inner K (P201.hGradient y.val) (P201.hGradient x.val) := by
    change inner K (gradMap K Ω y) (gradMap K Ω x) = _
    rw [GradientNorm.gradMap_apply, GradientNorm.gradMap_apply]
  refine series T i (stiffness K Ω)
    {v | P201.hToW K Ω 1 v.val ∈ P102.U4.smoothSobolevSubmodule K Ω 1 2}
    ?_ e ev ?_ ?_ ?_ (C ^ 2 / 2) (by positivity) ?_ g (coefficient e g)
    ((Eigen.eigenExpansion hb).2.2.2.2.1 g)
  · intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    let S := (P102.U4.smoothSobolevSubmodule K Ω 1 2).comap (P201.hToW K Ω 1).toLinearMap
    have hx : x.val ∈ closure (S : Set (Spatial.Spec.H K Ω 1)) := x.property
    obtain ⟨y,hy,hd⟩ := Metric.mem_closure_iff.mp hx ε hε
    exact ⟨⟨y,subset_closure hy⟩,hy,hd⟩
  · intro x y
    rw [stiffness_eq, stiffness_eq, RCLike.star_def, inner_conj_symm]
  · intro j v
    rw [stiffness_eq]
    exact hb.2.2.2.2.2 j v
  · exact vanishes (𝕜 := K) (fun j => i.val (e j)) hb.2.2.2.1
  · intro v
    rw [stiffness_eq, inner_self_eq_norm_sq]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hbnd v).2 2
    rw [mul_pow] at h
    exact h.trans_eq (by ring)

end FourVolumes.EQ01.HeatExpansion
