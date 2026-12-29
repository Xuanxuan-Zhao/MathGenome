import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.D01_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SignInverse
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Mul

noncomputable section
open Filter Topology MeasureTheory Complex
open scoped ContDiff
namespace JointExpansions.AN19.D01_02
open Flat Transmission AN16

private lemma rho_one (ξ : E 1) : rho ξ = Real.sqrt (1 + (ξ 0)^2) := by
  simp [rho, EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sq_sqrt (sq_nonneg _)]

private lemma ratio (t : ℝ) :
    |t / Real.sqrt (1+t^2) - 1| ≤ (1+t^2)⁻¹ ∨ t < 0 := by
  by_cases ht : t < 0
  · exact .inr ht
  left
  let r := Real.sqrt (1+t^2)
  have hr : 0 < r := by unfold r; positivity
  have hs : r^2 = 1+t^2 := Real.sq_sqrt (by positivity)
  have hle : t ≤ r := by nlinarith
  change |t / r - 1| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hr).mpr hle)), ← hs]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left hle (le_of_not_gt ht)]

lemma error_bound (ξ : E 1) :
    ‖multiplier ξ - -I * signSymbol ξ‖ ≤ (1 + (ξ 0)^2)⁻¹ := by
  rw [multiplier, ← mul_sub, norm_mul, norm_neg, norm_I, one_mul]
  rcases lt_trichotomy 0 (ξ 0) with h|h|h
  · rw [signSymbol, ite_eq_left h, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact (ratio _).resolve_right h.not_gt
  · simp [signSymbol, ← h]
  · rw [signSymbol, ite_eq_right h.not_gt, ite_eq_left h, ← ofReal_one, ← ofReal_neg,
      ← ofReal_sub, norm_real, Real.norm_eq_abs, ← abs_neg]
    have a := (ratio (-(ξ 0))).resolve_right (by linarith)
    simpa [neg_sq, neg_div, sub_eq_add_neg, add_comm] using a

lemma integrable_error :
    Integrable (fun ξ : E 1 => multiplier ξ - -I * signSymbol ξ) := by
  let e : E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
  apply ((he.integrable_comp_emb e.measurableEmbedding).mpr integrable_inv_one_add_sq).mono'
  · unfold multiplier signSymbol
    apply Measurable.aestronglyMeasurable
    apply Measurable.sub (by fun_prop)
    apply Measurable.mul measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const)
  · exact Eventually.of_forall error_bound

theorem principal : Expected.principal := by
  intro χ b h x hx ξ hξ
  let a : Sym 1 := fun z => b 0 z - -I * signSymbol z.2
  have hom : HomogeneousOn (Xclosed 0) 0 a := by
    intro y hy η hη r hr
    have hb := (h.2.2.1 0).1 y hy η hη r hr
    simp at hb
    simp [a, hb, signSymbol, mul_pos_iff_of_pos_left hr, show r * η 0 < 0 ↔ η 0 < 0 by rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left hr, neg_pos]]
  apply sub_eq_zero.mp
  apply C01_01.homogeneous_vanishes hom _ x hx ξ hξ
  intro y hy
  obtain ⟨R,hR⟩ := h.2.1.2.2
  obtain ⟨C,hC,hb⟩ := (h.2.2.2 1 one_pos).2 {y} (Set.singleton_subset_iff.mpr hy)
    isCompact_singleton 0 0
  refine ⟨C+1,R,fun η hη => ?_⟩
  have he := hb y rfl η
  simp [closedMixed, closedPartials, show coords (0 : MI 1) = [] by rfl, Real.rpow_neg_one, remainderSym, symbol, hR η hη] at he
  have hp : 1 ≤ rho η := by
    unfold rho
    exact Real.one_le_sqrt.mpr (by simp)
  have herr : ‖multiplier η - -I * signSymbol η‖ ≤ (rho η)⁻¹ := by
    apply (error_bound η).trans
    apply inv_anti₀ (by linarith : 0 < rho η)
    have hs : rho η ^ 2 = 1 + (η 0)^2 := by rw [rho_one, Real.sq_sqrt (by positivity)]
    nlinarith
  dsimp [a]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (multiplier η) _).trans
  rw [norm_sub_rev, zero_sub, Real.rpow_neg_one, add_mul, one_mul]
  exact add_le_add he herr

theorem failure : Expected.failure := by
  rintro ⟨χ,b,h,hp⟩
  have e := hp 0 0 0 0
  have hn (t : ℝ) (ht : t ≠ 0) : point (0 : E 0) t ≠ 0 := by
    intro eq
    exact ht (congrArg (fun z : E 1 => z 0) eq)
  have hx : point (0 : E 0) 0 ∈ Xclosed 0 := by change (0 : ℝ) ≤ 0; exact le_rfl
  simp [normalJet, coords, closedPartials, principal χ b h _ hx _ (hn (-1) (by norm_num)),
    principal χ b h _ hx _ (hn 1 one_ne_zero)] at e
  have pt (t : ℝ) : (point (0 : E 0) t) 0 = t := rfl
  norm_num [signSymbol, pt] at e

open P102.Specs.U3.TemperedFourier

theorem singular_kernel : ∃ s : Tempered 1,
    Induces s (fun ξ => -I * signSymbol ξ) ∧
      ∀ φ, inverseFourierDual s φ = (Real.pi : ℂ)⁻¹ * pv φ := by
  obtain ⟨s,p,hs,hp,h⟩ := SignInverse.identity
  refine ⟨-I • s, ?_, ?_⟩
  · intro φ
    obtain ⟨hi,he⟩ := hs φ
    constructor
    · simpa [mul_assoc] using hi.const_mul (-I)
    · change -I * s φ = _
      rw [he, ← integral_const_mul]
      simp [mul_assoc]
  · intro φ
    change -I * inverseFourierDual s φ = _
    rw [h]
    change -I * (I / (Real.pi : ℂ) * p φ) = _
    rw [hp, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]

lemma smooth_multiplier : ContDiff ℝ ∞ multiplier := by
  have h : ContDiff ℝ ∞ (fun ξ : E 1 => ξ 0) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).contDiff
  exact contDiff_const.mul (ofRealCLM.contDiff.comp
    (h.div ((contDiff_const.add (h.pow 2)).sqrt (by intro x; dsimp; positivity))
      (by intro x; dsimp; positivity)))

lemma inverse_bound {f : E 1 → ℂ} {B : E 1 → ℝ} (hB : Integrable B)
    (hf : ∀ ξ, ‖f ξ‖ ≤ B ξ) (x : E 1) :
    ‖inverseFourier f x‖ ≤ ‖((2 * (Real.pi : ℂ)) ^ 1)⁻¹‖ * ∫ ξ, B ξ := by
  rw [inverseFourier, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply norm_integral_le_of_norm_le hB
  filter_upwards with ξ
  rw [norm_mul, norm_exp]
  simpa using hf ξ

lemma cutoff_inverse {f χ : E 1 → ℂ} (hf : Integrable f)
    (hc : FrequencyCutoff χ) (x : E 1) :
    Tendsto (fun ε : ℝ => inverseFourier (fun ξ => f ξ * χ (ε • ξ)) x)
      (𝓝[>] 0) (𝓝 (inverseFourier f x)) := by
  obtain ⟨M,hM⟩ := hc.2.1.exists_bound_of_continuous hc.1.continuous
  unfold inverseFourier euclideanVolume
  apply tendsto_const_nhds.mul
  apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖f ξ‖ * M)
  · filter_upwards with ε
    apply AEStronglyMeasurable.mul
    · apply Continuous.aestronglyMeasurable
      unfold dot
      fun_prop
    exact hf.aestronglyMeasurable.mul
      (hc.1.continuous.comp ((continuous_const (y := ε)).smul continuous_id)).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with ξ
    rw [norm_mul, norm_exp, norm_mul]
    simpa using mul_le_mul_of_nonneg_left (hM (ε • ξ)) (norm_nonneg (f ξ))
  · exact hf.norm.mul_const M
  filter_upwards with ξ
  have h : Tendsto (fun ε : ℝ => ε • ξ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi 0) (continuous_id.smul (continuous_const (y := ξ))).continuousAt
      : Tendsto (fun ε : ℝ => ε • ξ) (𝓝[>] 0) (𝓝 ((0 : ℝ) • ξ)))
  apply tendsto_const_nhds.congr'
  filter_upwards [h.eventually hc.2.2] with ε he
  simp [he]

lemma zero_extension {u : E 1 → ℂ} (hu : compactSmoothUpTo (n := 0) u) :
    Integrable (ePlus (n := 0) (rPlus u)) := by
  obtain ⟨hs,K,hK,h⟩ := hu
  have hc : IsClosed (Xclosed 0) := isClosed_le continuous_const (by fun_prop)
  have ho : IsOpen (X 0) := isOpen_lt continuous_const (by fun_prop)
  have hsub : X 0 ⊆ Xclosed 0 := fun x hx => le_of_lt (show 0 < x (Fin.last 0) from hx)
  have hi : IntegrableOn u (K ∩ Xclosed 0) :=
    (hs.continuousOn.mono Set.inter_subset_right).integrableOn_compact (hK.inter_right hc)
  have hmeas := (hK.measurableSet.inter ho.measurableSet)
  have ha := (integrable_indicator_iff hmeas).mpr
    (hi.mono_set (Set.inter_subset_inter_right K hsub))
  convert ha using 1
  funext x
  by_cases hx : x ∈ X 0
  · by_cases hk : x ∈ K
    · simp [Set.indicator, ePlus, rPlus, hx, hk]
    · simp [Set.indicator, ePlus, rPlus, hx, hk, h x (hsub hx) hk]
  · simp [Set.indicator, ePlus, hx]

lemma measurable_inverse (f : E 1 → ℂ) (hf : Measurable f) :
    Measurable (inverseFourier f) := by
  unfold inverseFourier euclideanVolume
  apply Measurable.const_mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry dot
  fun_prop

def regularOutput (f u : E 1 → ℂ) (x : ↥(X 0)) :=
  ∫ z, inverseFourier f (x.val - z) * ePlus (n := 0) (rPlus u) z

lemma regular_bounded {f u : E 1 → ℂ} (hf : Integrable f)
    (hu : compactSmoothUpTo (n := 0) u) :
    ∃ C : ℝ, ∀ x, ‖regularOutput f u x‖ ≤ C := by
  let B := ‖((2 * (Real.pi : ℂ)) ^ 1)⁻¹‖ * ∫ ξ, ‖f ξ‖
  have hi := (zero_extension hu).norm.const_mul B
  refine ⟨_, fun x => norm_integral_le_of_norm_le hi ?_⟩
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (inverse_bound hf.norm (fun _ => le_rfl) _) (norm_nonneg _)

lemma regular_action {f u : E 1 → ℂ} (hf : Integrable f) (hm : Measurable f)
    (hu : compactSmoothUpTo (n := 0) u) :
    TruncatedAction (n := 0) (fun z => f z.2) u (regularOutput f u) := by
  intro χ hc x
  obtain ⟨M,hM⟩ := hc.2.1.exists_bound_of_continuous hc.1.continuous
  have hi := hf.norm.mul_const M
  let B := ‖((2 * (Real.pi : ℂ)) ^ 1)⁻¹‖ * ∫ ξ, ‖f ξ‖ * M
  have hj := (zero_extension hu).norm.const_mul B
  unfold cutoffTruncation rPlus cutoffKernel regularOutput euclideanVolume
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hj
  · filter_upwards with z
    exact (cutoff_inverse hf hc (x.val - z)).mul tendsto_const_nhds
  · filter_upwards with ε
    exact ((measurable_inverse _ (hm.mul (hc.1.continuous.comp
      ((continuous_const (y := ε)).smul continuous_id)).measurable)).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul
          (zero_extension hu).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with z
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply inverse_bound hi
    intro ξ
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)

private lemma regular_pair {u : E 1 → ℂ} (hu : compactSmoothUpTo (n := 0) u)
    (f : E 1 → ℂ) (hf : Integrable f) (hm : Measurable f) :
    ∃ v, TruncatedAction (n := 0) (fun z => f z.2) u v ∧
      ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C :=
  ⟨regularOutput f u, regular_action hf hm hu, regular_bounded hf hu⟩

set_option maxHeartbeats 600000 in
theorem error_action {u : E 1 → ℂ} (hu : compactSmoothUpTo (n := 0) u) :
    ∃ v, TruncatedAction (n := 0) (fun z => multiplier z.2 - -I * signSymbol z.2) u v ∧
      ∃ C : ℝ, ∀ x, ‖v x‖ ≤ C := by
  let f := fun ξ : E 1 => multiplier ξ - -I * signSymbol ξ
  have hi : Integrable f := integrable_error
  have hm : Measurable f := by
    unfold f
    apply Measurable.sub smooth_multiplier.continuous.measurable
    apply Measurable.mul measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
      (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const)
  exact regular_pair hu f hi hm

lemma interval_damped (t a ε : ℝ) (he : 0 < ε) :
    (∫ s in (0 : ℝ)..a, (t-s) / ((t-s)^2 + ε^2)) =
      (Real.log (t^2 + ε^2) - Real.log ((t-a)^2 + ε^2)) / 2 := by
  let F := fun s : ℝ => -Real.log ((t-s)^2 + ε^2) / 2
  have h (s : ℝ) : HasDerivAt F ((t-s) / ((t-s)^2 + ε^2)) s := by
    have d := (((((hasDerivAt_id' s).const_sub t).pow 2).add_const (ε^2)).log
      (by simp only [Pi.pow_apply]; positivity)).neg.div_const 2
    convert d using 1
    simp only [Pi.pow_apply]
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun s _ => h s)]
  · simp only [F, sub_zero]
    ring
  · exact (show Continuous (fun s : ℝ => (t-s) / ((t-s)^2 + ε^2)) by
      fun_prop (disch := intro x; positivity)).intervalIntegrable _ _

lemma interval_limit {t a : ℝ} (ht : 0 < t) (ha : t < a) :
    Tendsto (fun ε : ℝ => ∫ s in (0 : ℝ)..a, (t-s) / ((t-s)^2 + ε^2))
      (𝓝[>] 0) (𝓝 (Real.log t - Real.log (a-t))) := by
  have h : ContinuousAt (fun ε : ℝ =>
      (Real.log (t^2 + ε^2) - Real.log ((t-a)^2 + ε^2)) / 2) 0 := by
    have hh : t-a ≠ 0 := sub_ne_zero.mpr ha.ne
    fun_prop (disch := simp [ht.ne', hh])
  have l := (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at l
  rw [show (t-a)^2 = (a-t)^2 by ring, Real.log_pow, Real.log_pow] at l
  push_cast at l
  rw [show Real.log t - Real.log (a-t) = (2 * Real.log t - 2 * Real.log (a-t)) / 2 by ring]
  apply l.congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [show (a-t)^2 = (t-a)^2 by ring]
  exact (interval_damped t a ε he).symm

private def phase (t : ℝ) : ℂ := if 0 < t then -I else I

private lemma phase_local {t : ℝ} (ht : t ≠ 0) :
    ∀ᶠ y in 𝓝 t, phase y = phase t := by
  rcases ht.lt_or_gt with h|h
  · filter_upwards [gt_mem_nhds h] with y hy
    simp [phase, h.not_gt, (show y < 0 from hy).not_gt]
  · filter_upwards [lt_mem_nhds h] with y hy
    simp [phase, h, (show 0 < y from hy)]

private def profile : ℕ → ℝ → ℝ
  | 0 => fun s => (Real.sqrt (1+s^2))⁻¹
  | n+1 => dslope (profile n) 0

private lemma profile_smooth (n : ℕ) : ContDiff ℝ ω (profile n) := by
  induction n with
  | zero =>
    unfold profile
    fun_prop (disch := intro x; positivity)
  | succ n ih =>
    rw [profile, contDiff_iff_contDiffAt]
    intro s
    by_cases hs : s = 0
    · subst s
      obtain ⟨p,hp⟩ := ih.contDiffAt.analyticAt (x := 0)
      exact (show AnalyticAt ℝ (dslope (profile n) 0) 0 from
        ⟨_,hp.has_fpower_series_dslope_fslope⟩).contDiffAt
    · apply ((ih.contDiffAt.sub (contDiffAt_const (c := profile n 0))).div
        contDiffAt_id hs).congr_of_eventuallyEq
      filter_upwards [eventually_ne_nhds hs] with y hy
      simp [dslope_of_ne _ hy, slope_def_field]

/- On each ray the inverse frequency is a smooth coordinate at infinity.
The factor outside the smooth profile records the order of vanishing. -/
private def Decays (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧
    ∀ t : ℝ, 2 < |t| → f t = phase t * ↑(t⁻¹ ^ n * g t⁻¹)

private lemma Decays.diff {n : ℕ} {f : ℝ → ℂ} (h : Decays n f) :
    Decays (n+1) (deriv f) := by
  obtain ⟨hf,g,hg,e⟩ := h
  have hd : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  refine ⟨(contDiff_infty_iff_deriv.mp hf).2,
    fun s => -(n : ℝ) * g s - s * deriv g s, by fun_prop, ?_⟩
  intro t ht
  have hn : t ≠ 0 := abs_pos.mp (by linarith)
  have hi := hasDerivAt_inv hn
  have d := (((hi.pow n).mul (((hg.differentiable (by simp)) _).hasDerivAt.comp t hi)).ofReal_comp).const_mul (phase t)
  have he : f =ᶠ[𝓝 t] (fun y : ℝ => phase t * ↑(y⁻¹ ^ n * g y⁻¹)) := by
    filter_upwards [phase_local hn, (continuousAt_id.abs.eventually (lt_mem_nhds ht))] with y hy hy'
    rw [e y hy', hy]
  rw [(d.congr_of_eventuallyEq he).deriv]
  simp only [Function.comp_apply, Pi.pow_apply, inv_pow]
  congr 2
  cases n with
  | zero => simp; ring
  | succ n =>
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]
    ring

private lemma Decays.bound {n : ℕ} {f : ℝ → ℂ} (h : Decays n f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : E 1, ‖f (ξ 0)‖ ≤ C * rho ξ ^ (-(n : ℝ)) := by
  obtain ⟨hf,g,hg,e⟩ := h
  let w := fun t : ℝ => Real.sqrt (1+t^2)
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (f := fun t => ‖f t‖ * w t ^ n) (by apply Continuous.continuousOn; exact hf.continuous.norm.mul (by unfold w; fun_prop))
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  refine ⟨max 0 (max A (2^n * B)), le_max_left _ _, fun ξ => ?_⟩
  rw [rho_one, Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  apply le_max_of_le_right
  let t := ξ 0
  change ‖f t‖ * w t ^ n ≤ _
  by_cases ht : 2 < |t|
  · apply le_max_of_le_right
    have hp : 0 < |t| := by linarith
    have hs : |t⁻¹| ≤ 1 := by rw [abs_inv]; exact inv_le_one_of_one_le₀ (by linarith)
    have hg' := hB _ (abs_le.mp hs)
    have hw : |t⁻¹| * w t ≤ 2 := by
      rw [abs_inv, inv_mul_le_iff₀ hp]
      unfold w
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [sq_abs t, sq_nonneg (|t| - 2)]
    have hp' : ‖phase t‖ = 1 := by unfold phase; split <;> simp
    rw [e t ht, norm_mul, hp', one_mul, norm_real, Real.norm_eq_abs, abs_mul, abs_pow,
      mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by unfold w; positivity) hw _) hg'
      (abs_nonneg _) (by positivity)
  · apply le_max_of_le_left
    exact (le_abs_self _).trans (hA t (abs_le.mp (not_lt.mp ht)))

private abbrev V := E 1 × E 1
private def coord : V →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0).comp (ContinuousLinearMap.snd ℝ (E 1) (E 1))

private def side : Set V := Xclosed 0 ×ˢ Set.univ

private lemma side_unique : UniqueDiffOn ℝ side := by
  apply UniqueDiffOn.prod _ uniqueDiffOn_univ
  apply uniqueDiffOn_convex
  · exact convex_halfSpace_ge (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ)
      (Fin.last 0)).isLinear 0
  · refine ⟨point (0 : E 0) 1, mem_interior_iff_mem_nhds.mpr ?_⟩
    have ho : IsOpen (X 0) := isOpen_lt continuous_const (by fun_prop)
    exact Filter.mem_of_superset (ho.mem_nhds (show point (0 : E 0) 1 ∈ X 0 from
      (show (0 : ℝ) < 1 from one_pos))) (fun x hx => le_of_lt (show 0 < x (Fin.last 0) from hx))

private lemma step_deriv {p : Sym 1} {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (he : Set.EqOn p (fun z => f (coord z)) side) (v : V) :
    Set.EqOn (fun z => fderivWithin ℝ p side z v)
      (fun z => (coord v) • deriv f (coord z)) side := by
  intro z hz
  have h := ((hf.differentiable (by simp) (coord z)).hasDerivAt.hasFDerivAt.comp z
    (coord.hasFDerivAt)).hasFDerivWithinAt (s := side)
  dsimp only
  rw [((h.congr he (he hz)).fderivWithin (side_unique z hz))]
  rfl

private lemma closed_bound {n : ℕ} {f : ℝ → ℂ} (hf : Decays n f) :
    IsClosedSymbol (n := 0) (-(n : ℤ)) (fun z => f (coord z)) := by
  refine ⟨(hf.1.comp coord.contDiff).contDiffOn, ?_⟩
  intro K hK _ α β
  let v := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let ds := fun a b : ℕ => List.replicate a (v,(0 : E 1)) ++ List.replicate b ((0 : E 1),v)
  let p := fun z => f (coord z)
  have hb (b : ℕ) : ∃ g, Decays (n+b) g ∧ Set.EqOn
      (closedPartials (n := 0) (ds 0 b) p) (fun z => g (coord z)) side := by
    induction b with
    | zero => exact ⟨f,hf,fun _ _ => rfl⟩
    | succ b ih =>
      obtain ⟨g,hg,e⟩ := ih
      refine ⟨deriv g, hg.diff, ?_⟩
      have hv : coord (0,v) = 1 := by
        change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
        simp
      have d := step_deriv hg.1 e (0,v)
      rw [hv] at d
      simpa only [side, ds, List.replicate_succ, List.replicate_zero, List.nil_append,
        closedPartials, List.foldr_cons, one_smul] using d
  have ha (a b : ℕ) : ∃ g, Decays (n+b) g ∧ Set.EqOn
      (closedPartials (n := 0) (ds a b) p) (fun z => g (coord z)) side := by
    induction a with
    | zero => exact hb b
    | succ a ih =>
      obtain ⟨g,hg,e⟩ := ih
      have d := step_deriv hg.1 e (v,0)
      have hv : coord (v,0) = 0 := rfl
      rw [hv] at d
      refine ⟨fun _ => 0, ⟨contDiff_const, fun _ => 0, contDiff_const, by simp⟩, ?_⟩
      simpa only [side, ds, List.replicate_succ, List.cons_append, closedPartials,
        List.foldr_cons, zero_smul] using d
  obtain ⟨g,hg,e⟩ := ha (α 0) (β 0)
  obtain ⟨C,hC,hb'⟩ := hg.bound
  refine ⟨C,hC,fun x hx ξ => ?_⟩
  have he := e (show (x,ξ) ∈ side from ⟨hK hx, Set.mem_univ _⟩)
  simp only [closedMixed, coords, show List.finRange 1 = [0] by rfl, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.map_replicate]
  change ‖closedPartials (n := 0) (ds (α 0) (β 0)) p (x,ξ)‖ ≤ _
  rw [he]
  change ‖g (ξ 0)‖ ≤ _
  simpa [sub_eq_add_neg, add_comm] using hb' ξ

private def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩

private def cut (t : ℝ) : ℂ := 1 - ↑(bump t)

private lemma cut_zero : ∀ᶠ t in 𝓝 (0 : ℝ), cut t = 0 := by
  filter_upwards [bump.eventuallyEq_one] with t ht
  simp [cut,ht]

private lemma cut_one {t : ℝ} (ht : 2 < |t|) : cut t = 1 := by
  have h : bump.rOut ≤ dist t 0 := by simpa [bump, Real.dist_eq] using ht.le
  simp [cut, bump.zero_of_le_dist h]

private lemma cut_smooth : ContDiff ℝ ∞ cut :=
  contDiff_const.sub (ofRealCLM.contDiff.comp bump.contDiff)

private def coeff (j : ℕ) (t : ℝ) : ℂ := phase t * ↑(t⁻¹ ^ j * profile j 0)

private lemma coeff_smooth (j : ℕ) {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ (coeff j) t := by
  have hp : ContDiffAt ℝ ∞ phase t := contDiffAt_const.congr_of_eventuallyEq (phase_local ht)
  exact hp.mul (ofRealCLM.contDiff.contDiffAt.comp t
    (((contDiffAt_id.inv ht).pow j).mul contDiffAt_const))

private lemma cut_coeff_smooth (j : ℕ) : ContDiff ℝ ∞ (fun t => cut t * coeff j t) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [cut_zero] with y hy
    simp [hy]
  · exact cut_smooth.contDiffAt.mul (coeff_smooth j ht)

private def scalar (t : ℝ) : ℂ := -I * ↑(t / Real.sqrt (1+t^2))
private def remScalar (n : ℕ) (t : ℝ) :=
  scalar t - ∑ j ∈ Finset.range n, cut t * coeff j t

private lemma scalar_identity {t : ℝ} (ht : t ≠ 0) :
    scalar t = phase t * ↑(profile 0 t⁻¹) := by
  simp only [scalar, profile]
  rw [show 1+(t⁻¹)^2 = (1+t^2)/t^2 by field_simp; ring,
    Real.sqrt_div (by positivity), Real.sqrt_sq_eq_abs, inv_div]
  rcases ht.lt_or_gt with h|h
  · simp [phase, h.not_gt, abs_of_neg h, neg_div]
  · simp [phase, h, abs_of_pos h]

private lemma rem_decay (n : ℕ) : Decays n (remScalar n) := by
  have hs : ContDiff ℝ ∞ scalar := by
    unfold scalar
    exact contDiff_const.mul (ofRealCLM.contDiff.comp
      (contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt
        (by intro x; dsimp; positivity)) (by intro x; dsimp; positivity)))
  refine ⟨hs.sub (ContDiff.sum (fun j _ => cut_coeff_smooth j)),
    profile n, (profile_smooth n).of_le le_top, ?_⟩
  intro t ht
  induction n with
  | zero => simp [remScalar, scalar_identity (abs_pos.mp (by linarith) : t ≠ 0)]
  | succ n ih =>
    rw [remScalar, Finset.sum_range_succ, ← sub_sub]
    unfold remScalar at ih
    rw [ih, cut_one ht, one_mul, coeff]
    have e : t⁻¹ * profile (n+1) t⁻¹ = profile n t⁻¹ - profile n 0 := by
      simpa [smul_eq_mul, profile] using sub_smul_dslope (profile n) 0 t⁻¹
    rw [pow_succ, mul_assoc (t⁻¹ ^ n), e]
    push_cast
    ring

private lemma norm_coord (ξ : E 1) : ‖ξ‖ = |ξ 0| := by
  simp [EuclideanSpace.norm_eq, Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

private lemma coeff_hom (j : ℕ) :
    HomogeneousOn (Xclosed 0) ((0 : ℝ) - j) (fun z => coeff j (coord z)) := by
  intro x _ ξ _ r hr
  change coeff j (r * ξ 0) = _ • coeff j (ξ 0)
  rw [zero_sub, Real.rpow_neg hr.le, Real.rpow_natCast, real_smul]
  simp only [coeff, phase, mul_pos_iff_of_pos_left hr, mul_inv, mul_pow, inv_pow]
  push_cast
  ring

theorem classical : Expected.classical := by
  refine ⟨fun ξ => cut (ξ 0), fun j z => coeff j (coord z), ?_, ?_, ?_, ?_⟩
  · have h := closed_bound (rem_decay 0)
    simp only [remScalar, Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, neg_zero] at h
    exact h
  · have hd : ContDiff ℝ ∞ (fun ξ : E 1 => ξ 0) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).contDiff
    refine ⟨cut_smooth.comp hd, ?_, 2, fun ξ h => cut_one (by rwa [norm_coord] at h)⟩
    exact (hd.continuous.tendsto 0).eventually cut_zero
  · intro j
    refine ⟨by simpa using coeff_hom j, fun z hz => ?_⟩
    have hne : coord z ≠ 0 := by
      change z.2 0 ≠ 0
      exact abs_pos.mp (by rw [← norm_coord]; exact norm_pos_iff.mpr hz.2)
    exact ((coeff_smooth j hne).comp z coord.contDiff.contDiffAt).contDiffWithinAt
  · intro n _
    rw [zero_sub]
    exact closed_bound (rem_decay n)


private def line (x : ℝ) : E 1 := WithLp.toLp 2 fun _ => x

@[simp] private lemma line_zero (x : ℝ) : line x 0 = x := rfl

@[simp] private lemma line_coord (x : E 1) : line (x 0) = x := by
  ext i
  fin_cases i
  rfl

private lemma line_cont : Continuous line := by
  unfold line
  fun_prop

private lemma dot_line (t : ℝ) (ξ : E 1) : dot (line t) ξ = t * ξ 0 := by
  simp [dot, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private lemma inv_forward (f : E 1 → ℂ) (x : E 1) :
    inverseFourier f x = (2 * (Real.pi : ℂ))⁻¹ * fourier f (-x) := by
  simp [inverseFourier, fourier, dot, inner_neg_right]
  apply integral_congr_ae
  filter_upwards with y
  rw [real_inner_comm x y]

private lemma inv_cont {f : E 1 → ℂ} (hf : Integrable f) :
    Continuous (inverseFourier f) := by
  simp_rw [funext (inv_forward f)]
  exact continuous_const.mul ((FourierScale.l1 f hf).1.comp continuous_neg)

private lemma inv_limit {f : E 1 → ℂ} (hf : Integrable f) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun ε : ℝ => inverseFourier f (line (t / ε))) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun ε : ℝ => -line (t / ε)) (𝓝[>] 0) (cocompact (E 1)) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [norm_neg, norm_coord, line_zero, abs_div]
    apply (tendsto_inv_nhdsGT_zero.atTop_mul_const (abs_pos.mpr ht)).congr'
    filter_upwards [self_mem_nhdsWithin] with ε he
    rw [abs_of_pos (show 0 < ε from he), div_eq_mul_inv, mul_comm]
  simp_rw [inv_forward]
  simpa using (tendsto_const_nhds (x := (2 * (Real.pi : ℂ))⁻¹)).mul
    ((FourierScale.l1 f hf).2.2.1.comp h)

private lemma kernel_int {f : E 1 → ℂ} (hf : Integrable f) (x : E 1) :
    Integrable (fun ξ => exp (I * ↑(dot x ξ)) * f ξ) := by
  refine hf.norm.mono' ((show Continuous (fun ξ => exp (I * ↑(dot x ξ))) by
    unfold dot; fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with ξ
  simp [norm_exp]

private lemma inv_deriv {f g : E 1 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (he : ∀ ξ, I * ↑(ξ 0) * f ξ = g ξ) (t : ℝ) :
    HasDerivAt (fun s => inverseFourier f (line s)) (inverseFourier g (line t)) t := by
  let W := fun (a : E 1 → ℂ) (s : ℝ) (ξ : E 1) => exp (I * ↑(dot (line s) ξ)) * a ξ
  have h : ∀ᵐ ξ ∂volume, ∀ s ∈ Set.univ, HasDerivAt (fun y => W f y ξ) (W g s ξ) s := by
    filter_upwards with ξ
    intro s _
    unfold W
    simp_rw [dot_line]
    have d := (((((hasDerivAt_id' s).mul_const (ξ 0)).ofReal_comp).const_mul I).cexp).mul_const (f ξ)
    convert d using 1
    rw [← he ξ]
    push_cast
    ring
  have hb : ∀ᵐ ξ ∂volume, ∀ s ∈ Set.univ, ‖W g s ξ‖ ≤ ‖g ξ‖ := by
    filter_upwards with ξ
    intro s _
    simp [W, norm_exp]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := W f) (F' := W g)
    (x₀ := t) Filter.univ_mem (Eventually.of_forall fun s =>
      (kernel_int hf (line s)).aestronglyMeasurable) (kernel_int hf (line t))
    (kernel_int hg (line t)).aestronglyMeasurable hb hg.norm h).2.const_mul _

private lemma inv_scale (g : E 1 → ℂ) (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    inverseFourier (fun ξ => g (ε • ξ)) (line t) =
      (ε : ℂ)⁻¹ * inverseFourier g (line (t/ε)) := by
  let W := fun ξ => exp (I * ↑(dot (line (t/ε)) ξ)) * g ξ
  have h := Measure.integral_comp_smul_of_nonneg volume W ε (hR := he.le)
  rw [finrank_euclideanSpace_fin, pow_one, real_smul, ofReal_inv] at h
  unfold inverseFourier euclideanVolume
  rw [← mul_assoc, mul_comm (ε : ℂ)⁻¹, mul_assoc, ← h]
  congr 1
  apply integral_congr_ae
  filter_upwards with ξ
  dsimp [W]
  rw [dot_line, dot_line, PiLp.smul_apply, smul_eq_mul,
    show t / ε * (ε * ξ 0) = t * ξ 0 by field_simp]

private def diffSpec (χ : E 1 → ℂ) (ξ : E 1) :=
  -I * (signSymbol ξ * χ ξ - dampedSign 1 ξ)

/- Division by iξ produces an integrable primitive in frequency space.
The cutoff agrees with one near zero, so the numerator vanishes to first order. -/
private def primitiveSpec (χ : E 1 → ℂ) (ξ : E 1) :=
  diffSpec χ ξ / (I * ↑(ξ 0))

private lemma sign_bound (ξ : E 1) : ‖signSymbol ξ‖ ≤ 1 := by
  unfold signSymbol
  split_ifs <;> simp

private lemma sign_meas : Measurable signSymbol := by
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) measurable_const
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_const) measurable_const measurable_const)

private lemma diff_int {χ : E 1 → ℂ} (hc : FrequencyCutoff χ) : Integrable (diffSpec χ) := by
  have hi := hc.1.continuous.integrable_of_hasCompactSupport hc.2.1 (μ := volume)
  exact ((hi.bdd_mul sign_meas.aestronglyMeasurable
    (Eventually.of_forall sign_bound)).sub (SignInverse.damped 1 one_pos).1).const_mul (-I)

private lemma primitive_mul (χ : E 1 → ℂ) (ξ : E 1) :
    I * ↑(ξ 0) * primitiveSpec χ ξ = diffSpec χ ξ := by
  by_cases h : ξ 0 = 0
  · simp [primitiveSpec, diffSpec, dampedSign, signSymbol, h]
  exact mul_div_cancel₀ _ (mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr h))

private lemma primitive_int {χ : E 1 → ℂ} (hc : FrequencyCutoff χ) :
    Integrable (primitiveSpec χ) := by
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp hc.2.2
  have hm : AEStronglyMeasurable (primitiveSpec χ) volume :=
    ((diff_int hc).aestronglyMeasurable.aemeasurable.div (show Measurable (fun ξ : E 1 => I * ↑(ξ 0)) by fun_prop).aemeasurable).aestronglyMeasurable
  have ha : IntegrableOn (primitiveSpec χ) (Metric.ball 0 r) := by
    apply Measure.integrableOn_of_bounded (M := 1) measure_ball_lt_top.ne
      hm
    filter_upwards [ae_restrict_mem measurableSet_ball] with ξ hξ
    have eq := hr' (Metric.mem_ball.mp hξ)
    by_cases h : ξ 0 = 0
    · simp [primitiveSpec,h]
    rw [primitiveSpec, norm_div, norm_mul I, norm_I, one_mul, norm_real, Real.norm_eq_abs,
      div_le_iff₀ (abs_pos.mpr h), one_mul, diffSpec, eq, mul_one, dampedSign,
      ← one_mul (signSymbol ξ), ← mul_assoc, mul_one, ← sub_mul, norm_mul, norm_neg, norm_I,
      one_mul, norm_mul]
    apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (sign_bound ξ))
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    have h1 := Real.add_one_le_exp (-|ξ 0|)
    have h2 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg (ξ 0)))
    simp only [neg_mul, one_mul]
    rw [abs_of_nonneg (sub_nonneg.mpr h2)]
    linarith
  have hb : IntegrableOn (primitiveSpec χ) (Metric.ball 0 r)ᶜ := by
    apply ((diff_int hc).norm.div_const r).integrableOn.mono' hm.restrict
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with ξ hξ
    have hx : r ≤ |ξ 0| := by simpa [Metric.mem_ball, norm_coord] using hξ
    rw [primitiveSpec, norm_div, norm_mul, norm_I, one_mul, norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hr hx
  simpa using ha.union hb

private lemma inv_add {f g : E 1 → ℂ} (hf : Integrable f) (hg : Integrable g) (x : E 1) :
    inverseFourier (fun ξ => f ξ + g ξ) x = inverseFourier f x + inverseFourier g x := by
  simp only [inverseFourier, euclideanVolume, mul_add,
    integral_add (kernel_int hf x) (kernel_int hg x)]

private def singular (ξ : E 1) := -I * signSymbol ξ

private lemma sign_scale (ξ : E 1) {ε : ℝ} (he : 0 < ε) :
    signSymbol (ε • ξ) = signSymbol ξ := by
  simp [signSymbol, mul_pos_iff_of_pos_left he, show ε * ξ 0 < 0 ↔ ξ 0 < 0 by
    rw [← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left he, neg_pos]]

private lemma split_sign (χ : E 1 → ℂ) {ε : ℝ} (he : 0 < ε) :
    (fun ξ => singular ξ * χ (ε • ξ)) =
    (fun ξ => diffSpec χ (ε • ξ) + -I * dampedSign ε ξ) := by
  funext ξ
  simp only [singular, diffSpec, dampedSign, sign_scale ξ he, PiLp.smul_apply,
    smul_eq_mul, abs_mul, abs_of_pos he, neg_mul, one_mul]
  ring

private def logPart (ε t : ℝ) : ℂ :=
  ↑(Real.log (t^2 + ε^2) / (2 * Real.pi))

/- The derivative is the cutoff sign kernel. The first term tends to zero
off the origin by Riemann–Lebesgue, leaving the normalized logarithm. -/
private def prim (χ : E 1 → ℂ) (ε t : ℝ) :=
  inverseFourier (primitiveSpec χ) (line (t/ε)) + logPart ε t

private lemma log_deriv {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    HasDerivAt (logPart ε) (inverseFourier (fun ξ => -I * dampedSign ε ξ) (line t)) t := by
  have eq : inverseFourier (fun ξ => -I * dampedSign ε ξ) (line t) =
      -I * inverseFourier (dampedSign ε) (line t) := by
    unfold inverseFourier
    rw [mul_left_comm (-I)]
    congr 1
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with ξ
    ring
  rw [eq, (SignInverse.damped ε he).2, line_zero]
  have h := (((((hasDerivAt_id' t).pow 2).add_const (ε^2)).log
    (by dsimp; positivity)).div_const (2 * Real.pi)).ofReal_comp
  convert h using 1
  · rfl
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one]
  push_cast
  rw [div_eq_mul_inv I, ← mul_assoc, ← mul_assoc, neg_mul, I_mul_I, neg_neg]
  ring

private lemma prim_deriv {χ : E 1 → ℂ} (hc : FrequencyCutoff χ)
    {ε : ℝ} (he : 0 < ε) (t : ℝ) :
    HasDerivAt (prim χ ε) (inverseFourier (fun ξ => singular ξ * χ (ε • ξ)) (line t)) t := by
  rw [split_sign χ he, inv_add ((diff_int hc).comp_smul he.ne')
    ((SignInverse.damped ε he).1.const_mul _), inv_scale _ _ he]
  have h := (inv_deriv (primitive_int hc) (diff_int hc) (primitive_mul χ)
    (t/ε)).scomp t ((hasDerivAt_id' t).div_const ε)
  rw [real_smul, one_div, ofReal_inv] at h
  exact h.add (log_deriv he t)

private lemma prim_limit {χ : E 1 → ℂ} (hc : FrequencyCutoff χ) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun ε => prim χ ε t) (𝓝[>] 0) (𝓝 ↑(Real.log t / Real.pi)) := by
  have h : ContinuousAt (fun ε => logPart ε t) 0 := by
    unfold logPart
    fun_prop (disch := simp [ht])
  have l := (inv_limit (primitive_int hc) ht).add (h.continuousWithinAt (s := Set.Ioi 0)).tendsto
  simpa [prim, logPart, Real.log_pow, mul_div_mul_left] using l

private lemma log_bound {t ε : ℝ} (ht : t ≠ 0) (he : 0 < ε) (he' : ε < 1) :
    ‖logPart ε t‖ ≤ (2 * |Real.log t| + (t^2 + 1)) / (2 * Real.pi) := by
  rw [logPart, norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < 2 * Real.pi by positivity)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hl := Real.log_le_log (sq_pos_of_ne_zero ht) (le_add_of_nonneg_right (sq_nonneg ε))
  rw [Real.log_pow, Nat.cast_ofNat] at hl
  have hu := Real.log_le_self (show 0 ≤ t^2 + ε^2 by positivity)
  rw [abs_le]
  constructor <;> nlinarith [neg_le_abs (Real.log t), abs_nonneg (Real.log t)]

private def logKernel (t : ℝ) : ℂ := ↑(Real.log t / Real.pi)

private def tailInt (d : ℝ → ℂ) (b t : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..b, logKernel (t-s) * d s

private lemma prim_integral_limit {χ : E 1 → ℂ} (hc : FrequencyCutoff χ)
    {b : ℝ} (hb : 0 < b) {d : ℝ → ℂ} (hd : Continuous d) (t : ℝ) :
    Tendsto (fun ε => ∫ s in (0 : ℝ)..b, prim χ ε (t-s) * d s)
      (𝓝[>] 0) (𝓝 (tailInt d b t)) := by
  let C := ‖((2 * (Real.pi : ℂ)) ^ 1)⁻¹‖ * ∫ ξ, ‖primitiveSpec χ ξ‖
  let B := fun s => C + (2 * |Real.log (t-s)| + ((t-s)^2 + 1)) / (2 * Real.pi)
  have hi : IntervalIntegrable (fun s => Real.log (t-s)) volume 0 b := by
    simpa using (intervalIntegral.intervalIntegrable_log' (a := t) (b := t-b)).comp_sub_left t
  have hi' : IntervalIntegrable B volume 0 b :=
    intervalIntegrable_const.add (((hi.abs.const_mul 2).add
      (Continuous.intervalIntegrable (by fun_prop) _ _)).div_const _)
  have hj := (hi'.mul_continuousOn hd.norm.continuousOn).1
  unfold tailInt
  simp_rw [intervalIntegral.integral_of_le hb.le]
  apply tendsto_integral_filter_of_dominated_convergence _ _ _ hj
  · filter_upwards [ae_restrict_of_ae (volume.ae_ne t)] with s hs
    exact (prim_limit hc (sub_ne_zero.mpr (Ne.symm hs))).mul tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have h : Continuous (prim χ ε) := continuous_iff_continuousAt.mpr fun x =>
      (prim_deriv hc he x).continuousAt
    exact (show Continuous (fun s => prim χ ε (t-s) * d s) by fun_prop).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (zero_lt_one' ℝ))] with ε he he'
    filter_upwards [ae_restrict_of_ae (volume.ae_ne t)] with s hs
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (norm_add_le _ _).trans (add_le_add
      (inverse_bound (primitive_int hc).norm (fun _ => le_rfl) _)
      (log_bound (sub_ne_zero.mpr (Ne.symm hs)) he he'))

private lemma sign_int {χ : E 1 → ℂ} (hc : FrequencyCutoff χ)
    {ε : ℝ} (he : 0 < ε) : Integrable (fun ξ => singular ξ * χ (ε • ξ)) := by
  rw [split_sign χ he]
  exact ((diff_int hc).comp_smul he.ne').add ((SignInverse.damped ε he).1.const_mul _)

private lemma sign_parts {χ : E 1 → ℂ} (hc : FrequencyCutoff χ)
    {ε : ℝ} (he : 0 < ε) {U : ℝ → ℂ} (hU : ContDiff ℝ ∞ U)
    {b : ℝ} (h0 : U 0 = 1) (hb : U b = 0) (t : ℝ) :
    (∫ s in (0 : ℝ)..b, inverseFourier (fun ξ => singular ξ * χ (ε • ξ)) (line (t-s)) * U s) =
      prim χ ε t + ∫ s in (0 : ℝ)..b, prim χ ε (t-s) * deriv U s := by
  let K := fun s => inverseFourier (fun ξ => singular ξ * χ (ε • ξ)) (line (t-s))
  have hk : Continuous K :=
    (inv_cont (sign_int hc he)).comp (line_cont.comp (continuous_const.sub continuous_id))
  have hd (s : ℝ) : HasDerivAt (fun r => -prim χ ε (t-r)) (K s) s := by
    have h := ((prim_deriv hc he (t-s)).scomp s ((hasDerivAt_id' s).const_sub t)).neg
    simpa [Function.comp_def, K] using! h
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun s _ => (hU.differentiable (by simp) s).hasDerivAt)
    (fun s _ => hd s) ((hU.continuous_deriv (by simp)).intervalIntegrable 0 b)
    (hk.intervalIntegrable 0 b)
  simp only [hb,h0,zero_mul,one_mul,sub_zero,neg_zero, zero_add, mul_neg,
    intervalIntegral.integral_neg, sub_neg_eq_add] at hi
  simp only [K] at hi
  simpa only [mul_comm] using hi

private lemma line_smooth : ContDiff ℝ ∞ line := by
  have e : line = fun t : ℝ => t • line 1 := by
    funext t
    ext i
    fin_cases i
    simp
  rw [e]
  fun_prop

private lemma extend_input {u : E 1 → ℂ} (hu : compactSmoothUpTo (n := 0) u)
    (hu1 : ∀ᶠ x in 𝓝[Xclosed 0] (0 : E 1), u x = 1) :
    ∃ (U : ℝ → ℂ) (b : ℝ), ContDiff ℝ ∞ U ∧ 0 < b ∧
      (∀ᶠ s in 𝓝 0, U s = 1) ∧ (∀ s, b ≤ s → U s = 0) ∧
      (∀ s, 0 < s → U s = u (line s)) := by
  obtain ⟨hs,K,hK,h⟩ := hu
  let U := fun s : ℝ => if 0 < s then u (line s) else 1
  have e : ∀ᶠ s in 𝓝 0, U s = 1 := by
    have ht : Tendsto line (𝓝 0) (𝓝 0) := line_cont.continuousAt
    filter_upwards [ht.eventually (eventually_nhdsWithin_iff.mp hu1)] with s h'
    unfold U
    split
    · exact h' (show 0 ≤ s by positivity)
    · rfl
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn (f := id) continuousOn_id
  refine ⟨U, |R|+1, ?_, by positivity, e, ?_, fun s h => ite_eq_left h⟩
  · rw [contDiff_iff_contDiffAt]
    intro s
    rcases lt_trichotomy s 0 with hneg|hzero|hpos
    · apply (contDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq
      filter_upwards [gt_mem_nhds hneg] with y hy
      exact ite_eq_right (show y < 0 from hy).not_gt
    · subst s
      exact contDiffAt_const.congr_of_eventuallyEq e
    have ho : IsOpen (X 0) := isOpen_lt continuous_const (by fun_prop)
    have hn : Xclosed 0 ∈ 𝓝 (line s) := Filter.mem_of_superset
      (ho.mem_nhds (show line s ∈ X 0 from hpos))
      (fun x hx => le_of_lt (show 0 < x (Fin.last 0) from hx))
    apply (((hs (line s) (mem_of_mem_nhds hn)).contDiffAt hn).comp s
      line_smooth.contDiffAt).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hpos] with y hy
    exact ite_eq_left (show 0 < y from hy)
  · intro s hsb
    have hp : 0 < s := by linarith [abs_nonneg R]
    rw [show U s = u (line s) from ite_eq_left hp]
    apply h _ hp.le
    intro hk
    have hr := hR _ hk
    simp [norm_coord, abs_of_pos hp] at hr
    linarith [le_abs_self R]

private lemma output_interval (f u : E 1 → ℂ) {U : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hz : ∀ s, b ≤ s → U s = 0) (hu : ∀ s, 0 < s → U s = u (line s)) (x : ↥(X 0)) :
    regularOutput f u x =
      ∫ s in (0 : ℝ)..b, inverseFourier f (line (x.val 0 - s)) * U s := by
  let e : E 1 ≃ᵐ ℝ := (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans
    (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have he : MeasurePreserving e :=
    (volume_preserving_funUnique (Fin 1) ℝ).comp (PiLp.volume_preserving_ofLp _)
  rw [intervalIntegral.integral_of_le hb.le, ← integral_indicator measurableSet_Ioc,
    ← he.integral_comp']
  unfold regularOutput
  apply integral_congr_ae
  filter_upwards with z
  have hez : e z = z 0 := rfl
  rw [hez]
  by_cases hp : 0 < z 0
  · have hx : z ∈ X 0 := hp
    have hsu := hu _ hp
    rw [line_coord] at hsu
    by_cases hle : z 0 ≤ b
    · rw [Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨hp,hle⟩), show line (x.val 0 - z 0) = x.val - z from line_coord (x.val - z), hsu]
      simp [ePlus, rPlus, hx]
    · rw [Set.indicator_of_notMem (show z 0 ∉ Set.Ioc 0 b from fun h => hle h.2)]
      simp [ePlus, rPlus, hx, ← hsu, hz _ (le_of_not_ge hle)]
  · have hx : z ∉ X 0 := hp
    rw [Set.indicator_of_notMem (show z 0 ∉ Set.Ioc 0 b from fun h => hp h.1)]
    simp [ePlus, hx]

private lemma sign_action {u : E 1 → ℂ} {U : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hU : ContDiff ℝ ∞ U) (h0 : U 0 = 1) (hz : ∀ s, b ≤ s → U s = 0)
    (hu : ∀ s, 0 < s → U s = u (line s)) :
    TruncatedAction (n := 0) (fun z => singular z.2) u
      (fun x => logKernel (x.val 0) + tailInt (deriv U) b (x.val 0)) := by
  intro χ hc x
  have hp : 0 < x.val 0 := x.property
  apply ((prim_limit hc hp.ne').add
    (prim_integral_limit hc hb (hU.continuous_deriv (by simp)) (x.val 0))).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  change _ = regularOutput (fun ξ => singular ξ * χ (ε • ξ)) u x
  rw [output_interval _ _ hb hz hu, sign_parts hc he hU h0 (hz b le_rfl)]

/- Near the boundary the derivative of the input vanishes, so replacing
|t-s| by max δ (s-t) in the logarithm does not change this integral. -/
private lemma tail_bound {U : ℝ → ℂ} {b : ℝ} (hb : 0 < b)
    (hU : ContDiff ℝ ∞ U) (h0 : ∀ᶠ s in 𝓝 0, U s = 1) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ‖tailInt (deriv U) b t‖ ≤ C := by
  obtain ⟨a,ha,h⟩ := Metric.eventually_nhds_iff.mp h0
  let δ := a / 2
  have hp : 0 < δ := by unfold δ; positivity
  let F := fun z : ℝ × ℝ => logKernel (max δ (z.2-z.1)) * deriv U z.2
  have hF : Continuous F := by
    have hd := hU.continuous_deriv (by simp)
    unfold F logKernel
    fun_prop (disch := intro z; exact (hp.trans_le (le_max_left _ _)).ne')
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc 0 δ ×ˢ Set.Icc 0 b)).exists_bound_of_continuousOn hF.continuousOn
  refine ⟨∫ _s in Set.Ioc 0 b, C, δ, hp, fun t ht ht' => ?_⟩
  rw [tailInt, intervalIntegral.integral_of_le hb.le]
  apply norm_integral_le_of_norm_le (show IntegrableOn (fun _ : ℝ => C) (Set.Ioc 0 b) volume from integrableOn_const measure_Ioc_lt_top.ne)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have e : logKernel (t-s) * deriv U s = F (t,s) := by
    unfold F
    dsimp only
    by_cases hsa : s < a
    · have he : U =ᶠ[𝓝 s] (fun _ => 1) := by
        filter_upwards [Ioo_mem_nhds hs.1 hsa] with y hy
        exact h (by rw [Real.dist_eq, sub_zero, abs_of_pos hy.1]; exact hy.2)
      simp [he.deriv_eq]
    · have hh : δ ≤ s - t := by unfold δ at *; linarith
      rw [max_eq_right hh]
      unfold logKernel
      rw [← neg_sub s t, Real.log_neg_eq_log]
  rw [e]
  exact hC (t,s) ⟨⟨ht.le, ht'.le⟩,hs.1.le,hs.2⟩

private lemma output_int {u f : E 1 → ℂ} (hu : compactSmoothUpTo (n := 0) u)
    (hf : Integrable f) (x : ↥(X 0)) :
    Integrable (fun z => inverseFourier f (x.val-z) * ePlus (n := 0) (rPlus u) z) := by
  let B := ‖((2 * (Real.pi : ℂ)) ^ 1)⁻¹‖ * ∫ ξ, ‖f ξ‖
  apply ((zero_extension hu).norm.const_mul B).mono'
  · exact ((inv_cont hf).comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
      (zero_extension hu).aestronglyMeasurable
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (inverse_bound hf.norm (fun _ => le_rfl) _) (norm_nonneg _)

private lemma output_add {u f g : E 1 → ℂ} (hu : compactSmoothUpTo (n := 0) u)
    (hf : Integrable f) (hg : Integrable g) (x : ↥(X 0)) :
    regularOutput (fun ξ => f ξ + g ξ) u x = regularOutput f u x + regularOutput g u x := by
  simp only [regularOutput, inv_add hf hg, add_mul, integral_add (output_int hu hf x) (output_int hu hg x)]

private lemma sum_action {u : E 1 → ℂ} (hu : compactSmoothUpTo (n := 0) u)
    {v w : ↥(X 0) → ℂ}
    (hv : TruncatedAction (n := 0) (fun z => multiplier z.2 - -I * signSymbol z.2) u v)
    (hw : TruncatedAction (n := 0) (fun z => singular z.2) u w) :
    TruncatedAction (n := 0) symbol u (fun x => v x + w x) := by
  intro χ hc x
  obtain ⟨M,hM⟩ := hc.2.1.exists_bound_of_continuous hc.1.continuous
  apply ((hv χ hc x).add (hw χ hc x)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε he
  let f := fun ξ => (multiplier ξ - -I * signSymbol ξ) * χ (ε • ξ)
  let g := fun ξ => singular ξ * χ (ε • ξ)
  have hi : Integrable f := by
    apply (integrable_error.norm.mul_const M).mono'
    · exact integrable_error.aestronglyMeasurable.mul
        (hc.1.continuous.comp ((continuous_const (y := ε)).smul continuous_id)).aestronglyMeasurable
    filter_upwards with ξ
    unfold f
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _)
  have hj : Integrable g := sign_int hc he
  change regularOutput f u x + regularOutput g u x =
    regularOutput (fun ξ => multiplier ξ * χ (ε • ξ)) u x
  rw [← output_add hu hi hj]
  congr 2
  funext ξ
  simp [f,g,singular,add_mul]

theorem logarithmic : Expected.logarithmic := by
  intro u hu h1
  obtain ⟨U,b,hU,hb,h0,hz,he⟩ := extend_input hu h1
  obtain ⟨v,hv,A,hA⟩ := error_action hu
  have hw := sign_action hb hU h0.self_of_nhds hz he
  obtain ⟨B,δ,hδ,hB⟩ := tail_bound hb hU h0
  refine ⟨_, sum_action hu hv hw, |A+B|, δ, abs_nonneg _, hδ, fun x hx => ?_⟩
  change ‖v x + (logKernel (x.val 0) + tailInt (deriv U) b (x.val 0)) -
    logKernel (x.val 0)‖ ≤ _
  rw [add_comm (logKernel _), ← add_assoc, add_sub_cancel_right]
  exact (norm_add_le _ _).trans ((add_le_add (hA x)
    (hB (x.val 0) x.property hx)).trans (le_abs_self _))

end JointExpansions.AN19.D01_02
