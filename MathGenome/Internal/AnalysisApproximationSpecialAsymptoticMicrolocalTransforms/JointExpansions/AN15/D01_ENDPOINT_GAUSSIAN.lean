import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D01_ENDPOINT_GAUSSIAN
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianCrossing
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianFixedEndpoints
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianMinimumChart
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianLocalTransfer
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open scoped ContDiff
open MeasureTheory Real Set Filter Topology Metric
namespace AN15.Gaussian
open private weight_eq wi pointBound from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianCrossing

theorem uniformFormula.{u} : UniformFormula.{u} := ⟨erfcIdentity, division, expansion⟩

theorem halfMass : HalfMass := by
  intro L _
  rw [mass, weight_eq, integral_gaussian_Ioi, integral_gaussian,
    show π / (L / 2) = 2 * π / L by ring]
  exact ⟨rfl, rfl⟩

private lemma regularTwo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N : ℕ} (hN : 1 ≤ N) {f : ℝ → E} (h : Regular (2*N) f) : Regular 2 f := by
  have hle : 2 ≤ 2*N := by omega
  exact ⟨h.1.of_le (by exact_mod_cast hle), fun k hk => h.2 k (hk.trans hle)⟩

theorem fixedEndpoints.{u} : FixedEndpoints.{u} := by
  refine ⟨negativeMass, positiveMass, ?_⟩
  intro E _ _ _ N hN f h
  exact ⟨negativeTail f (regularTwo hN h), positiveTail f (regularTwo hN h)⟩

private lemma boundaryVariation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (h : Regular 2 f) (t : ℝ) :
    ‖divided f t - deriv f 0‖ ≤ supNorm (amplitude f 1) * |t| := by
  obtain ⟨_,hb,_,ha,_⟩ := division 0 f h
  have hd : Differentiable ℝ (divided f) := hb.1.differentiable (by simp)
  have hzero : divided f 0 = deriv f 0 := by
    simp only [divided, mul_zero, setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one,
      sub_zero, one_smul]
  have H := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hd x) (fun x _ => pointBound ha x) (mem_univ 0) (mem_univ t)
  rw [hzero, sub_zero, Real.norm_eq_abs] at H
  exact H

private lemma crossingWeight (σ : ℝ) : exp (-(σ^2)/2) * |σ| ≤ 1 := by
  rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
  exact le_trans (by nlinarith [sq_nonneg (|σ| - 1), sq_abs σ] : |σ| ≤ σ^2/2 + 1)
    (Real.add_one_le_exp _)

theorem crossingProfile.{u} : CrossingProfile.{u} := by
  intro E _ _ _ N hN f h L σ hL β m
  have hl : 0 < L := by linarith
  have hm : mass L β = m := by
    rw [erfcIdentity L β hL]
    dsimp [m, β]
    rw [Real.sqrt_div hl.le, ← mul_div_assoc, div_mul_cancel₀ _ (by positivity : √L ≠ 0)]
  have hw : weight L β = exp (-(σ^2)/2) := by
    unfold weight
    dsimp [β]
    rw [div_pow, Real.sq_sqrt hl.le]
    congr 1
    field_simp
  refine ⟨hm, ?_⟩
  obtain ⟨_, he, hb⟩ := (expansion 1 le_rfl f (regularTwo hN h)).2 L β hL
  simp only [Finset.sum_range_one, amplitude, pow_zero, one_smul, zero_add, pow_one,
    hm, hw, smul_smul] at he hb
  have herr : ‖tail L β f - (m • f 0 + (exp (-(σ^2)/2) * L⁻¹) • divided f β)‖ ≤
      supNorm (amplitude f 1) * L⁻¹ * m := by
    rw [he, add_sub_cancel_left]
    exact hb
  refine ⟨herr, ?_⟩
  let M := supNorm (amplitude f 1)
  have hM : 0 ≤ M := (norm_nonneg _).trans
    (pointBound ((expansion 1 le_rfl f (regularTwo hN h)).1 1 le_rfl) 0)
  have hm' : m ≤ √(2*π) / √L := by
    rw [← hm]
    calc
      _ ≤ ∫ t, weight L t := integral_mono_measure Measure.restrict_le_self
        (Eventually.of_forall fun _ => (exp_pos _).le) (wi hl)
      _ = _ := by rw [weight_eq, integral_gaussian,
        show π / (L/2) = 2*π/L by ring, Real.sqrt_div (by positivity)]
  let d := exp (-(σ^2)/2) * L⁻¹
  have hd : 0 ≤ d := by unfold d; positivity
  have diff : ‖m • f 0 + d • divided f β - (m • f 0 + d • deriv f 0)‖ ≤ M / (L * √L) := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg hd]
    calc
      _ ≤ d * (M * |β|) := mul_le_mul_of_nonneg_left
        (boundaryVariation (regularTwo hN h) β) hd
      _ = exp (-(σ^2)/2) * |σ| * (M / (L * √L)) := by
        unfold d β
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (crossingWeight σ)
  apply le_trans (norm_sub_le_norm_sub_add_norm_sub _ (m • f 0 + d • divided f β) _)
  exact (add_le_add (herr.trans (mul_le_mul_of_nonneg_left hm'
    (show 0 ≤ M * L⁻¹ by positivity))) diff).trans_eq (by unfold M; ring)

theorem massLower : MassLower := by
  intro B hB
  refine ⟨exp (-B-1/2), exp_pos _, ?_⟩
  intro L β hL hβ
  have hl : 0 < L := by linarith
  let a := max β 0
  have ha : 0 ≤ a := le_max_right _ _
  have hab : a ≤ B := max_le hβ hB
  have hi : 0 < L⁻¹ := by positivity
  have hi' : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  have hd : ∀ x ∈ Ioc a (a + L⁻¹), exp (-B-1/2) * weight L a ≤ weight L x := by
    intro x hx
    unfold weight
    rw [← Real.exp_add, Real.exp_le_exp]
    have hs := pow_le_pow_left₀ (ha.trans hx.1.le) hx.2 2
    have he : L * (a + L⁻¹)^2 = L * a^2 + 2*a + L⁻¹ := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left hs hl.le]
  have h := setIntegral_ge_of_const_le (μ := volume) measurableSet_Ioc
    measure_Ioc_lt_top.ne hd (wi hl).integrableOn
  rw [Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul] at h
  calc
    _ = L⁻¹ * (exp (-B-1/2) * weight L a) := by ring
    _ ≤ _ := h.trans (setIntegral_mono_set (wi hl).integrableOn
      (Eventually.of_forall fun _ => (exp_pos _).le)
      (Eventually.of_forall fun _ hx => lt_of_le_of_lt (le_max_left _ _) hx.1))

theorem exteriorEstimate.{u} : ExteriorEstimate.{u} := by
  intro B A δ hB hA hδ
  obtain ⟨c, hc, hb⟩ := massLower B hB
  refine ⟨2*A/(δ*c), by positivity, ?_⟩
  intro E _ _ _ D p g p₀ L β hL hβ hD hp hg hA' gap
  have hl : 0 < L := by linarith
  let a := max β 0
  let K := exp (-L * (p₀ + a^2/2 + δ))
  have hk : 0 < K := exp_pos _
  have hdom : ∀ᵐ x ∂volume.restrict D, ‖exp (-L * p x) • g x‖ ≤ K * ‖g x‖ := by
    filter_upwards [ae_restrict_mem (s := D) (μ := volume) hD] with x hx
    by_cases hz : g x = 0
    · simp [hz]
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (gap x hx hz) (by linarith))) (norm_nonneg _)
  have hi := hg.norm.const_mul K
  refine ⟨hi.mono' ?_ hdom, (norm_integral_le_of_norm_le hi hdom).trans ?_⟩
  · exact (Real.continuous_exp.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.mul hp)).smul hg.aestronglyMeasurable
  rw [integral_const_mul]
  have hx : 1 ≤ 2/(L*δ) * exp (L*δ/2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith [Real.add_one_le_exp (L*δ/2)]
  calc
    K * (∫ x in D, ‖g x‖) ≤ K*A := mul_le_mul_of_nonneg_left hA' hk.le
    _ ≤ K*A * (2/(L*δ) * exp (L*δ/2)) := le_mul_of_one_le_right (by positivity) hx
    _ = 2*A/(δ*c) * exp (-L*δ/2) * exp (-L*p₀) * (c * L⁻¹ * weight L a) := by
      have he : K * exp (L*δ/2) = exp (-L*δ/2) * exp (-L*p₀) * weight L a := by
        unfold K weight
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      calc
        _ = (K * exp (L*δ/2)) * (2*A/(L*δ)) := by ring
        _ = _ := by rw [he]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hb L β hL hβ) (by positivity)

private lemma exp_absorption {δ : ℝ} (hδ : 0 < δ) (N : ℕ) :
    ∃ Q : ℝ, 0 ≤ Q ∧ ∀ L : ℝ, 1 ≤ L → exp (-L * δ/2) ≤ Q * L⁻¹^N := by
  refine ⟨(N.factorial : ℝ) * (2 / δ)^N, by positivity, ?_⟩
  intro L hL
  have hl : 0 < L := by linarith
  rw [neg_mul, neg_div, exp_neg]
  calc
    _ ≤ ((L * δ/2)^N / (N.factorial : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (Real.pow_div_factorial_le_exp (L * δ/2) (by positivity) N)
    _ = (N.factorial : ℝ) * (2 / δ)^N * L⁻¹^N := by
      rw [inv_div, div_pow, mul_pow, div_pow, inv_pow]
      field_simp

section
variable {F V : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ × F → ℝ} {m : F → ℝ} {K : Set F} (c : MinimumChart p m K)

private lemma endpointRadius (hK : IsCompact K) (hm : ∀ s ∈ K, AnalyticAt ℝ m s)
    (b : F → ℝ) (hb : ContinuousOn b K) (he : ∀ s ∈ K, b s ∈ ball (m s) c.r) :
    ∃ R : ℝ, 0 ≤ R ∧ R < c.r ∧ ∀ s ∈ K, b s ∈ closedBall (m s) R := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨0, le_rfl, c.r_pos, by simp [h]⟩
  have hmc : ContinuousOn m K := fun s hs => (hm s hs).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun s => dist (b s) (m s)) K := by
    simp only [dist_eq_norm]
    exact (hb.sub hmc).norm
  obtain ⟨t,ht,hmax⟩ := hK.exists_isMaxOn h hc
  exact ⟨dist (b t) (m t), dist_nonneg, mem_ball.mp (he t ht),
    fun s hs => mem_closedBall.mpr (hmax hs)⟩

private lemma endpointBound (hK : IsCompact K) (hm : ∀ s ∈ K, AnalyticAt ℝ m s)
    {R : ℝ} (hR : R < c.r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ K, ∀ b ∈ closedBall (m s) R, |c.t (b,s)| ≤ B := by
  let X := fun z : ℝ × F => z.1 + m z.2
  let T := fun z : ℝ × F => c.t (X z,z.2)
  have hc : ContinuousOn T (closedBall (0 : ℝ) R ×ˢ K) := by
    intro z hz
    have hx : X z ∈ ball (m z.2) c.r := by
      simp only [X, mem_ball, dist_eq_norm, add_sub_cancel_right]
      exact lt_of_le_of_lt (by simpa using mem_closedBall.mp hz.1) hR
    have h : ContinuousAt X z :=
      continuousAt_fst.add ((hm _ hz.2).continuousAt.comp continuousAt_snd)
    exact ((c.analytic_t _ (c.covers hz.2) _ hx).continuousAt.comp
      (f := fun u => (X u,u.2)) (h.prodMk continuousAt_snd)).continuousWithinAt
  obtain ⟨M,hM⟩ := ((isCompact_closedBall _ _).prod hK).exists_bound_of_continuousOn hc
  refine ⟨max M 0, le_max_right _ _, fun s hs b hb => ?_⟩
  have hx : b - m s ∈ closedBall (0 : ℝ) R := by
    simpa [mem_closedBall, dist_eq_norm] using hb
  simpa [T, X, Real.norm_eq_abs] using (hM (b - m s,s) ⟨hx,hs⟩).trans (le_max_left M 0)

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma cutoffBound (m : F → ℝ) {r : ℝ} {w : ℝ → ℝ}
    (hw : ContDiff ℝ ∞ w) (hs : tsupport w ⊆ ball (0 : ℝ) r) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s x, ‖iteratedDeriv k (localCut m w s) x‖ ≤ M := by
  have hc := hw.continuous_iteratedDeriv k (by simp)
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℝ) r).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun s x => ?_⟩
  unfold localCut
  rw [iteratedDeriv_comp_sub_const]
  by_cases hx : x - m s ∈ tsupport w
  · exact (hM _ (ball_subset_closedBall (hs hx))).trans (le_max_left _ _)
  rw [notMem_tsupport_iff_eventuallyEq] at hx
  change ‖iteratedDeriv k w (x - m s)‖ ≤ max M 0
  rw [hx.iteratedDeriv_eq, iteratedDeriv_const_zero, norm_zero]
  exact le_max_right _ _

private lemma localIntegrable {w : ℝ → ℝ} {s : F} (hs : s ∈ K)
    (hcut : Continuous (localCut m w s)) (hd : tsupport (localCut m w s) ⊆ ball (m s) c.r)
    {a : F → ℝ → V}
    (ha : ∀ x ∈ ball (m s) c.r, ContinuousAt (a s) x) (L : ℝ) :
    Integrable (fun x => (exp (-L * p (x,s)) * localCut m w s x) • a s x) := by
  let D := tsupport (localCut m w s)
  have hc : IsCompact D := (isCompact_closedBall _ _).of_isClosed_subset
    (isClosed_tsupport _) (hd.trans ball_subset_closedBall)
  have hp : ContinuousOn (fun x => p (x,s)) D := by
    have hq : ContinuousOn (fun x => c.q (x,s)) D := fun x hx =>
      ((c.analytic_q s (c.covers hs) x (hd hx)).continuousAt.comp
        (f := fun y => (y,s)) (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
    have he : ContinuousOn (fun x => (x - m s)^2 * c.q (x,s) / 2 + p (m s,s)) D :=
      ((((continuousOn_id.sub continuousOn_const).pow 2).mul hq).div_const _).add continuousOn_const
    exact he.congr (fun x hx => sub_eq_iff_eq_add.mp (c.factor s (c.covers hs) x (hd hx)))
  have hi : ContinuousOn (fun x => (exp (-L * p (x,s)) * localCut m w s x) • a s x) D :=
    ((((continuousOn_const (c := -L)).mul hp).rexp).mul hcut.continuousOn).smul
      (fun x hx => (ha x (hd hx)).continuousWithinAt)
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp (hi.integrableOn_compact hc)
  intro x hx
  apply subset_tsupport (localCut m w s)
  change localCut m w s x ≠ 0
  intro hz
  exact hx (by simp [hz])

/-- Rescale the complementary integral by the inverse of the phase factor
before adding it to the local remainder. -/
private lemma addExterior {s : F} {a : F → ℝ → V} {w : ℝ → ℝ}
    {N : ℕ} {C δ D Q b L : ℝ} (hD : 0 ≤ D)
    (hlocal : LocalFormula c w a N C s b L)
    (hi : IntegrableOn (fun x => exp (-L * p (x,s)) • exteriorAmp m w a s x) (Ioi b))
    (he : ‖∫ x in Ioi b, exp (-L * p (x,s)) • exteriorAmp m w a s x‖ ≤
      D * exp (-L * δ/2) * exp (-L * p (m s,s)) * mass L (c.t (b,s)))
    (hq : exp (-L * δ/2) ≤ Q * L⁻¹^N) :
    FullFormula c w a N δ D (C + D*Q) s b L := by
  let β := c.t (b,s)
  let P := exp (-L * p (m s,s))
  have hP : 0 < P := exp_pos _
  let Jout := ∫ x in Ioi b, exp (-L * p (x,s)) • exteriorAmp m w a s x
  obtain ⟨hl, _, e, hb, hform⟩ := hlocal
  have split : (fun x => exp (-L * p (x,s)) • a s x) =
      (fun x => (exp (-L * p (x,s)) * localCut m w s x) • a s x) +
      (fun x => exp (-L * p (x,s)) • exteriorAmp m w a s x) := by
    funext x
    simp only [Pi.add_apply, exteriorAmp, smul_smul, ← add_smul]
    congr 1
    ring
  have eq : (∫ x in Ioi b, exp (-L * p (x,s)) • a s x) = localized p m w a s L b + Jout := by
    rw [split]
    exact integral_add hl hi
  refine ⟨by rw [split]; exact hl.add hi, eq, he, e + P⁻¹ • Jout, ?_, ?_⟩
  · have hm : 0 ≤ mass L β := integral_nonneg fun _ => (exp_pos _).le
    have hscaled : ‖P⁻¹ • Jout‖ ≤ D * exp (-L * δ/2) * mass L β := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hP).le, inv_mul_le_iff₀ hP]
      exact he.trans_eq (by unfold P β; ring)
    calc
      _ ≤ C * L⁻¹^N * mass L β + D * exp (-L * δ/2) * mass L β :=
        (norm_add_le _ _).trans (add_le_add hb hscaled)
      _ ≤ C * L⁻¹^N * mass L β + D * (Q * L⁻¹^N) * mass L β :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq hD) hm)
      _ = _ := by unfold β; ring
  · rw [eq, hform, ← add_assoc, smul_add _ _ (P⁻¹ • Jout), smul_inv_smul₀ hP.ne']

end

theorem chartApplication.{u,v} : ChartApplication.{u,v} := by
  intro F _ _ p m K c hK hm
  refine ⟨endpointRadius c hK hm, ?_⟩
  intro V _ _ _ R hr hR
  obtain ⟨B,hB,hβ⟩ := endpointBound c hK hm hR
  obtain ⟨w,ρ,hρ,hρ',hw,hwI,hwone,hsupp,transfer⟩ :=
    @gaussianLocalTransfer F _ _ V _ _ _ p m K c hK hm R hr hR
  have cuts : ∀ s, ContDiff ℝ ∞ (localCut m w s) ∧
      tsupport (localCut m w s) ⊆ ball (m s) c.r ∧
      ∀ x ∈ ball (m s) ρ, localCut m w s x = 1 := by
    intro s
    refine ⟨hw.comp (f := fun x => x - m s) (contDiff_id.sub contDiff_const), ?_, ?_⟩
    · intro x hx
      have ht : x - m s ∈ tsupport w := tsupport_comp_subset_preimage w
        (f := fun y => y - m s) (continuous_id.sub continuous_const) hx
      simpa [mem_ball, dist_eq_norm] using hsupp ht
    · intro x hx
      apply hwone
      simpa [mem_ball, dist_eq_norm] using hx
  refine ⟨w,ρ,B,hρ,hρ',hw,hwI,hsupp,cuts,cutoffBound m hw hsupp,hB,hβ,?_⟩
  intro N hN a ha hbound
  obtain ⟨C,hC,hf⟩ := transfer N hN a ha hbound
  have locally : ∀ s ∈ K, ∀ b ∈ closedBall (m s) R, ∀ L : ℝ, 1 ≤ L →
      LocalFormula c w a N C s b L := by
    intro s hs b hb L hL
    have hi := localIntegrable c hs (cuts s).1.continuous (cuts s).2.1 (a := a)
      (fun x hx => (ha s hs x hx).continuousAt) L
    exact ⟨hi.integrableOn, (hf s hs).2.2 b hb L hL⟩
  refine ⟨⟨C,hC,fun s hs => ⟨(hf s hs).1, (hf s hs).2.1, locally s hs⟩⟩, ?_⟩
  intro A δ hA hδ
  obtain ⟨D,hD,hout⟩ := exteriorEstimate.{v} B A δ hB hA hδ
  obtain ⟨Q,hQ,hq⟩ := exp_absorption hδ N
  refine ⟨D,C + D*Q,hD,by positivity,?_⟩
  intro s hs b hb g β hp hg habs hgap L hL
  have hu : β ≤ B := (le_abs_self β).trans (hβ s hs b hb)
  obtain ⟨hi,he⟩ := hout (Ioi b) (fun x => p (x,s)) g (p (m s,s)) L β hL hu
    measurableSet_Ioi hp hg habs hgap
  exact addExterior c hD (locally s hs b hb L hL) hi he (hq L hL)

/-- The exterior measurability requirement is automatic for an analytic phase.
The local formula also allows phases that are merely measurable away from the chart. -/
theorem analyticSliceMeasurable.{u} : AnalyticSliceMeasurable.{u} := by
  intro F _ _ p b s hp
  apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioi
  intro x hx
  exact ((hp x hx).continuousAt.comp (f := fun y => (y,s))
    (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt

open private tube from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.GaussianMinimumChart

section
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {p : ℝ × F → ℝ} {m : F → ℝ} {K : Set F}

/-- Restricting the x interval also requires a new uniform inner t interval.
Continuity of the inverse on the compact graph at t = 0 supplies it. -/
private lemma smallerChart (c : MinimumChart p m K) (hK : IsCompact K)
    (hm : ∀ s ∈ K, AnalyticAt ℝ m s) {r : ℝ} (hr : 0 < r) (hle : r ≤ c.r) :
    ∃ c' : MinimumChart p m K, c'.r = r := by
  let P := fun z : ℝ × F => z.1 ∈ ball (0 : ℝ) c.d ∧ dist (c.inv z) (m z.2) < r
  have hn : ∀ s ∈ K, ∀ᶠ z in 𝓝 ((0 : ℝ),s), P z := by
    intro s hs
    have ht : c.t (m s,s) = 0 := by rw [c.coord]; simp
    have hi := c.analytic_inv s (c.covers hs) _ (mem_ball_self c.r_pos)
    have he := c.left s (c.covers hs) _ (mem_ball_self c.r_pos)
    rw [ht] at hi he
    have hd : ContinuousAt (fun z : ℝ × F => dist (c.inv z) (m z.2)) (0,s) :=
      hi.continuousAt.dist ((hm s hs).continuousAt.comp continuousAt_snd)
    have hlt : dist (c.inv (0,s)) (m s) < r := by simpa [he] using hr
    exact Eventually.and
      (continuousAt_fst (p := ((0 : ℝ),s)) (ball_mem_nhds _ c.d_pos))
      (hd.eventually (gt_mem_nhds hlt))
  obtain ⟨U,hu,hcover,d,hd,hinner⟩ := tube hK hn
  have sub (s : F) : ball (m s) r ⊆ ball (m s) c.r := ball_subset_ball hle
  refine ⟨{
    U := c.U ∩ U
    isOpen_U := c.isOpen_U.inter hu
    covers := subset_inter c.covers hcover
    r := r
    r_pos := hr
    d := d
    d_pos := hd
    q := c.q
    t := c.t
    inv := c.inv
    center := fun s hs => c.center s hs.1
    analytic_q := fun s hs x hx => c.analytic_q s hs.1 x (sub s hx)
    positive := fun s hs x hx => c.positive s hs.1 x (sub s hx)
    factor := fun s hs x hx => c.factor s hs.1 x (sub s hx)
    coord := c.coord
    analytic_t := fun s hs x hx => c.analytic_t s hs.1 x (sub s hx)
    increasing := fun s hs => (c.increasing s hs.1).mono (sub s)
    jac := fun s hs x hx => c.jac s hs.1 x (sub s hx)
    left := fun s hs x hx => c.left s hs.1 x (sub s hx)
    analytic_inv := fun s hs x hx => c.analytic_inv s hs.1 x (sub s hx)
    inv_jac := fun s hs x hx => c.inv_jac s hs.1 x (sub s hx)
    inner := ?_ }, rfl⟩
  intro s hs t ht
  obtain ⟨ht',hclose⟩ := hinner s hs.2 t ht
  obtain ⟨x,hx,rfl⟩ := c.inner s hs.1 ht'
  change dist (c.inv (c.t (x,s),s)) (m s) < r at hclose
  rw [c.left s hs.1 x hx] at hclose
  exact ⟨x, mem_ball.mpr hclose, rfl⟩

end

theorem analyticTransfer.{u,v} : AnalyticTransfer.{u,v} := by
  intro F _ _ _ p m K hK hm hp hmin hpos
  obtain ⟨c⟩ := gaussianMinimumChart p m K hK hm hp
    (fun s hs => (hmin s hs).mono fun _ h => h.deriv_eq_zero) hpos
  refine ⟨c.r,c.r_pos,fun r hr hle => ?_⟩
  obtain ⟨c',he⟩ := smallerChart c hK hm hr hle
  exact ⟨c',he,chartApplication c' hK hm⟩

end AN15.Gaussian
