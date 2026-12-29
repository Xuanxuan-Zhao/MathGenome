import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.C05_09
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.CommutatorBound
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace FourVolumes.EQ01.Friedrichs
open Spatial.Spec (Space)
open CommutatorBound
open private dominated smooth_cont act_est l1 dir_reg smooth_int mult from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.CommutatorBound
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {ρ k : Space n → ℝ} {A : Space n → E →L[ℝ] E} {u w : Space n → E}

private lemma small {B t : ℝ≥0∞} (hb : B < ⊤) (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ ENNReal.ofReal d * B ≤ t := by
  have hh : Tendsto ENNReal.ofReal (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ENNReal.continuous_ofReal.continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  have hm : Tendsto (fun d => ENNReal.ofReal d * B) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const hh (Or.inr hb.ne)
  exact (Eventually.and (show ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d from self_mem_nhdsWithin) (ENNReal.tendsto_nhds_zero.mp hm t ht)).exists

private lemma shrink (h : kernel ρ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z, dilate ε ρ z ≠ 0 → ‖z‖ < r := by
  obtain ⟨R, hR, hb⟩ := h.2.1.isCompact.isBounded.subset_ball_lt 0 (0 : Space n)
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (div_pos hr hR))] with ε (he : 0 < ε) (he' : ε < r / R) z hz
  have hz' : ρ (ε⁻¹ • z) ≠ 0 := right_ne_zero_of_mul hz
  have hm := Metric.mem_ball.mp (hb (subset_tsupport ρ hz'))
  rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he),
    inv_mul_lt_iff₀ he] at hm
  exact hm.trans ((lt_div_iff₀ hR).mp he')

lemma lower_limit (h : kernel ρ) (hc : Continuous A) (hs : HasCompactSupport A)
    (hu : MemLp u 2 volume) :
    Tendsto (fun ε => eLpNorm (lower (dilate ε ρ) A u) 2 volume) (𝓝[>] 0) (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.mpr fun t ht => ?_
  obtain ⟨d, hd, hd'⟩ := small hu.eLpNorm_lt_top ht
  obtain ⟨r, hr, hm⟩ := Metric.uniformContinuous_iff.mp
    (hs.uniformContinuous_of_continuous hc) d hd
  filter_upwards [self_mem_nhdsWithin, shrink h hr] with ε (he : 0 < ε) hz
  let k := dilate ε ρ
  have hk : kernel k := h.scale he
  have hi := hk.1.continuous.integrable_of_hasCompactSupport (μ := volume) hk.2.1
  have hw : Continuous (lower k A u) :=
    (smooth_cont hk.1.continuous hk.2.1 (act_est hc hs hu).1).sub
      (hc.clm_apply (smooth_cont hk.1.continuous hk.2.1 hu))
  have hb := dominated hd.le hu hi hw (by
    intro x hx
    rw [lower_formula hc hs hk.1.continuous hk.2.1 hu, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hx.const_mul _)
    refine Eventually.of_forall fun y => ?_
    by_cases hy : k (x-y) = 0
    · simp [hy]
    have ha : ‖A y - A x‖ ≤ d := by
      rw [← dist_eq_norm_sub]
      exact (hm (by rw [dist_comm, dist_eq_norm_sub]; exact hz _ hy)).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk.2.2.1 _)]
    exact (mul_le_mul_of_nonneg_left (((A y - A x).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) (hk.2.2.1 _)).trans_eq
        (mul_left_comm _ _ _))
  rw [l1 hi hk.2.2.1, hk.2.2.2, ENNReal.ofReal_one, mul_one] at hb
  exact hb.2.trans hd'

omit [FiniteDimensional ℝ E] in
private lemma test_dir (hk : Continuous k) (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u)
    (v : Space n) : dir v (smooth k u) = smooth k (dir v u) := by
  funext x
  have hl := hk.locallyIntegrable (μ := volume)
  change fderiv ℝ (convolution u k (mult E) volume) x v = _
  rw [(hs.hasFDerivAt_convolution_left (mult E) hu hl x).fderiv]
  exact ContinuousLinearMap.integral_apply ((hs.fderiv ℝ).convolutionExists_left
    ((mult E).precompL (Space n)) (hu.continuous_fderiv one_ne_zero) hl x) v

omit [FiniteDimensional ℝ E] in
private lemma smooth_sub (hc : Continuous k) (hs : HasCompactSupport k)
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    smooth k (u-w) = smooth k u - smooth k w := by
  funext x
  unfold smooth
  rw [Pi.sub_apply, ← integral_sub (smooth_int hc hs hu x) (smooth_int hc hs hw x)]
  simp only [Pi.sub_apply, smul_sub]

omit [FiniteDimensional ℝ E] in
private lemma act_sub (A : Space n → E →L[ℝ] E) (u w : Space n → E) :
    act A (u-w) = act A u - act A w := by
  ext x
  simp [act]

private lemma test_first (hk : kernel k) (v : Space n)
    (hc : ContDiff ℝ 1 A) (hs : HasCompactSupport A)
    (hu : ContDiff ℝ 1 u) (ht : HasCompactSupport u) :
    first k v A u = lower k A (dir v u) := by
  have ha : ContDiff ℝ 1 (act A u) := hc.clm_apply hu
  have hb : HasCompactSupport (act A u) := hs.mono (by
    intro x hx
    exact fun he => hx (by simp [act, he]))
  have hp : dir v (act A u) - act (dir v A) u = act A (dir v u) := by
    funext x
    have hh := ((hc.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv
    unfold dir act
    rw [Pi.sub_apply, hh]
    simp
  obtain ⟨h₁,h₂⟩ := dir_reg ha hb v
  obtain ⟨h₃,h₄⟩ := dir_reg hc hs v
  unfold first lower
  rw [test_dir hk.1.continuous ha hb, test_dir hk.1.continuous hu ht,
    ← smooth_sub hk.1.continuous hk.2.1 (h₁.memLp_of_hasCompactSupport h₂)
      (act_est h₃ h₄ (hu.continuous.memLp_of_hasCompactSupport ht)).1, hp]

private lemma first_sub (hk : kernel k) (v : Space n)
    (hc : ContDiff ℝ 1 A) (hs : HasCompactSupport A)
    (hu : MemLp u 2 volume) (hw : MemLp w 2 volume) :
    first k v A (u-w) = first k v A u - first k v A w := by
  have hd : ContDiff ℝ 1 k := hk.1.of_le (by simp)
  obtain ⟨hv, ht⟩ := dir_reg hd hk.2.1 v
  obtain ⟨ha, hb⟩ := dir_reg hc hs v
  have eq (z : Space n → E) (hz : MemLp z 2 volume) :
      first k v A z = smooth (dir v k) (act A z) - smooth k (act (dir v A) z) -
        act A (smooth (dir v k) z) := by
    unfold first
    rw [dir_smooth hd hk.2.1 (act_est hc.continuous hs hz).1, dir_smooth hd hk.2.1 hz]
  rw [eq _ (hu.sub hw), eq _ hu, eq _ hw, act_sub, act_sub,
    smooth_sub hv ht (act_est hc.continuous hs hu).1 (act_est hc.continuous hs hw).1,
    smooth_sub hk.1.continuous hk.2.1 (act_est ha hb hu).1 (act_est ha hb hw).1,
    smooth_sub hv ht hu hw, act_sub]
  abel

private def Good (T : ℝ → (Space n → E) → Space n → E) : Prop :=
  ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {u : Space n → E}, MemLp u 2 volume →
    (∀ {ε : ℝ}, 0 < ε → estimate u (T ε u) B) ∧
    Tendsto (fun ε => eLpNorm (T ε u) 2 volume) (𝓝[>] 0) (𝓝 0)

private lemma first_good (h : kernel ρ) (v : Space n)
    (hc : ContDiff ℝ 1 A) (hs : HasCompactSupport A) :
    Good (fun ε u => first (dilate ε ρ) v A u) := by
  let T := fun ε => first (dilate ε ρ) v A
  let B := ENNReal.ofReal (supNorm (fderiv ℝ A)) * eLpNorm (moment v ρ) 1 volume +
      ENNReal.ofReal (supNorm (dir v A))
  have hb : B < ⊤ := (firstBound h v hc hs zero_lt_one
    (u := (0 : Space n → E)) MemLp.zero).2.2.1
  have bound {z : Space n → E} (hz : MemLp z 2 volume) {ε : ℝ} (he : 0 < ε) :
      estimate z (T ε z) B := (firstBound h v hc hs he hz).2.2.2
  refine ⟨B, hb, fun {u} hu => ⟨fun {_} he => bound hu he, ?_⟩⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun t ht => ?_
  have ht' : 0 < t / 2 := ENNReal.half_pos ht.ne'
  obtain ⟨d, hd, hd'⟩ := small hb ht'
  obtain ⟨w, hw, hw', hdw⟩ := hu.exist_eLpNorm_sub_le (by simp) (by norm_num) hd
  have hm : MemLp w 2 volume := hw'.continuous.memLp_of_hasCompactSupport hw
  have hw₁ : ContDiff ℝ 1 w := hw'.of_le (by simp)
  obtain ⟨ha, hy⟩ := dir_reg hw₁ hw v
  have hl := lower_limit h hc.continuous hs (ha.memLp_of_hasCompactSupport hy)
  filter_upwards [self_mem_nhdsWithin, ENNReal.tendsto_nhds_zero.mp hl _ ht']
    with ε (he : 0 < ε) hε
  have heq : T ε u = T ε (u-w) + T ε w := by
    unfold T
    rw [first_sub (h.scale he) v hc hs hu hm, sub_add_cancel]
  change eLpNorm (T ε u) 2 volume ≤ t
  rw [heq]
  refine (eLpNorm_add_le (by norm_num)).trans ((add_le_add ?_ ?_).trans (ENNReal.add_halves t).le)
  · refine (bound (hu.sub hm) he).2.trans ?_
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hdw zero_le).trans hd'
  · unfold T
    rw [test_first (h.scale he) v hc hs hw₁ hw]
    exact hε

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma Good.add {T S : ℝ → (Space n → E) → Space n → E}
    (ht : Good T) (hs : Good S) : Good (T + S) := by
  obtain ⟨a, ha, h⟩ := ht
  obtain ⟨b, hb, g⟩ := hs
  refine ⟨a+b, ENNReal.add_lt_top.mpr ⟨ha,hb⟩, fun {u} hu => ?_⟩
  obtain ⟨h₁,h₂⟩ := h hu
  obtain ⟨g₁,g₂⟩ := g hu
  constructor
  · intro ε he
    refine ⟨(h₁ he).1.add (g₁ he).1, ?_⟩
    simp only [Pi.add_apply, add_mul]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (h₁ he).2 (g₁ he).2)
  · have hl := h₂.add g₂
    rw [zero_add] at hl
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun _ => zero_le) (fun _ => eLpNorm_add_le (by norm_num))

theorem friedrichs : Spec.friedrichs := by
  intro n E _ _ _ ρ h A C ha hs hc ht
  let T : Fin n → ℝ → (Space n → E) → Space n → E :=
    fun i ε => first (dilate ε ρ) (EuclideanSpace.single i 1) (A i)
  have sumGood (s : Finset (Fin n)) : Good (∑ i ∈ s, T i) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      refine ⟨0, by simp, fun {u} _ => ?_⟩
      simp [estimate, MemLp.zero]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact Good.add (first_good h _ (ha i) (hs i)) ih
  have low : Good (fun ε => lower (dilate ε ρ) C) :=
    ⟨2 * ENNReal.ofReal (supNorm C), by finiteness,
      fun {_} hu => ⟨fun {_} he => lowerBound h hc ht he hu, lower_limit h hc ht hu⟩⟩
  have eq : comm ρ A C = (fun ε => lower (dilate ε ρ) C) + ∑ i, T i := by
    funext ε u
    simp only [comm, Pi.add_apply, Finset.sum_apply, T]
  change Good (comm ρ A C)
  rw [eq]
  exact low.add (sumGood _)

end FourVolumes.EQ01.Friedrichs
