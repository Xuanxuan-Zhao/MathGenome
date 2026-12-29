import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTRecoverEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTIntegralRules
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTDensityVersions
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTBoundedApprox
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Topology Set
open scoped ENNReal
namespace A056.OT
noncomputable section

variable {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]

private def φ (x : ℝ) := x * Real.log x
private lemma contφ : Continuous φ := Real.continuous_mul_log

omit [MetricSpace Z] [CompactSpace Z] [BorelSpace Z] in
private lemma intφ (m : Measure Z) [IsFiniteMeasure m] {f : Z → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (h : integral m (fun x => (φ (f x) : EReal)) < ⊤) :
    Integrable (fun x => φ (f x)) m := by
  let g := fun x => φ (f x)
  have hg : Measurable g := contφ.measurable.comp hf
  have hb (x) : -1 ≤ g x := by
    exact le_trans (by linarith [hp x] : -1 ≤ f x - 1) (Real.self_sub_one_le_mul_log (hp x))
  have hs := (integral_shift (μ := m) (b := (-1 : ℝ)) hg.coe_real_ereal
    (fun x => EReal.coe_le_coe_iff.mpr (hb x))).2
  rw [hs] at h
  have hi : Integrable (fun x => g x - (-1)) m := by
    refine ⟨(hg.sub measurable_const).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => sub_nonneg.mpr (hb x))).mpr ?_⟩
    simp only [← EReal.coe_sub] at h
    change ((∫⁻ x, ENNReal.ofReal (g x - -1) ∂m) : EReal) + ↑(m.real univ * -1) < ⊤ at h
    by_contra! ht
    rw [top_le_iff.mp ht, EReal.coe_ennreal_top, EReal.top_add_of_ne_bot (by simp)] at h
    exact lt_irrefl _ h
  simpa only [Pi.add_apply, sub_add_cancel] using hi.fun_add (integrable_const (-1 : ℝ))

private lemma cint (m : Measure Z) [IsFiniteMeasure m] {f : Z → ℝ}
    (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [MetricSpace Z] [CompactSpace Z] [BorelSpace Z] in
private lemma triangle (m : Measure Z) {f g k : Z → ℝ}
    (hf : Integrable f m) (hg : Integrable g m) (hk : Integrable k m) :
    (∫ x, |f x - k x| ∂m) ≤ (∫ x, |f x - g x| ∂m) + ∫ x, |g x - k x| ∂m := by
  have h₁ : Integrable (fun x => |f x - g x|) m := (hf.sub hg).abs
  have h₂ : Integrable (fun x => |g x - k x|) m := (hg.sub hk).abs
  rw [← MeasureTheory.integral_add h₁ h₂]
  exact integral_mono (hf.sub hk).abs ((hf.sub hg).abs.add (hg.sub hk).abs)
    (fun x => abs_sub_le _ _ _)

private lemma approximate (m : Measure Z) [IsFiniteMeasure m] {f : Z → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f m)
    (he : Integrable (fun x => φ (f x)) m) :
    ∃ g : ℕ → Z → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, 0 ≤ g n x) ∧
      Tendsto (fun n => ∫ x, |f x - g n x| ∂m) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, φ (g n x) ∂m) atTop (𝓝 (∫ x, φ (f x) ∂m)) := by
  let t := fun (n : ℕ) x => min (f x) (n + 1 : ℝ)
  have tm (n) : Measurable (t n) := hf.min measurable_const
  have tr (n : ℕ) (x : Z) : t n x ∈ Icc 0 (n + 1 : ℝ) :=
    ⟨le_min (hp x) (by positivity), min_le_right _ _⟩
  have ti (n) : Integrable (t n) m := hi.mono' (tm n).aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (tr n x).1]; exact min_le_left _ _)
  have te (x) : ∀ᶠ n in atTop, t n x = f x := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))] with n hn
    exact min_eq_left (hn.trans (le_add_of_nonneg_right zero_le_one))
  have tl : Tendsto (fun n => ∫ x, |f x - t n x| ∂m) atTop (𝓝 0) := by
    rw [← integral_zero Z ℝ (μ := m)]
    refine tendsto_integral_of_dominated_convergence f
      (fun n => (hi.sub (ti n)).abs.aestronglyMeasurable) hi
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · simp only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr
        (show t n x ≤ f x from min_le_left _ _))]
      exact sub_le_self _ (tr n x).1
    · apply tendsto_const_nhds.congr'
      filter_upwards [te x] with n hn
      simp [hn]
  have th : Tendsto (fun n => ∫ x, φ (t n x) ∂m) atTop (𝓝 (∫ x, φ (f x) ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |φ (f x)|)
      (fun n => (contφ.measurable.comp (tm n)).aestronglyMeasurable) he.abs
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs]
      unfold t
      rcases le_total (f x) (n + 1 : ℝ) with h | h
      · rw [min_eq_left h]
      rw [min_eq_right h, φ, abs_of_nonneg (Real.mul_log_nonneg (by simp : 1 ≤ (n + 1 : ℝ)))]
      exact le_trans (mul_le_mul h (Real.log_le_log (by positivity) h)
        (Real.log_nonneg (by simp)) (hp x)) (le_abs_self _)
    · apply tendsto_const_nhds.congr'
      filter_upwards [te x] with n hn
      rw [hn]
  have pick (n : ℕ) : ∃ u : Z → ℝ, Continuous u ∧ (∀ x, 0 ≤ u x) ∧
      (∫ x, |t n x - u x| ∂m) ≤ 1 / (n + 1 : ℝ) ∧
      dist (∫ x, φ (t n x) ∂m) (∫ x, φ (u x) ∂m) ≤ 1 / (n + 1 : ℝ) := by
    obtain ⟨u, uc, ur, ul, uh⟩ := Transport.boundedApprox m (by positivity : 0 ≤ (n + 1 : ℝ))
      _ (tm n) (tr n)
    have pos : 0 < 1 / (n + 1 : ℝ) := by positivity
    obtain ⟨j, hj, hj'⟩ := ((ul.eventually (gt_mem_nhds pos)).and
      (Metric.tendsto_nhds.mp (uh φ contφ.continuousOn) _ pos)).exists
    exact ⟨u j, uc j, fun x => (ur j x).1, hj.le, by rw [dist_comm]; exact hj'.le⟩
  choose g gc gp gl gh using pick
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine ⟨g, gc, gp, ?_, tendsto_of_tendsto_of_dist th ?_⟩
  · have hu := tl.add lim
    rw [zero_add] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => integral_nonneg fun _ => abs_nonneg _) fun n =>
        (triangle m hi (ti n) (cint m (gc n))).trans (add_le_add le_rfl (gl n))
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => dist_nonneg) gh

private lemma scaleφ (m : Measure Z) [IsFiniteMeasure m] {g : Z → ℝ}
    (hg : Continuous g) {c : ℝ} (hc : c ≠ 0) (hn : ∫ x, c * g x ∂m = 1) :
    (∫ x, φ (c * g x) ∂m) = c * (∫ x, φ (g x) ∂m) + Real.log c := by
  have eq (x) : φ (c * g x) = c * φ (g x) + Real.log c * (c * g x) := by
    by_cases h : g x = 0
    · simp [φ, h]
    unfold φ
    rw [Real.log_mul hc h]
    ring
  simp_rw [eq]
  rw [MeasureTheory.integral_add ((cint m (f := fun x => φ (g x)) (contφ.comp hg)).const_mul c)
    (((cint m hg).const_mul c).const_mul (Real.log c)), integral_const_mul,
    integral_const_mul, hn, mul_one]

private lemma normalized (m : Measure Z) [IsFiniteMeasure m] {f : Z → ℝ}
    (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f m)
    (hm : ∫ x, f x ∂m = 1) (he : Integrable (fun x => φ (f x)) m) :
    ∃ r : ℕ → Z → ℝ, (∀ n, Continuous (r n)) ∧ (∀ n x, 0 ≤ r n x) ∧
      (∀ n, ∫ x, r n x ∂m = 1) ∧
      Tendsto (fun n => ∫ x, |f x - r n x| ∂m) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, φ (r n x) ∂m) atTop (𝓝 (∫ x, φ (f x) ∂m)) := by
  obtain ⟨g, gc, gp, gl, gh⟩ := approximate m hf hp hi he
  let z := fun n => ∫ x, g n x ∂m
  have hz : Tendsto z atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_dist tendsto_const_nhds
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds gl
        (fun _ => dist_nonneg) ?_)
    intro n
    change dist (1 : ℝ) (∫ x, g n x ∂m) ≤ _
    rw [Real.dist_eq, ← hm, ← integral_sub hi (cint m (gc n))]
    exact abs_integral_le_integral_abs
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually (lt_mem_nhds zero_lt_one))
  let c := fun n : ℕ => (z (n + N))⁻¹
  have cp (n) : 0 < c n := inv_pos.mpr (hN _ (Nat.le_add_left N n))
  have hzt := hz.comp (tendsto_add_atTop_nat N)
  have cl : Tendsto c atTop (𝓝 1) := by
    simpa only [inv_one, c, Function.comp_apply] using hzt.inv₀ one_ne_zero
  let r := fun n x => c n * g (n + N) x
  have rc (n) : Continuous (r n) := continuous_const.mul (gc _)
  have rn (n) : ∫ x, r n x ∂m = 1 := by
    unfold r
    rw [integral_const_mul]
    exact inv_mul_cancel₀ (hN _ (Nat.le_add_left N n)).ne'
  refine ⟨r, rc, fun n x => mul_nonneg (cp n).le (gp _ _), rn, ?_, ?_⟩
  · have hu := (gl.comp (tendsto_add_atTop_nat N)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub cl).abs.mul hzt)
    simp only [sub_self, abs_zero, zero_mul, add_zero, Function.comp_apply] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
    intro n
    refine (triangle m hi (cint m (gc (n + N))) (cint m (rc n))).trans ?_
    refine add_le_add le_rfl (le_of_eq ?_)
    unfold z
    rw [← integral_const_mul]
    apply MeasureTheory.integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    change |g (n + N) x - c n * g (n + N) x| = |1 - c n| * g (n + N) x
    rw [← one_sub_mul, abs_mul, abs_of_nonneg (gp _ _)]
  · have hu := (cl.mul (gh.comp (tendsto_add_atTop_nat N))).add (cl.log one_ne_zero)
    rw [one_mul, Real.log_one, add_zero] at hu
    exact hu.congr' (Eventually.of_forall fun n =>
      (scaleφ m (gc (n + N)) (cp n).ne' (rn n)).symm)

private lemma makeLaw (m : ProbabilityMeasure Z) {r : Z → ℝ}
    (hr : Continuous r) (hp : ∀ x, 0 ≤ r x) (hm : ∫ x, r x ∂(m : Measure Z) = 1) :
    ∃ ν : ProbabilityMeasure Z,
      (m : Measure Z).withDensity (fun x => ENNReal.ofReal (r x)) = (ν : Measure Z) ∧
      relativeEntropy ν m = ↑(∫ x, φ (r x) ∂(m : Measure Z)) := by
  let w := fun x => ENNReal.ofReal (r x)
  have hw : IsProbabilityMeasure ((m : Measure Z).withDensity w) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (cint _ hr) (Eventually.of_forall hp), hm,
      ENNReal.ofReal_one]
  let ν : ProbabilityMeasure Z := ⟨_, hw⟩
  have ac : (ν : Measure Z) ≪ (m : Measure Z) := withDensity_absolutelyContinuous _ _
  obtain ⟨hd, hd', hdw⟩ := OTEntropy.densityLaw ν m ac
  have he := density_unique hd.ennreal_ofReal.aemeasurable
    hr.measurable.ennreal_ofReal.aemeasurable hdw
  refine ⟨ν, rfl, ?_⟩
  rw [relativeEntropy, entropyAgainst, if_pos ac]
  refine Eq.trans (integral_congr_ae ?_) (integral_real
    (cint (m : Measure Z) (f := fun x => φ (r x)) (contφ.comp hr)))
  filter_upwards [he] with x hx
  have hx' := congrArg ENNReal.toReal hx
  rw [ENNReal.toReal_ofReal (hd' x), ENNReal.toReal_ofReal (hp x)] at hx'
  rw [hx']
  rfl

theorem recoverEntropy : Spec.recoverEntropy := by
  intro Z _ _ _ _ μ m h
  rw [relativeEntropy, entropyAgainst] at h
  split at h
  case isFalse => exact (lt_irrefl _ h).elim
  case isTrue ac =>
    let σ := (m : Measure Z)
    let f := entropyDensity μ σ
    obtain ⟨hf, hp, hw⟩ := OTEntropy.densityLaw μ σ ac
    have mass : (∫⁻ x, ENNReal.ofReal (f x) ∂σ) = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, hw, measure_univ]
    have hi : Integrable f σ :=
      ⟨hf.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall hp)).mpr (mass.trans_lt ENNReal.one_lt_top)⟩
    have hm : ∫ x, f x ∂σ = 1 := by
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hi.aestronglyMeasurable,
        mass, ENNReal.toReal_one]
    have he := intφ σ hf hp h
    obtain ⟨r, rc, rp, rn, rl, rh⟩ := normalized σ hf hp hi hm he
    choose ν hν eν using fun n => makeLaw m (rc n) (rp n) (rn n)
    refine ⟨r, ν, rc, rp, rn, hν, hw, rl, ?_⟩
    have eq : relativeEntropy μ m = ↑(∫ x, φ (f x) ∂σ) := by
      rw [relativeEntropy, entropyAgainst, if_pos ac]
      exact integral_real he
    rw [eq]
    exact (EReal.tendsto_coe.mpr rh).congr' (Eventually.of_forall fun n => (eν n).symm)

end
end A056.OT
