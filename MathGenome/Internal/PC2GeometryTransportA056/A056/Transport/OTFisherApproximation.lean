import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTWeightedLimit
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGibbsEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C04_02
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTFisherApproximation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
open MeasureTheory Filter Topology Real
open scoped ENNReal ContDiff
namespace A056.OT
variable {d : ℕ} {m : Measure (E d)} {u g V : E d → ℝ}

private lemma squareLimit {v : ℕ → E d → ℝ} (hv : ∀ n, MemLp (v n) 2 m)
    (hg : MemLp g 2 m) (ht : Tendsto (fun n => eLpNorm (v n - g) 2 m) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |v n x ^ 2 - g x ^ 2| ∂m) atTop (𝓝 0) := by
  let w := fun n => (v n - g) • (v n + g)
  have b := ht.add (tendsto_const_nhds (x := eLpNorm (g + g) 2 m))
  rw [zero_add] at b
  have a := ENNReal.Tendsto.mul ht (.inr (hg.add hg).eLpNorm_ne_top) b (.inr (by simp))
  rw [zero_mul] at a
  have t : Tendsto (fun n => eLpNorm (w n) 1 m) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a (fun _ => bot_le) ?_
    intro n
    apply (eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2)
      ((hv n).sub hg).aestronglyMeasurable ((hv n).add hg).aestronglyMeasurable).trans
    apply mul_le_mul_right
    rw [show v n + g = (v n - g) + (g + g) by abel]
    exact eLpNorm_add_le (by norm_num)
  have s := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ⊤)).comp t
  rw [ENNReal.toReal_zero] at s
  refine s.congr fun n => ?_
  have hw : AEStronglyMeasurable (w n) m :=
    ((hv n).sub hg).aestronglyMeasurable.smul ((hv n).add hg).aestronglyMeasurable
  rw [Function.comp_apply, eLpNorm_one_eq_lintegral_enorm hw,
    ← integral_norm_eq_lintegral_enorm hw]
  simp only [w, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Real.norm_eq_abs,
    ← mul_comm (v n _ + g _) _, sq_sub_sq]

private lemma testLimit {a : ℕ → E d → ℝ} {b : E d → ℝ}
    (ha : ∀ n, Integrable (a n) m) (hb : Integrable b m)
    (ht : Tendsto (fun n => ∫ x, |a n x - b x| ∂m) atTop (𝓝 0))
    (f : BoundedContinuousFunction (E d) ℝ) :
    Tendsto (fun n => ∫ x, a n x * f x ∂m) atTop (𝓝 (∫ x, b x * f x ∂m)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have t := ht.const_mul ‖f‖
  rw [mul_zero] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun _ => dist_nonneg) ?_
  intro n
  have hi {k : E d → ℝ} (h : Integrable k m) : Integrable (fun x => k x * f x) m :=
    h.mul_bdd f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)
  dsimp only
  rw [dist_eq_norm, ← integral_sub (hi (ha n)) (hi hb), ← integral_const_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply MeasureTheory.integral_mono ((hi (ha n)).sub (hi hb)).norm
    (((ha n).sub hb).abs.const_mul _)
  intro x
  dsimp
  rw [← sub_mul, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm x) (abs_nonneg _)

private lemma gradReg (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    Continuous (gradient u) ∧ HasCompactSupport (gradient u) := by
  let L := (InnerProductSpace.toDual ℝ (E d)).symm
  exact ⟨L.continuous.comp (hu.continuous_fderiv (by simp)),
    (hs.fderiv ℝ).comp_left (map_zero L)⟩

private lemma logGrad {e c z : ℝ} (he : 0 < e) (hc : 0 < c) (hz : 0 < z)
    (hu : ContDiff ℝ ∞ u) (hV : ContDiff ℝ 1 V) (x : E d) :
    let ρ := fun y => exp (-V y) / z * ((u y ^ 2 + e) / c)
    let a := (2 * u x / (u x ^ 2 + e)) • gradient u x
    gradient (fun y => log (ρ y) + V y) x = a ∧
    gradient (fun y => log (ρ y)) x = a - gradient V x := by
  intro ρ a
  have eq : (fun y => log (ρ y)) =
      fun y => (log (u y ^ 2 + e) - (log z + log c)) - V y := by
    funext y
    dsimp [ρ]
    rw [log_mul (by positivity) (by positivity), log_div (by positivity) hz.ne',
      log_div (by positivity) hc.ne', log_exp]
    ring
  have hf := (((((hu.differentiable (by simp) x).hasFDerivAt.pow 2).add_const e).log
    (by dsimp; positivity)).sub_const (log z + log c))
  have eq' : (fun y => log (ρ y) + V y) =
      fun y => log (u y ^ 2 + e) - (log z + log c) := by
    funext y
    rw [show log (ρ y) = _ from congrFun eq y]
    exact sub_add_cancel _ _
  rw [eq', eq]
  change _ ∧ gradient ((fun y => log (u y ^ 2 + e) - (log z + log c)) - V) x = _
  simp only [gradient, hf.fderiv, (hf.sub (hV.differentiable one_ne_zero x).hasFDerivAt).fderiv,
    map_sub, map_smul, a, smul_smul, div_eq_inv_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub, pow_one, true_and]

private lemma perturbedInt [IsFiniteMeasure m] (hu : Continuous u) (hs : HasCompactSupport u)
    {F : ℝ → ℝ} (h : Continuous F) : Integrable (fun x => F (u x)) m := by
  have s := hs.comp_left (g := fun y => F y - F 0) (sub_self _)
  have hi := ((h.comp hu).sub continuous_const).integrable_of_hasCompactSupport (μ := m) s
  simpa [Function.comp_def] using hi.add (integrable_const (F 0))

private lemma fisherBound [IsFiniteMeasure m] {e c : ℝ} (he : 0 < e) (hc : 0 < c)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (hV : ContDiff ℝ 1 V)
    {ν : ProbabilityMeasure (E d)} {ρ : E d → ℝ} (hρ : PositiveC1Density ν ρ)
    (hν : ν.toMeasure = m.withDensity (fun x => ENNReal.ofReal ((u x ^ 2 + e) / c)))
    (h : ∀ x, gradient (fun y => log (ρ y) + V y) x =
      (2 * u x / (u x ^ 2 + e)) • gradient u x) :
    ∃ hI : relativeFisher V ν ρ hV hρ < ⊤,
      relativeFisherReal V ν ρ hV hρ hI ≤ 4 / c * ∫ x, ‖gradient u x‖ ^ 2 ∂m := by
  obtain ⟨ha,hb⟩ := gradReg hu hs
  have hi := (memLp_two_iff_integrable_sq_norm (ha.aestronglyMeasurable (μ := m))).mp (ha.memLp_of_hasCompactSupport hb)
  have hr : Measurable (fun x => ENNReal.ofReal ((u x ^ 2 + e) / c)) := by
    have := hu.continuous
    fun_prop
  have b : relativeFisher V ν ρ hV hρ ≤
      ENNReal.ofReal (4 / c * ∫ x, ‖gradient u x‖ ^ 2 ∂m) := by
    unfold relativeFisher
    rw [hν, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hr (by simp),
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
        (ae_of_all _ fun x => by dsimp; positivity)]
    apply lintegral_mono
    intro x
    simp only [Pi.mul_apply, h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hx : 0 < u x ^ 2 + e := by positivity
    calc
      _ = 4 / c * (u x ^ 2 / (u x ^ 2 + e)) * ‖gradient u x‖ ^ 2 := by field_simp; ring
      _ ≤ _ := by
        rw [mul_assoc]
        gcongr
        exact mul_le_of_le_one_left (sq_nonneg _) ((div_le_one hx).2 (by linarith))
  exact ⟨b.trans_lt ENNReal.ofReal_lt_top,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top b).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)))⟩

private lemma second {μ : ProbabilityMeasure (E d)} (h : HasFiniteMoment 2 μ) :
    Integrable (fun x => ‖x‖ ^ 2) μ.toMeasure := by
  simpa only [Real.rpow_two] using (euclideanMomentIff (p := 2) (by norm_num) μ).mp h

private lemma gradLp {μ : ProbabilityMeasure (E d)} (h : HasFiniteMoment 2 μ)
    (hV : ContDiff ℝ 1 V) {C : ℝ} (hb : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖)) :
    MemLp (gradient V) 2 μ.toMeasure := by
  have hi := (memLp_two_iff_integrable_sq continuous_norm.aestronglyMeasurable).mpr (second h)
  have hm := ((memLp_const (μ := μ.toMeasure) (p := 2) (1 : ℝ)).add hi).const_mul C
  refine hm.of_le ?_ (ae_of_all _ fun x => (hb x).trans (le_abs_self _))
  exact ((InnerProductSpace.toDual ℝ (E d)).symm.continuous.comp
    (hV.continuous_fderiv one_ne_zero)).aestronglyMeasurable

private lemma growth {e c z C : ℝ} (he : 0 < e) (hc : 0 < c) (hz : 0 < z)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) (hV : ContDiff ℝ 1 V)
    (hb : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖)) :
    ∃ B : ℝ, ∀ x, ‖gradient (fun y => log (exp (-V y) / z * ((u y ^ 2 + e) / c))) x‖ ≤
      B * (1 + ‖x‖) := by
  have hl := logGrad he hc hz hu hV
  have huc := hu.continuous
  obtain ⟨ha,hs'⟩ := gradReg hu hs
  let q : E d → ℝ := fun x => 2 * u x / (u x ^ 2 + e)
  have cq : Continuous q := by
    unfold q
    exact (continuous_const.mul huc).div ((huc.pow 2).add continuous_const)
      (fun x => (show 0 < u x ^ 2 + e by positivity).ne')
  have ca : Continuous (q • gradient u) := cq.smul ha
  obtain ⟨B,hB⟩ := ca.bounded_above_of_compact_support (hs'.smul_left (f := q))
  refine ⟨B+C, fun x => ?_⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x)
  calc
    _ = ‖(q • gradient u) x - gradient V x‖ := congrArg (fun y : E d => ‖y‖) (hl x).2
    _ ≤ ‖(q • gradient u) x‖ + ‖gradient V x‖ := norm_sub_le _ _
    _ ≤ B * (1 + ‖x‖) + C * (1 + ‖x‖) :=
      add_le_add ((hB x).trans (le_mul_of_one_le_right hB0
        (le_add_of_nonneg_right (norm_nonneg x)))) (hb x)
    _ = _ := (add_mul B C _).symm

set_option maxHeartbeats 800000 in
private lemma regularLaw (hd : 1 ≤ d) {K e C : ℝ} (hK : 0 < K) (he : 0 < e)
    (hV : ContDiff ℝ 1 V) (hv : ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2))
    (hb : ∀ x, ‖gradient V x‖ ≤ C * (1 + ‖x‖))
    (h₀ : 0 < gibbsMass V) (hf : gibbsMass V < ⊤)
    (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    let γ := gibbsLaw V h₀ hf
    let m := γ.toMeasure
    let c := ∫ x, u x ^ 2 + e ∂m
    ∃ (ν : Pp (E d) 2 (by norm_num)) (ρ : E d → ℝ),
      0 < c ∧ ν.law.toMeasure = m.withDensity (fun x => ENNReal.ofReal ((u x ^ 2 + e) / c)) ∧
      (⊥ < entropy ν.law ∧ entropy ν.law < ⊤) ∧
      (0 ≤ relativeEntropy ν.law γ ∧ relativeEntropy ν.law γ < ⊤) ∧
      (∃ B : ℝ, ∀ x, ‖gradient (fun y => log (ρ y)) x‖ ≤ B * (1 + ‖x‖)) ∧
      MemLp (gradient V) 2 ν.law.toMeasure ∧
      ∃ hρ : PositiveC1Density ν.law ρ, ∃ hI : relativeFisher V ν.law ρ hV hρ < ⊤,
        relativeFisherReal V ν.law ρ hV hρ hI ≤ 4 / c * ∫ x, ‖gradient u x‖ ^ 2 ∂m := by
  intro γ m c
  obtain ⟨_,_,_,hm,_⟩ := confinement hd hK hV.continuous hv
  have h2 : Integrable (fun x => ‖x‖ ^ 2) m := second hm
  have huc := hu.continuous
  have hi := (huc.memLp_of_hasCompactSupport (μ := m) (p := 2) hs).integrable_sq
  have hc : 0 < c := by
    unfold c
    rw [MeasureTheory.integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact add_pos_of_nonneg_of_pos (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) he
  let r := fun x => (u x ^ 2 + e) / c
  have hp (x) : 0 < r x := by unfold r; positivity
  have hr : Measurable r := by unfold r; fun_prop
  have hrI : Integrable r m := (hi.add (integrable_const e)).div_const c
  let M := m.withDensity (fun x => ENNReal.ofReal (r x))
  have hM : IsProbabilityMeasure M := by
    constructor
    unfold M
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hrI (ae_of_all _ fun x => (hp x).le)]
    unfold r
    rw [integral_div, show (∫ x, u x ^ 2 + e ∂m) = c from rfl, div_self hc.ne', ENNReal.ofReal_one]
  let ν : ProbabilityMeasure (E d) := ⟨M,hM⟩
  have hν : HasFiniteMoment 2 ν := by
    refine ⟨0, ?_⟩
    change Integrable _ (m.withDensity (fun x => ENNReal.ofReal (r x)))
    rw [integrable_withDensity_iff_integrable_smul₀' hr.ennreal_ofReal.aemeasurable (by simp)]
    simp only [dist_zero_left, Real.rpow_two, ENNReal.toReal_ofReal (hp _).le, smul_eq_mul]
    have hw := ((continuous_norm.mul huc).memLp_of_hasCompactSupport (μ := m) (p := 2)
      (HasCompactSupport.mul_left (f := fun x => ‖x‖) hs)).integrable_sq
    refine ((hw.add (h2.const_mul e)).div_const c).congr (ae_of_all _ fun x => ?_)
    dsimp [r]
    ring
  have ht : relativeEntropy ν γ < ⊤ := by
    have hj : Integrable (fun x => r x * log (r x)) m :=
      perturbedInt (F := fun t => (t^2 + e) / c * log ((t^2 + e) / c)) huc hs
        (Continuous.mul (by fun_prop) (Continuous.log (by fun_prop) (fun t => by positivity)))
    rw [relativeEntropy_density ν γ hr.aemeasurable (ae_of_all _ fun x => (hp x).le) rfl,
      integral_real hj]
    exact EReal.coe_lt_top _
  have hz := ENNReal.toReal_pos h₀.ne' hf.ne
  let ρ := fun x => exp (-V x) / (gibbsMass V).toReal * r x
  have hρ : PositiveC1Density ν ρ := by
    refine ⟨fun x => mul_pos (div_pos (exp_pos _) hz) (hp x), ?_, ?_⟩
    · have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
      unfold ρ r
      fun_prop
    · change ((gibbsMass V)⁻¹ • (euclideanVolume d).withDensity
        (fun x => ENNReal.ofReal (exp (-V x)))).withDensity _ = _
      have := hV.continuous
      rw [← withDensity_smul _ (by fun_prop), ← withDensity_mul _ (by fun_prop) hr.ennreal_ofReal]
      congr 1
      funext x
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, ρ]
      rw [ENNReal.ofReal_mul (by positivity), div_eq_inv_mul, ← ENNReal.toReal_inv,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr h₀.ne')]
  have hl := logGrad he hc hz hu hV
  refine ⟨⟨ν,hν⟩, ρ, hc, rfl, (gibbsEntropy_finite hd hK hV.continuous hv h₀ hf ν hν ht).1,
    ⟨relativeEntropy_nonneg ν γ, ht⟩, ?_, gradLp hν hV hb, hρ,
    fisherBound (m := m) he hc hu hs hV hρ rfl (fun x => (hl x).1)⟩
  exact growth he hc hz hu hs hV hb

private lemma normalizedLimit {v : ℕ → E d → ℝ} {ε c : ℕ → ℝ}
    {μ : Measure (E d)} {ν : ℕ → Measure (E d)}
    (hv : ∀ n, Continuous (v n)) (hg : MemLp g 2 m)
    (he : ∀ n, 0 < ε n) (hte : Tendsto ε atTop (𝓝 0))
    (hc : ∀ n, 0 < c n) (htc : Tendsto c atTop (𝓝 1))
    (hμ : μ = m.withDensity (fun x => ENNReal.ofReal (g x ^ 2)))
    (hν : ∀ n, ν n = m.withDensity (fun x => ENNReal.ofReal ((v n x ^ 2 + ε n) / c n)))
    {f : E d → ℝ} (hf : Integrable f m)
    (hi : ∀ n, Integrable (fun x => v n x ^ 2 * f x) m)
    (ht : Tendsto (fun n => ∫ x, v n x ^ 2 * f x ∂m) atTop (𝓝 (∫ x, g x ^ 2 * f x ∂m))) :
    Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂μ)) := by
  rw [hμ, integral_withDensity_eq_integral_toReal_smul₀
    hg.integrable_sq.aestronglyMeasurable.aemeasurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
  have t := (ht.add (hte.mul_const (∫ x, f x ∂m))).div htc one_ne_zero
  rw [zero_mul, add_zero, div_one] at t
  refine t.congr fun n => ?_
  have hr : Measurable (fun x => ENNReal.ofReal ((v n x ^ 2 + ε n) / c n)) := by
    have := hv n
    fun_prop
  have hn := he n
  have hn' := hc n
  rw [Pi.div_apply, hν, integral_withDensity_eq_integral_toReal_smul hr (by simp),
    ← integral_const_mul, ← MeasureTheory.integral_add (hi n) (hf.const_mul _),
    ← integral_div]
  apply MeasureTheory.integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

set_option maxHeartbeats 800000 in
theorem fisherApproximation : Spec.fisherApproximation := by
  intro d hd K hK V hV hv hb h₀ hf γ m g G hw hn hG u hu ht hs
  obtain ⟨C,hC⟩ := hb
  obtain ⟨hwg,hwlim,μ,hμ,hμ2⟩ := weightedLimit hd hK hV hv h₀ hf g G hw hn hG
  let P : Pp (E d) 2 (by norm_num) := ⟨μ,hμ2⟩
  let ε := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have he (n) : 0 < ε n := by unfold ε; positivity
  have hte : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : StrictAnti ε := by
    intro i j hij
    exact one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast Nat.add_lt_add_right hij 1)
  let c := fun n => ∫ x, u n x ^ 2 + ε n ∂m
  choose ν ρ hν using fun n =>
    regularLaw hd hK (he n) hV hv hC h₀ hf (hu n).1 (hu n).2
  have hi (n) : MemLp (u n) 2 m :=
    (hu n).1.continuous.memLp_of_hasCompactSupport (hu n).2
  have hg : MemLp g 2 m := by
    obtain ⟨i,hi'⟩ := (ENNReal.tendsto_nhds_zero.mp ht 1 one_pos).exists
    have hdif : MemLp (u i - g) 2 m := hi'.trans_lt ENNReal.one_lt_top
    simpa using (hi i).sub hdif
  have hl := squareLimit hi hg ht
  have tests := testLimit (a := fun n x => u n x ^ 2) (fun n => (hi n).integrable_sq)
    hg.integrable_sq hl
  have htc : Tendsto c atTop (𝓝 1) := by
    have t : Tendsto (fun n => ∫ x, u n x ^ 2 ∂m) atTop (𝓝 1) := by
      simpa [hn] using tests 1
    have s := t.add hte
    rw [add_zero] at s
    refine s.congr fun n => ?_
    unfold c
    rw [MeasureTheory.integral_add (hi n).integrable_sq (integrable_const _), integral_const,
      probReal_univ, one_smul]
  refine ⟨ε,P,ν,ρ,he,ha,hte,hμ,htc,hν,hl,?_⟩
  have conv := @normalizedLimit d m g u ε c P.law.toMeasure (fun n => (ν n).law.toMeasure)
    (fun n => (hu n).1.continuous) hg he hte (fun n => (hν n).1) htc hμ
    (fun n => (hν n).2.1)
  have narrow : Tendsto (fun n => (ν n).law) atTop (𝓝 P.law) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    exact conv (f.integrable m) (fun n => (hi n).integrable_sq.mul_bdd
      f.continuous.aestronglyMeasurable (ae_of_all _ f.norm_coe_le_norm)) (tests f)
  obtain ⟨_,_,_,hm,_⟩ := confinement hd hK hV.continuous hv
  have h2 : Integrable (fun x => ‖x‖ ^ 2) m := second hm
  have hiw (n) : MemLp (fun x => ‖x‖ * u n x) 2 m :=
    (continuous_norm.mul (hu n).1.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.mul_left (f := fun x => ‖x‖) (hu n).2)
  have hlw := squareLimit hiw hwg (hwlim u hu ht hs)
  have moments : Tendsto (fun n => ∫ x, ‖x‖ ^ 2 ∂(ν n).law.toMeasure) atTop
      (𝓝 (∫ x, ‖x‖ ^ 2 ∂P.law.toMeasure)) := by
    apply conv h2
    · intro n
      simpa only [mul_pow, mul_comm] using (hiw n).integrable_sq
    · have s := testLimit (a := fun n x => (‖x‖ * u n x) ^ 2)
        (fun n => (hiw n).integrable_sq) hwg.integrable_sq hlw 1
      simpa [mul_pow, mul_comm] using s
  refine ⟨moments, ?_⟩
  obtain ⟨_,h₁,h₂⟩ := wassersteinTopology ν P 0
  apply h₂
  apply h₁
  refine ⟨narrow, ?_⟩
  simpa only [dist_zero_left, Real.rpow_two] using moments

end A056.OT
