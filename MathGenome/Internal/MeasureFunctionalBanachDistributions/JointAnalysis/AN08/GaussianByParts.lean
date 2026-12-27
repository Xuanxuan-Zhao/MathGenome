import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.GaussianByParts
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.Gaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
noncomputable section
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ}

-- Start with g(y) p(u), where p has integral one. The two shears give
-- y = x + t • e and u = t - y i = -x i. Thus p(u) is constant on
-- each t-line and the inner integral vanishes by the improper FTC.
private theorem line_zero (i : Fin n) (f g : E n → ℝ) (hg : Integrable g)
    (hd : ∀ (x : E n) (t : ℝ), HasDerivAt
      (fun s : ℝ => f (x + s • EuclideanSpace.single i 1))
      (g (x + t • EuclideanSpace.single i 1)) t)
    (hb : ∀ᵐ x : E n ∂volume,
      let F := fun s : ℝ => f (x + s • EuclideanSpace.single i 1)
      Tendsto F atBot (𝓝 0) ∧ Tendsto F atTop (𝓝 0)) :
    ∫ x, g x = 0 := by
  let e : E n := EuclideanSpace.single i 1
  let μ : Measure (E n × ℝ) := volume.prod volume
  let T := fun z : E n × ℝ => (z.1 + z.2 • e, z.2)
  have ht : MeasurePreserving T μ μ := by
    have h : MeasurePreserving (fun z : ℝ × E n => (z.1, z.2 + z.1 • e))
        (volume.prod volume) (volume.prod volume) :=
      (MeasurePreserving.id volume).skew_product (g := fun t x => x + t • e)
        (by unfold Function.uncurry; fun_prop)
        (ae_of_all _ fun t => (measurePreserving_add_right volume (t • e)).map_eq)
    exact Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)
  let S := fun z : E n × ℝ => (z.1, z.2 + -(z.1 i))
  have hs : MeasurePreserving S μ μ :=
    (MeasurePreserving.id volume).skew_product (g := fun (x : E n) (t : ℝ) => t + -(x i))
      (by unfold Function.uncurry; fun_prop)
      (ae_of_all _ fun x => (measurePreserving_add_right volume (-(x i))).map_eq)
  let p := gaussianPDFReal 0 1
  let G := fun z : E n × ℝ => g z.1 * p z.2
  have hG : Integrable G μ := hg.mul_prod (integrable_gaussianPDFReal _ _)
  have hp := hs.comp ht
  have he : G ∘ (S ∘ T) = fun z : E n × ℝ => g (z.1 + z.2 • e) * p (-(z.1 i)) := by
    ext z
    simp [G, S, T, e]
  have hi := hp.integrable_comp_of_integrable hG
  have hmap := integral_map hp.measurable.aemeasurable
    (show AEStronglyMeasurable G (μ.map (S ∘ T)) by rw [hp.map_eq]; exact hG.1)
  rw [hp.map_eq] at hmap
  change (∫ z, G z ∂μ) = ∫ z, (G ∘ (S ∘ T)) z ∂μ at hmap
  rw [he] at hi hmap
  have hz : (∫ z, G z ∂μ) = 0 := by
    rw [hmap, integral_prod _ hi]
    apply integral_eq_zero_of_ae
    filter_upwards [hb, hi.prod_right_ae] with x hx hix
    simpa using integral_of_hasDerivAt_of_tendsto
      (fun t => (hd x t).mul_const (p (-(x i)))) hix
      (hx.1.mul_const _) (hx.2.mul_const _)
  unfold G μ p at hz
  rwa [integral_prod_mul, integral_gaussianPDFReal_eq_one _ one_ne_zero, mul_one] at hz

private lemma density_pos (x : E n) : 0 ≤ normalDensity x := by
  unfold normalDensity
  positivity

theorem gaussianByParts : Specs.byParts := by
  intro n i h hh hc
  let k := fun x : E n => coordD i h x - x i * h x
  have hi : Integrable k (stdGaussian (E n)) := hc.2.1.sub hc.1
  suffices hz : (∫ x, k x ∂stdGaussian (E n)) = 0 by
    unfold k at hz
    rw [integral_sub hc.2.1 hc.1, sub_eq_zero] at hz
    exact hz.symm
  have hm : Measurable (fun x : E n => ENNReal.ofReal (normalDensity x)) := by
    unfold normalDensity
    fun_prop
  have hf : ∀ᵐ x : E n ∂volume, ENNReal.ofReal (normalDensity x) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have law : stdGaussian (E n) = volume.withDensity (fun x : E n => ENNReal.ofReal (normalDensity x)) := stdGaussian_density n
  rw [law, integrable_withDensity_iff_integrable_smul' hm hf] at hi
  rw [law, integral_withDensity_eq_integral_toReal_smul hm hf]
  simp only [ENNReal.toReal_ofReal (density_pos _), smul_eq_mul] at hi ⊢
  refine line_zero i (fun x => normalDensity x * h x) _ hi ?_ hc.2.2
  intro x t
  let e : E n := EuclideanSpace.single i 1
  let y := fun s : ℝ => x + s • e
  have hy : HasDerivAt y e t := by
    simpa [y] using ((hasDerivAt_id' t).smul_const e).const_add x
  have hd := ((hy.norm_sq.neg.div_const 2).exp.const_mul
    ((2 * Real.pi) ^ (-(n : ℝ) / 2))).mul
      (((hh.differentiable one_ne_zero (y t)).hasFDerivAt).comp_hasDerivAt t hy)
  convert hd using 1
  · rfl
  simp only [k, coordD, normalDensity, Function.comp_apply, y, e,
    EuclideanSpace.inner_single_right, Pi.neg_apply, starRingEnd_apply, star_trivial, one_mul]
  ring

private lemma cd_one {h : E n → ℝ} (hh : ContDiff ℝ 2 h) (i : Fin n) :
    ContDiff ℝ 1 (coordD i h) :=
  (hh.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma cd_cont {h : E n → ℝ} (hh : ContDiff ℝ 1 h) (i : Fin n) :
    Continuous (coordD i h) :=
  ((hh.fderiv_right (m := 0) (by simp)).clm_apply contDiff_const).continuous

private lemma prod_coord {v h : E n → ℝ} (hv : ContDiff ℝ 1 v) (hh : ContDiff ℝ 1 h)
    (i : Fin n) : coordD i (fun x => v x * h x) =
      fun x => v x * coordD i h x + coordD i v x * h x := by
  ext x
  unfold coordD
  rw [fderiv_fun_mul (hv.differentiable one_ne_zero x) (hh.differentiable one_ne_zero x)]
  simp [mul_comm]

theorem gaussianGeneratorByParts : Specs.generator := by
  intro n v h hv hh hc
  let A := fun (i : Fin n) x => v x * coordD i (coordD i h) x
  let B := fun (i : Fin n) (x : E n) => x i * (v x * coordD i h x)
  let D := fun (i : Fin n) x => coordD i v x * coordD i h x
  have he : (fun x : E n => v x * ((∑ i, coordD i (coordD i h) x) -
      ∑ i, x i * coordD i h x)) = fun x => ∑ i, (A i x - B i x) := by
    ext x
    rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [he, integral_finsetSum _ (f := fun i x => A i x - B i x)
    (fun i _ => (hc i).2.1.sub (hc i).1.1),
    integral_finsetSum _ (f := D) (fun i _ => (hc i).2.2), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := gaussianByParts i _ (hv.mul (cd_one hh i)) (hc i).1
  rw [prod_coord hv (cd_one hh i), integral_add (hc i).2.1 (hc i).2.2] at hi
  unfold A B D
  rw [integral_sub (hc i).2.1 (hc i).1.1, hi]
  ring

private lemma exp_mul {f g : E n → ℝ} (hf : expGrowth f) (hg : expGrowth g) :
    expGrowth (fun x => f x * g x) := by
  obtain ⟨C,a,hC,ha,hf⟩ := hf
  obtain ⟨D,b,hD,hb,hg⟩ := hg
  refine ⟨C*D,a+b,by positivity,by positivity,fun x => ?_⟩
  rw [abs_mul, add_mul, Real.exp_add, mul_mul_mul_comm C D]
  exact mul_le_mul (hf x) (hg x) (abs_nonneg _) (by positivity)

private lemma growth_limit {h : E n → ℝ} (hg : expGrowth h)
    (y : ℝ → E n) {l : Filter ℝ} (hy : Tendsto (fun t => ‖y t‖) l atTop) :
    Tendsto (fun t => normalDensity (y t) * h (y t)) l (𝓝 0) := by
  obtain ⟨C,a,hC,ha,hg⟩ := hg
  let K := (2 * Real.pi) ^ (-(n : ℝ) / 2)
  have ht : Tendsto (fun t => -‖y t‖ ^ 2 / 2 + a * ‖y t‖) l atBot := by
    refine tendsto_atBot.2 fun b => ?_
    filter_upwards [hy.eventually (eventually_ge_atTop ((a+1)^2 - b))] with t ht
    nlinarith [sq_nonneg (‖y t‖ - (a+1)), sq_nonneg (a+1)]
  have hz : Tendsto (fun t => K * C * Real.exp (-‖y t‖ ^ 2 / 2 + a * ‖y t‖)) l (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (Real.tendsto_exp_atBot.comp ht).const_mul (K*C)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => norm_nonneg _) (fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (density_pos _), Real.exp_add,
    mul_mul_mul_comm K C]
  exact mul_le_mul_of_nonneg_left (hg _) (density_pos _)

theorem expGrowth_integrable_boundary : Specs.growthZero := by
  intro n h hh hg
  constructor
  · obtain ⟨C,a,hC,ha,hg⟩ := hg
    obtain ⟨b,hb,hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (E n))
    refine (hi.const_mul (C * Real.exp (a^2 / b))).mono' hh.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, mul_assoc, ← Real.exp_add]
    refine (hg x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC)
    rw [← sub_le_iff_le_add, le_div_iff₀ hb]
    nlinarith [sq_nonneg (a - b * ‖x‖), sq_nonneg a, sq_nonneg (b * ‖x‖)]
  intro i
  refine ae_of_all _ fun x => ?_
  let e : E n := EuclideanSpace.single i 1
  have ht (l : Filter ℝ) (hl : Tendsto abs l atTop) :
      Tendsto (fun t : ℝ => ‖x + t • e‖) l atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (b + ‖x‖))] with t ht
    have hp := norm_sub_le (x + t • e) x
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      show ‖e‖ = 1 by simp [e], mul_one] at hp
    linarith
  exact ⟨growth_limit hg _ (ht _ tendsto_abs_atBot_atTop),
    growth_limit hg _ (ht _ tendsto_abs_atTop_atTop)⟩

private lemma coord_growth (i : Fin n) : expGrowth (fun x : E n => x i) := by
  refine ⟨1,1,by norm_num,by norm_num,fun x => ?_⟩
  rw [one_mul, one_mul, ← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le x i).trans (by linarith [Real.add_one_le_exp ‖x‖])

theorem expGrowth_normalConditions : Specs.growthOne := by
  intro n h hh hg i
  exact ⟨(expGrowth_integrable_boundary _ (by have := hh.continuous; fun_prop)
    (exp_mul (coord_growth i) hg.1)).1,
    (expGrowth_integrable_boundary _ (cd_cont hh i) (hg.2 i)).1,
    (expGrowth_integrable_boundary h hh.continuous hg.1).2 i⟩

theorem expGrowth_generatorConditions : Specs.growthTwo := by
  intro n v h hv hh gv gh gh2 i
  have hi := cd_one hh i
  have hA := (expGrowth_integrable_boundary _ (hv.continuous.mul (cd_cont hi i))
    (exp_mul gv.1 (gh2 i i))).1
  have hD := (expGrowth_integrable_boundary _ ((cd_cont hv i).mul hi.continuous)
    (exp_mul (gv.2 i) (gh.2 i))).1
  have gp := exp_mul gv.1 (gh.2 i)
  refine ⟨⟨(expGrowth_integrable_boundary _
    ((show Continuous (fun x : E n => x i) by fun_prop).mul
      (hv.continuous.mul hi.continuous)) (exp_mul (coord_growth i) gp)).1, ?_,
    (expGrowth_integrable_boundary _ (hv.continuous.mul hi.continuous) gp).2 i⟩, hA, hD⟩
  rw [prod_coord hv hi]
  exact hA.add hD

theorem boundedDeriv_growth : Specs.boundedGrowth := by
  intro n h C hh hC hb
  have hl (x : E n) : |h x| ≤ |h 0| + C * ‖x‖ := by
    have hi := (convex_univ : Convex ℝ (Set.univ : Set (E n))).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hh.differentiable one_ne_zero y) (fun y _ => hb y)
      (Set.mem_univ 0) (Set.mem_univ x)
    rw [sub_zero, Real.norm_eq_abs] at hi
    linarith [abs_sub_abs_le_abs_sub (h x) (h 0)]
  refine ⟨hl, ⟨|h 0| + C, 1, by positivity, by norm_num, fun x => ?_⟩, fun i => ?_⟩
  · rw [one_mul, add_mul]
    apply (hl x).trans
    exact add_le_add (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖x‖]) hC)
  · refine ⟨C,0,hC,le_rfl,fun x => ?_⟩
    rw [zero_mul, Real.exp_zero, mul_one, ← Real.norm_eq_abs]
    exact ((fderiv ℝ h x).le_opNorm (EuclideanSpace.single i 1)).trans (by simpa using hb x)

theorem boundedSecondDeriv_growth : Specs.boundedSecond := by
  intro n h C hh hC hb i j
  refine ⟨C,0,hC,le_rfl,fun x => ?_⟩
  let e : Fin n → E n := fun k => EuclideanSpace.single k 1
  let L := fderiv ℝ (fderiv ℝ h) x
  have hd := ((hh.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have he : coordD i (coordD j h) x = L (e i) (e j) := by
    change fderiv ℝ (fun y => fderiv ℝ h y (e j)) x (e i) = _
    rw [(hd.clm_apply (hasFDerivAt_const (e j) x)).fderiv]
    simp [L]
  rw [he, zero_mul, Real.exp_zero, mul_one, ← Real.norm_eq_abs]
  have hn (k : Fin n) : ‖e k‖ = 1 := by simp [e]
  refine ((L (e i)).le_opNorm (e j)).trans ?_
  rw [hn, mul_one]
  exact (L.le_opNorm (e i)).trans (by rw [hn, mul_one]; exact hb x)

end JointAnalysis.AN08
