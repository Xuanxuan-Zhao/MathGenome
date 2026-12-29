import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEntropySupport
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D02_03
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C05_05
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTRelativeEntropy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Filter Set
open scoped ENNReal RealInnerProductSpace Topology
noncomputable section
namespace A056.OT
namespace SmoothSupport
variable {d : ℕ}
local notation "P" => Pp (E d) 2 (by norm_num)
local notation "M" => Measure (E d)
local notation "J" => Measure (E d × E d)

lemma entropyData (hd : 1 ≤ d) (ξ : P) (hf : entropy ξ.law ≠ ⊤) :
    entropy ξ.law ≠ ⊥ ∧ ∃ u : E d → ℝ, Measurable u ∧ (∀ x, 0 ≤ u x) ∧
    volume.withDensity (fun x => ENNReal.ofReal (u x)) = (ξ.law : M) ∧
    Admissible volume (fun x => ↑(u x * Real.log (u x))) ∧
    entropy ξ.law = integral volume (fun x => ↑(u x * Real.log (u x))) := by
  have ha : (ξ.law : M) ≪ volume := by
    by_contra hn
    exact hf (ite_eq_right hn)
  obtain ⟨hu,hp,he⟩ := OTEntropy.densityLaw ξ.law _ ha
  obtain ⟨hc,_,_,_,C,q,hq,h1,hb⟩ := boltzmannCriterion hd
  obtain ⟨hi,hn,eq⟩ := energyDensity hd hc hq h1 hb ξ hu.ennreal_ofReal.aemeasurable he
  simp only [ENNReal.toReal_ofReal (hp _)] at hi eq
  refine ⟨hn, _, hu,hp,he,⟨(hu.mul hu.log).coe_real_ereal,fun _ => EReal.coe_ne_bot _,?_⟩,eq⟩
  exact lt_of_le_of_lt (lintegral_mono fun x =>
    ENNReal.ofReal_le_ofReal (le_max_left _ _)) hi.lintegral_lt_top

lemma relative (hd : 1 ≤ d) (μ ξ : P) {ρ : E d → ℝ}
    (hr : Measurable ρ) (hp : ∀ x, 0 < ρ x)
    (he : volume.withDensity (fun x => ENNReal.ofReal (ρ x)) = (μ.law : M))
    (hf : entropy ξ.law ≠ ⊤) (hi : Integrable (Real.log ∘ ρ) (ξ.law : M)) :
    relativeEntropy ξ.law μ.law = entropy ξ.law -
      ↑(∫ x, Real.log (ρ x) ∂(ξ.law : M)) := by
  obtain ⟨_,u,hu,hn,hξ,ha,eq⟩ := entropyData hd ξ hf
  let v := fun x => u x / ρ x
  have hv : Measurable v := hu.div hr
  have hvp : ∀ x, 0 ≤ v x := fun x => div_nonneg (hn x) (hp x).le
  have hvξ : (μ.law : M).withDensity (fun x => ENNReal.ofReal (v x)) = ξ.law := by
    rw [← he, ← withDensity_mul _ hr.ennreal_ofReal hv.ennreal_ofReal, ← hξ]
    congr 1
    funext x
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (hp x).le, v, mul_div_cancel₀ _ (hp x).ne']
  have hi' : Integrable (fun x => u x * Real.log (ρ x)) volume := by
    rw [← hξ, integrable_withDensity_iff hu.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hn _), mul_comm] using hi
  have hb : Admissible volume (fun x => ↑(-(u x * Real.log (ρ x)))) :=
    ⟨(hu.mul hr.log).neg.coe_real_ereal, fun _ => EReal.coe_ne_bot _, hi'.neg.neg.lintegral_lt_top⟩
  have add := (A056.OT.integral_add ha hb).2
  rw [integral_real (f := fun x => -(u x * Real.log (ρ x))) hi'.neg, integral_neg, EReal.coe_neg] at add
  rw [relativeEntropy_density _ _ hv.aemeasurable (Eventually.of_forall hvp) hvξ,
    eq, density_real_integral hu.ennreal_ofReal.aemeasurable hξ]
  simp only [ENNReal.toReal_ofReal (hn _), sub_eq_add_neg]
  rw [← add, density_integral hr.ennreal_ofReal.aemeasurable he]
  have alg (x : E d) : ρ x * (v x * Real.log (v x)) =
      u x * Real.log (u x) + -(u x * Real.log (ρ x)) := by
    rw [← mul_assoc, show ρ x * v x = u x from mul_div_cancel₀ _ (hp x).ne']
    by_cases h : u x = 0
    · simp [h]
    simp only [v, Real.log_div h (hp x).ne']
    ring
  unfold integral
  simp only [← EReal.coe_add, ← EReal.coe_neg, EReal.real_coe_toENNReal,
    ← ENNReal.ofReal_mul (hp _).le, mul_neg, alg]

lemma along {h : E d → ℝ} (hh : Differentiable ℝ h) (z : E d × E d) (s : ℝ) :
    HasDerivAt (fun t => h (interpolatePoint t z))
      ⟪gradient h (interpolatePoint s z), z.2 - z.1⟫ s := by
  have hl : HasDerivAt (fun t => interpolatePoint t z) (z.2 - z.1) s := by
    simpa [interpolatePoint, sub_eq_add_neg, add_comm] using!
      (((hasDerivAt_id' s).const_sub (1 : ℝ)).smul_const z.1).add
        ((hasDerivAt_id' s).smul_const z.2)
  exact (hh _).hasGradientAt.hasFDerivAt.comp_hasDerivAt s hl

lemma bound {h : E d → ℝ} (hh : Differentiable ℝ h) {C : ℝ}
    (hc : 0 ≤ C) (hg : ∀ x, ‖gradient h x‖ ≤ C * (1 + ‖x‖))
    (t : ℝ) (ht : 0 < t) (ht' : t ≤ 1) (z : E d × E d) :
    |(h (interpolatePoint t z) - h z.1) / t| ≤
      C * (1 + ‖z.1‖ + ‖z.2‖) * ‖z.2 - z.1‖ := by
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope (fun t => h (interpolatePoint t z))
    (fun t => ⟪gradient h (interpolatePoint t z), z.2 - z.1⟫) ht
    (fun x _ => (along hh z x).continuousAt.continuousWithinAt) (fun x _ => along hh z x)
  rw [show interpolatePoint 0 z = z.1 by simp [interpolatePoint], sub_zero] at eq
  rw [← eq]
  apply (abs_real_inner_le_norm _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (hg _).trans
  apply mul_le_mul_of_nonneg_left _ hc
  rw [add_assoc]
  apply add_le_add_right
  have h1 := hs.2.le.trans ht'
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr h1), Real.norm_of_nonneg hs.1.le]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hs.1.le))
    (mul_le_of_le_one_left (norm_nonneg _) h1)

lemma square (μ : P) : Integrable (fun x => ‖x‖ ^ 2) (μ.law : M) := by
  simpa only [Real.rpow_two] using (euclideanMomentIff (p := 2) (by norm_num) μ.law).mp μ.2

lemma majorant {μ ν : P} {π : ProbabilityMeasure (E d × E d)}
    (hp : IsPowerOptimal μ ν π) (C : ℝ) :
    Integrable (fun z => C * (1 + ‖z.1‖ + ‖z.2‖) * ‖z.2 - z.1‖) (π : J) := by
  have hx := square μ
  have hy := square ν
  rw [← hp.1.1, ProbabilityMeasure.toMeasure_map] at hx
  rw [← hp.1.2, ProbabilityMeasure.toMeasure_map] at hy
  have a : MemLp (fun z => ‖z.1‖) 2 (π : J) :=
    (memLp_two_iff_integrable_sq continuous_fst.norm.aestronglyMeasurable).mpr
      (hx.comp_measurable measurable_fst)
  have b : MemLp (fun z => ‖z.2‖) 2 (π : J) :=
    (memLp_two_iff_integrable_sq continuous_snd.norm.aestronglyMeasurable).mpr
      (hy.comp_measurable measurable_snd)
  have c : MemLp (fun z => ‖z.2 - z.1‖) 2 (π : J) := by
    apply (memLp_two_iff_integrable_sq (continuous_snd.sub continuous_fst).norm.aestronglyMeasurable).mpr
    simpa only [Real.rpow_two, Pi.sub_apply, norm_sub_rev] using
      euclideanCouplingMoment (p := 2) (by norm_num) μ.2 ν.2 hp.1
  exact ((((memLp_const (1 : ℝ)).add a).add b).const_mul C).integrable_mul c

lemma quad {h : E d → ℝ} (hh : Differentiable ℝ h) {C : ℝ}
    (hc : 0 ≤ C) (hg : ∀ x, ‖gradient h x‖ ≤ C * (1 + ‖x‖)) :
    ∃ B : ℝ, ∀ x, |h x| ≤ B * (1 + ‖x‖ ^ 2) := by
  refine ⟨|h 0| + 2 * C, fun x => ?_⟩
  have hx := bound hh hc hg 1 zero_lt_one le_rfl (0,x)
  simp [interpolatePoint] at hx
  have he : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  have ht := abs_add_le (h x - h 0) (h 0)
  rw [sub_add_cancel] at ht
  nlinarith [mul_le_mul_of_nonneg_left he hc, mul_nonneg (abs_nonneg (h 0)) (sq_nonneg ‖x‖)]

lemma interpContinuous (t : ℝ) : Continuous (fun z : E d × E d => interpolatePoint t z) :=
  by unfold interpolatePoint; fun_prop

lemma rightLimit {h : E d → ℝ} (hh : Differentiable ℝ h) {π : ProbabilityMeasure (E d × E d)}
    {b : E d × E d → ℝ} (hi : Integrable b (π : J))
    (hb : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ z, |(h (interpolatePoint t z) - h z.1) / t| ≤ b z) :
    let D := fun z : E d × E d => ⟪gradient h z.1, z.2 - z.1⟫
    Integrable D (π : J) ∧
    Tendsto (fun t => ∫ z, (h (interpolatePoint t z) - h z.1) / t ∂(π : J))
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ z, D z ∂(π : J))) := by
  intro D
  let F := fun t (z : E d × E d) => (h (interpolatePoint t z) - h z.1) / t
  have hm (t : ℝ) : AEStronglyMeasurable (F t) (π : J) :=
    (((hh.continuous.comp (interpContinuous t)).sub
      (hh.continuous.comp continuous_fst)).div_const t).aestronglyMeasurable
  have hl (z : E d × E d) : Tendsto (fun t => F t z) (𝓝[>] (0 : ℝ)) (𝓝 (D z)) := by
    simpa only [F,D,zero_add,show interpolatePoint 0 z = z.1 by simp [interpolatePoint],
      smul_eq_mul,div_eq_inv_mul] using (along hh z 0).tendsto_slope_zero_right
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ z, ‖F t z‖ ≤ b z := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
      with t ht ht' z
    rw [Real.norm_eq_abs]
    exact hb t ht (le_of_lt ht') z
  exact ⟨hi.mono' (aestronglyMeasurable_of_tendsto_ae _ hm (Eventually.of_forall hl))
    (Eventually.of_forall fun z => le_of_tendsto (hl z).norm (he.mono fun _ h => h z)),
    tendsto_integral_filter_of_dominated_convergence b (Eventually.of_forall hm)
      (he.mono fun _ h => Eventually.of_forall h) hi (Eventually.of_forall hl)⟩

lemma chord (hd : 1 ≤ d) {μ ν : P} (hμ : entropy μ.law ≠ ⊤) (hν : entropy ν.law ≠ ⊤)
    {γ : unitInterval → P} (hg : IsWpGeodesicFrom μ ν γ) (t : unitInterval) :
    entropy (γ t).law ≤ ↑((1 - (t : ℝ)) * (entropy μ.law).toReal +
      (t : ℝ) * (entropy ν.law).toReal) := by
  have a := EReal.coe_toReal hμ (entropyData hd μ hμ).1
  have b := EReal.coe_toReal hν (entropyData hd ν hν).1
  rcases t.property.1.eq_or_lt with ht|ht
  · rw [show t = 0 from Subtype.ext ht.symm,hg.1]
    simp [a]
  rcases t.property.2.eq_or_lt with ht'|ht'
  · rw [show t = 1 from Subtype.ext ht',hg.2.1]
    simp [b]
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul, a, b]
  simpa only [zero_div, zero_mul, EReal.coe_zero, sub_zero] using
    (entropyDisplacement hd μ ν γ hμ hν hg).2.2.2 t ht ht'

end SmoothSupport
open SmoothSupport

theorem entropySupport : Spec.entropySupport := by
  intro d hd μ ν ρ C π hμ hν he hp hr hg ho h D
  have hh : Differentiable ℝ h := (hr.log (fun x => (hp x).ne')).differentiable one_ne_zero
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hg 0)
  have hq := quad hh hc hg
  have hi (ξ : Pp (E d) 2 (by norm_num)) : Integrable h (ξ.law : Measure (E d)) := by
    obtain ⟨B,hB⟩ := hq
    exact (((integrable_const (1 : ℝ)).add (square ξ)).const_mul B).mono'
      hh.continuous.aestronglyMeasurable (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]; exact hB x)
  obtain ⟨γ,hγ,geo⟩ := euclideanDisplacement μ ν π ho
  have upper := chord hd hμ hν geo
  have fin (t : unitInterval) := (lt_of_le_of_lt (upper t) (EReal.coe_lt_top _)).ne
  have rel (t : unitInterval) :=
    relative hd μ (γ t) hr.continuous.measurable hp he (fin t) (hi (γ t))
  have dom := bound hh hc hg
  have maj := majorant ho C
  obtain ⟨hint,lim⟩ := rightLimit hh maj dom
  refine ⟨hq, ?_, ⟨C,maj,dom⟩, hint, ?_⟩
  · intro t
    dsimp only
    rw [← hγ t]
    exact ⟨hi _,relativeEntropy_nonneg _ _,rel t⟩
  have a := EReal.coe_toReal hμ (entropyData hd μ hμ).1
  have b := EReal.coe_toReal hν (entropyData hd ν hν).1
  have base : (∫ x, h x ∂(μ.law : Measure (E d))) = (entropy μ.law).toReal := by
    have e := relative hd μ μ hr.continuous.measurable hp he hμ (hi μ)
    rw [relativeEntropy_self, ← a, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_eq_coe_iff] at e
    exact (sub_eq_zero.mp e.symm).symm
  rw [← b, ← a, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  let s : unitInterval := ⟨t,le_of_lt ht,le_of_lt ht'⟩
  have et := EReal.coe_toReal (fin s) (entropyData hd (γ s) (fin s)).1
  have low := relativeEntropy_nonneg (γ s).law μ.law
  rw [rel s, ← et, ← EReal.coe_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff] at low
  have high := upper s
  rw [← et, EReal.coe_le_coe_iff] at high
  have step : (∫ x, h x ∂((γ s).law : Measure (E d))) ≤
      (1 - t) * (entropy μ.law).toReal + t * (entropy ν.law).toReal :=
    (sub_nonneg.mp low).trans high
  have m := (interpContinuous (d := d) t).measurable
  have htint := hi (γ s)
  have hx := hi μ
  rw [hγ s, interpolationLaw, ProbabilityMeasure.toMeasure_map] at htint step
  rw [← ho.1.1, ProbabilityMeasure.toMeasure_map] at hx base
  rw [MeasureTheory.integral_map m.aemeasurable hh.continuous.aestronglyMeasurable] at step
  rw [MeasureTheory.integral_map measurable_fst.aemeasurable hh.continuous.aestronglyMeasurable] at base
  have hu : Integrable (fun z => h (interpolatePoint t z)) (π : Measure (E d × E d)) :=
    htint.comp_measurable m
  have hv : Integrable (fun z => h z.1) (π : Measure (E d × E d)) :=
    hx.comp_measurable measurable_fst
  rw [integral_div, MeasureTheory.integral_sub hu hv, div_le_iff₀ (show 0 < t from ht), base, ho.1.1]
  linarith only [step]

end A056.OT
