import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTGaussianTranslations
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGibbsEntropy
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTPowerOptimum
import Mathlib.MeasureTheory.Function.L2Space
import Batteries.Tactic.OpenPrivate

open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace A056.OT

open private gibbsDensity entropyRatio from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGibbsEntropy
open private transfer from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianEntropy
variable {d : ℕ}

private theorem projectInt {γ : ProbabilityMeasure (E d)} (h : HasFiniteMoment 2 γ)
    (a : E d) : Integrable (fun x => ⟪x,a⟫) (γ : Measure (E d)) := by
  have h1 := (euclideanMomentIff (p := 1) le_rfl γ).mp (lowerMoment le_rfl (by norm_num) h)
  simp only [Real.rpow_one] at h1
  have hi : Integrable (fun x => x) (γ : Measure (E d)) :=
    (integrable_norm_iff (by fun_prop)).mp h1
  exact hi.inner_const a

private theorem shiftMoment {γ : ProbabilityMeasure (E d)} (h : HasFiniteMoment 2 γ)
    (a : E d) : HasFiniteMoment 2 (γ.map (fun x => x + a)) := by
  refine ⟨a, ?_⟩
  rw [ProbabilityMeasure.toMeasure_map, integrable_map_measure (by fun_prop) (by fun_prop)]
  simpa [Function.comp_def, dist_eq_norm, norm_neg] using
    (euclideanMomentIff (by norm_num) γ).mp h

private theorem densityMap {γ : ProbabilityMeasure (E d)} {g r : E d → ℝ}
    (hg : (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (g x)) =
      (γ : Measure (E d))) {T : E d → E d} (ht : Measurable T)
    (he : (euclideanVolume d).map T = euclideanVolume d) (hr : Measurable r)
    (h : ∀ x, r (T x) = g x) :
    (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (r x)) =
      (γ : Measure (E d)).map T := by
  ext s hs
  rw [← hg, Measure.map_apply ht hs, withDensity_apply _ hs,
    withDensity_apply _ (ht hs)]
  conv => lhs; rw [← he, setLIntegral_map hs hr.ennreal_ofReal ht]
  simp only [h]

private theorem shiftMean {γ : ProbabilityMeasure (E d)} (h : HasFiniteMoment 2 γ)
    (a : E d) :
    (∫ x, ⟪x,a⟫ ∂(γ.map (fun x => x + a) : Measure (E d))) =
      (∫ x, ⟪x,a⟫ ∂(γ : Measure (E d))) + ‖a‖ ^ 2 := by
  rw [ProbabilityMeasure.toMeasure_map, MeasureTheory.integral_map (by fun_prop) (by fun_prop)]
  simp only [inner_add_left, real_inner_self_eq_norm_sq]
  rw [MeasureTheory.integral_add (projectInt h a) (integrable_const _)]
  simp

private theorem costLower (μ γ : ProbabilityMeasure (E d)) (a : E d)
    (hm : HasFiniteMoment 2 μ) (hg : HasFiniteMoment 2 γ)
    (he : μ = γ.map (fun x => x + a))
    (π : ProbabilityMeasure (E d × E d)) (hp : π ∈ couplings μ γ) :
    ‖a‖ ^ 2 ≤ ∫ z, dist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (E d × E d)) := by
  obtain ⟨hx,hy⟩ := mem_couplings_iff.mp hp
  have ix := projectInt hm a
  have iy := projectInt hg a
  have e := shiftMean hg a
  rw [← he, ← hx, ← hy, MeasureTheory.integral_map measurable_fst.aemeasurable
    (by fun_prop), MeasureTheory.integral_map measurable_snd.aemeasurable (by fun_prop)] at e
  rw [← hx] at ix
  rw [← hy] at iy
  have i := (ix.comp_measurable measurable_fst).sub (iy.comp_measurable measurable_snd)
  have b := integral_mono ((i.const_mul 2).sub (integrable_const (‖a‖ ^ 2)))
    (couplingMoment (by norm_num) hm hg hp) (by
      intro z
      change 2 * (⟪z.1,a⟫ - ⟪z.2,a⟫) - ‖a‖ ^ 2 ≤ dist z.1 z.2 ^ (2 : ℝ)
      rw [Real.rpow_two, dist_eq_norm, ← inner_sub_left]
      linarith [norm_sub_sq_real (z.1 - z.2) a, sq_nonneg ‖z.1 - z.2 - a‖])
  simp only [Pi.sub_apply, Function.comp_apply] at b
  erw [integral_sub (i.const_mul 2) (integrable_const _), integral_const_mul,
    integral_sub (ix.comp_measurable measurable_fst) (iy.comp_measurable measurable_snd),
    integral_const, probReal_univ, one_smul] at b
  try simp only [Function.comp_def] at b
  linarith

private theorem shiftWp (μ γ : ProbabilityMeasure (E d)) (a : E d)
    (hm : HasFiniteMoment 2 μ) (hg : HasFiniteMoment 2 γ)
    (he : μ = γ.map (fun x => x + a)) :
    Wp (p := 2) (hp := by norm_num) ⟨μ,hm⟩ ⟨γ,hg⟩ ^ 2 = ‖a‖ ^ 2 := by
  let m : Pp (E d) 2 (by norm_num) := ⟨μ,hm⟩
  let n : Pp (E d) 2 (by norm_num) := ⟨γ,hg⟩
  change Wp (hp := by norm_num) m n ^ 2 = _
  apply EReal.coe_injective
  rw [← Real.rpow_two, wp_rpow]
  change kantorovich (powerCost 2) μ γ = _
  apply le_antisymm
  · let T := fun x : E d => (x + a, x)
    have ht : Measurable T := by unfold T; fun_prop
    have hp : γ.map T ∈ couplings μ γ := by
      apply mem_couplings_iff.mpr
      rw [he, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map measurable_fst ht, Measure.map_map measurable_snd ht]
      exact ⟨rfl, Measure.map_id⟩
    refine (iInf₂_le (γ.map T) hp).trans ?_
    rw [planCost_power (μ := m) (ν := n) hp, ProbabilityMeasure.toMeasure_map,
      MeasureTheory.integral_map ht.aemeasurable (by fun_prop)]
    simp [T, dist_eq_norm]
  · refine le_iInf₂ fun π hp => ?_
    rw [planCost_power (μ := m) (ν := n) hp]
    exact EReal.coe_le_coe_iff.mpr (costLower μ γ a hm hg he π hp)

private theorem shiftEntropy (γ : ProbabilityMeasure (E d)) (hg : HasFiniteMoment 2 γ)
    (K : ℝ) (a : E d) (g : E d → ℝ) (c : ℝ)
    (gm : Measurable g) (gp : ∀ x, 0 < g x)
    (ge : (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (g x)) =
      (γ : Measure (E d)))
    (gl : ∀ x, Real.log (g x) = -(K / 2 * ‖x‖ ^ 2) - c) :
    relativeEntropy (γ.map (fun x => x + a)) γ = ((K * ‖a‖ ^ 2 / 2 : ℝ) : EReal) := by
  have gn : ∀ x, g (-x) = g x := by
    intro x
    apply Real.log_injOn_pos (gp _) (gp _)
    simp only [gl, norm_neg]
  have symm : (γ : Measure (E d)).map Neg.neg = (γ : Measure (E d)) :=
    (densityMap ge measurable_neg (Measure.map_neg_eq_self _) gm gn).symm.trans ge
  have zero : (∫ x, ⟪x,a⟫ ∂(γ : Measure (E d))) = 0 := by
    have eq := MeasureTheory.integral_map (μ := (γ : Measure (E d)))
      measurable_neg.aemeasurable (f := fun x => ⟪x,a⟫) (by fun_prop)
    rw [symm] at eq
    simp only [inner_neg_left, integral_neg] at eq
    linarith
  let μ := γ.map (fun x => x + a)
  let r := fun x => g (x - a)
  have rm : Measurable r := gm.comp (by fun_prop : Measurable (fun x : E d => x - a))
  have rp : ∀ x, 0 ≤ r x := fun x => (gp _).le
  have re : (euclideanVolume d).withDensity (fun x => ENNReal.ofReal (r x)) =
      (μ : Measure (E d)) := by
    unfold μ
    rw [ProbabilityMeasure.toMeasure_map]
    exact densityMap ge (by fun_prop) (map_add_right_eq_self _ a) rm (by simp [r])
  let f := fun x : E d => K * ⟪x,a⟫ - K * ‖a‖ ^ 2 / 2
  have fe : ∀ x, Real.log (r x / g x) = f x := by
    intro x
    unfold r f
    rw [Real.log_div (gp _).ne' (gp _).ne', gl, gl, norm_sub_sq_real]
    ring
  have fm : Measurable f := by unfold f; fun_prop
  have hi := projectInt (shiftMoment hg a) a
  have fi : Integrable f (μ : Measure (E d)) :=
    (hi.const_mul K).sub (integrable_const _)
  have fa : Admissible (μ : Measure (E d)) (fun x => ↑(f x)) :=
    ⟨fm.coe_real_ereal, fun _ => EReal.coe_ne_bot _, fi.neg.lintegral_lt_top⟩
  rw [entropyRatio μ γ gm gp ge rm rp re]
  simp only [fe]
  rw [(transfer rm rp re fm fa).2, integral_real fi]
  apply congrArg Real.toEReal
  unfold f μ
  rw [integral_sub (hi.const_mul K) (integrable_const _), integral_const_mul,
    shiftMean hg a, zero, integral_const, probReal_univ, one_smul]
  ring

theorem gaussianTranslations : Spec.gaussianTranslations := by
  intro d hd K hk a V
  have hv : Continuous V := by unfold V; fun_prop
  have hc : ConvexOn ℝ Set.univ (fun x => V x - K / 2 * ‖x‖ ^ 2) := by
    simp only [V, sub_self]
    exact convexOn_const _ (convex_univ)
  obtain ⟨_,h₀,hf,hg,_⟩ := confinement hd hk hv hc
  obtain ⟨g,gm,gp,ge,gl⟩ := gibbsDensity hv h₀ hf
  exact ⟨h₀,hf,shiftMoment hg a,hg,shiftWp _ _ a (shiftMoment hg a) hg rfl,
    shiftEntropy _ hg K a g _ gm gp ge gl⟩

end A056.OT
