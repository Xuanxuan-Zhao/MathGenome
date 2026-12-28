import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.Quartic
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.PrimitiveSpace
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith

noncomputable section
open MeasureTheory Filter Set
open scoped unitInterval RealInnerProductSpace Topology

namespace FourVolumeAnalysis.AN17.Quartic
open PrimitiveSpace

private theorem intC (f : C(I, ℝ)) : Integrable f :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private def avg : C(I, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ x, f x
      map_add' := fun f g => integral_add (intC f) (intC g)
      map_smul' := fun c f => integral_smul c f } 1 (by
        intro f
        simpa using (norm_integral_le_of_norm_le_const
          (μ := volume) (f := fun x => f x)
          (Eventually.of_forall (ContinuousMap.norm_coe_le_norm f))))

private theorem J_eq :
    J = fun u => ‖u‖ ^ 2 / 2 - avg (primitiveCLM u ^ 4) / 4 := by
  funext u
  change _ = _ - (∫ t, (primitiveCLM u ^ 4) t) / 4
  simp only [ContinuousMap.pow_apply]
  rfl

theorem regularity : Specs.regularity := by
  rw [Specs.regularity, J_eq]
  exact ((contDiff_norm_sq ℝ).div_const _).sub
    ((avg.contDiff.comp (primitiveCLM.contDiff.pow 4)).div_const _)

theorem inner_eq (u h : X) : ⟪u, h⟫ = ∫ t, u.val t * h.val t := by
  change ⟪u.val, h.val⟫ = _
  rw [L2.inner_def]
  simp [RCLike.inner_apply, mul_comm]

theorem derivative : Specs.derivative := by
  intro u h
  rw [J_eq]
  simp only [div_eq_mul_inv]
  have hn := (hasStrictFDerivAt_norm_sq u).hasFDerivAt.mul_const (2 : ℝ)⁻¹
  have hp := (avg.hasFDerivAt.comp u (primitiveCLM.hasFDerivAt.pow 4)).mul_const (4 : ℝ)⁻¹
  erw [(hn.sub hp).fderiv]
  simp only [sub_apply, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_eq, smul_eq_mul,
    two_smul, Nat.reduceSub]
  have he : avg ((4 • primitiveCLM u ^ 3) * primitiveCLM h) =
      4 * ∫ t, primitive u t ^ 3 * primitive h t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply,
      nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]
    rfl
  rw [he]
  ring

local instance : Measure.IsOpenPosMeasure (volume : Measure I) where
  open_pos U ho hu := by
    obtain ⟨a,b,hab,hs⟩ := ho.exists_Ioo_subset hu
    apply ne_of_gt
    refine lt_of_lt_of_le ?_ (measure_mono hs)
    rw [unitInterval.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

theorem exists_ne_zero : ∃ u : X, u ≠ 0 := by
  let m := ∫ x : I, (x : ℝ)
  let f := fun x : I => (x : ℝ) - m
  have hc : Continuous f := continuous_subtype_val.sub continuous_const
  have hf : MemLp f 2 volume :=
    hc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hm : hf.toLp f ∈ meanZero := by
    rw [mem_meanZero, integral_congr_ae hf.coeFn_toLp]
    unfold f
    rw [integral_sub (continuous_subtype_val.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)]
    simp [m]
  refine ⟨⟨_, hm⟩, fun h => ?_⟩
  have hv : hf.toLp f = 0 := congrArg Subtype.val h
  have ha := hf.coeFn_toLp
  rw [hv] at ha
  have he := Measure.eq_of_ae_eq (ha.symm.trans (Lp.coeFn_zero ℝ 2 volume)) hc continuous_zero
  have hz := congrFun he 0
  have ho := congrFun he 1
  simp [f] at hz ho
  linarith

theorem quartic_pos {u : X} (hu : u ≠ 0) : 0 < ∫ t, primitive u t ^ 4 := by
  have hex : ∃ t, primitive u t ≠ 0 := by
    by_contra! h
    apply hu
    apply primitive_injective
    funext t
    rw [h]
    exact (congrArg (fun g : C(I, ℝ) => g t) (map_zero primitiveCLM)).symm
  obtain ⟨t, ht⟩ := hex
  have hc := (continuous_primitive u).pow 4
  exact integral_pos_of_integrable_nonneg_nonzero hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun x => by change 0 ≤ primitive u x ^ 4; positivity) (pow_ne_zero 4 ht)

theorem J_smul (u : X) (t : ℝ) :
    J (t • u) = t ^ 2 * ‖u‖ ^ 2 / 2 - t ^ 4 * (∫ x, primitive u x ^ 4) / 4 := by
  have hs : ∀ x, primitive (t • u) x = t * primitive u x :=
    fun x => congrArg (fun g : C(I, ℝ) => g x) (map_smul primitiveCLM t u)
  simp only [J, norm_smul, Real.norm_eq_abs, hs, mul_pow, sq_abs, integral_const_mul]

theorem ray_limit {u : X} (hu : u ≠ 0) :
    Tendsto (fun t : ℝ => J (t • u)) atTop atBot := by
  have h : Tendsto (fun t : ℝ => t ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hh := tendsto_atTop_add_const_right _ (-(‖u‖ ^ 2 / 2))
    (h.atTop_mul_const (div_pos (quartic_pos hu) (show (0:ℝ) < 4 by norm_num)))
  refine (tendsto_neg_atTop_atBot.comp (h.atTop_mul_atTop₀ hh)).congr ?_
  intro t
  simp only [Function.comp_apply, J_smul]
  ring

theorem sphere (u : X) (hu : ‖u‖ = 1) : 1 / 4 ≤ J u := by
  have h : (∫ t, primitive u t ^ 4) ≤ 1 := by
    have hb : ∀ t, primitive u t ^ 4 ≤ 1 := by
      intro t
      have ha : |primitive u t| ≤ 1 :=
        (point_bound u t).trans (by rw [hu, one_mul]; exact Real.sqrt_le_one.mpr t.property.2)
      simpa [← abs_pow, abs_of_nonneg (show 0 ≤ primitive u t ^ 4 by positivity)] using pow_le_pow_left₀ (abs_nonneg _) ha 4
    have hi := ((continuous_primitive u).pow 4).integrable_of_hasCompactSupport
      (μ := volume) (HasCompactSupport.of_compactSpace _)
    simpa using integral_mono hi (integrable_const 1) hb
  rw [J, hu]
  linarith

theorem geometry : Specs.geometry := by
  refine ⟨?_, sphere, ?_⟩
  · simpa using J_smul (0 : X) 0
  obtain ⟨u, hu⟩ := exists_ne_zero
  refine ⟨u, hu, ?_⟩
  have hn : Tendsto (fun t : ℝ => t * ‖u‖) atTop atTop :=
    tendsto_id.atTop_mul_const (norm_pos_iff.mpr hu)
  obtain ⟨t, ht, hn', hj⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hn.eventually (eventually_gt_atTop 1)).and
      ((ray_limit hu).eventually (eventually_lt_atBot (1 / 4))))).exists
  exact ⟨t, ht, by rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht], hj⟩

end FourVolumeAnalysis.AN17.Quartic
