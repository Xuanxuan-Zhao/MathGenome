import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.D02_INDUCED_DRIFT
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D02_SECOND_AVERAGE
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Operator.Prod

noncomputable section
namespace JointExpansions.AN15.Averaging.Planar
open Real Set Filter Topology JointExpansions.AN15.ODE Second

private abbrev V := ℝ × ℝ
private abbrev pr := ContinuousLinearMap.fst ℝ ℝ ℝ
private def A : V →L[ℝ] V := pr.smulRight ((0,1) : V)
private def df (t : ℝ) (z : V) := (sin t * cos z.1) • A

private lemma derivF (t : ℝ) (z : V) : HasFDerivAt (forcing t) (df t z) z := by
  have h := (hasFDerivAt_const (𝕜 := ℝ) (cos t) z).prodMk
    ((pr.hasFDerivAt (x := z)).sin.const_mul (sin t))
  convert h using 1 <;> try rfl
  ext <;> simp [df,A,pr]

private lemma periodic (a : V) : Function.Periodic (fun t => forcing t a) (2*π) := by
  intro t
  simp [forcing]

private lemma twiceF : Twice (2*π) 1 forcing df := by
  have ha : ‖A‖ = 1 := by
    simp [A, ContinuousLinearMap.norm_smulRight_apply,pr,Prod.norm_def]
  refine ⟨⟨⟨?_, fun x _ => periodic x⟩, ?_, fun t x _ => derivF t x, ?_, ?_⟩,
    fun t x => (sin t • (-sin x.1 • pr)).smulRight A, ?_, ?_, ?_⟩
  · unfold Joint forcing
    fun_prop
  · unfold Joint df
    fun_prop
  · intro t x
    simp only [forcing,Prod.norm_def,Real.norm_eq_abs,abs_mul]
    exact max_le (abs_cos_le_one _) ((mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _))
  · intro t x
    simp only [df,norm_smul,ha,mul_one,Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_cos_le_one _)
  · unfold Joint
    have eq (s r : ℝ) : (s • (r • pr)).smulRight A = (s * r) • pr.smulRight A := by
      ext x <;> simp [ContinuousLinearMap.smulRight_apply, smul_smul, mul_assoc]
    simp_rw [eq]
    fun_prop
  · intro t x _
    exact ((pr.hasFDerivAt (x := x)).cos.const_mul (sin t)).smul_const A
  · intro t x
    simp only [ContinuousLinearMap.norm_smulRight_apply,norm_smul,ha,mul_one,pr,
      ContinuousLinearMap.norm_fst,norm_neg,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sin_le_one _)

private lemma twiceG : Twice (2*π) 1 (fun _ (_ : V) => (0 : V)) (fun _ _ => 0) := by
  refine ⟨⟨⟨continuous_const, fun _ _ _ => rfl⟩, continuous_const, fun t x _ => ?_, by simp, by simp⟩,
    fun _ _ => 0, continuous_const, fun t x _ => ?_, ?_⟩
  · exact hasFDerivAt_const _ _
  · exact hasFDerivAt_const _ _
  · intro t x
    exact (norm_zero (E := V →L[ℝ] V →L[ℝ] V)).le.trans zero_le_one

private lemma pairInt (f g : ℝ → ℝ) (b : ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ t in (0:ℝ)..b, (f t,g t)) = (∫ t in (0:ℝ)..b, f t, ∫ t in (0:ℝ)..b, g t) := by
  unfold intervalIntegral
  have h := hf.intervalIntegrable 0 b (μ := MeasureTheory.volume)
  have k := hg.intervalIntegrable 0 b (μ := MeasureTheory.volume)
  rw [integral_pair h.1 k.1, integral_pair h.2 k.2]
  rfl

private lemma zeroMean (a : V) : mean (2*π) forcing a = 0 := by
  unfold mean forcing
  rw [pairInt _ _ _ (by fun_prop) (by fun_prop), integral_cos,
    intervalIntegral.integral_mul_const, integral_sin]
  simp

private lemma center : centered (2*π) forcing = u := by
  have hp : primitive (2*π) forcing = fun t a => (sin t, (1 - cos t) * sin a.1) := by
    funext t a
    unfold primitive
    simp only [zeroMean,sub_zero,forcing]
    rw [pairInt _ _ _ (by fun_prop) (by fun_prop), integral_cos,
      intervalIntegral.integral_mul_const, integral_sin]
    simp
  funext t a
  unfold centered mean
  rw [hp]
  dsimp
  rw [pairInt _ _ _ (by fun_prop) (by fun_prop), integral_sin,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      (by exact continuous_const.intervalIntegrable ..) (by exact continuous_cos.intervalIntegrable ..),
    integral_cos, intervalIntegral.integral_const]
  ext <;> simp [u,smul_eq_mul]
  field_simp
  ring

private lemma avg (a : V) :
    mean (2*π) (fun t p => df t p (u t p)) a = (0, cos a.1 / 2) := by
  have h : (fun t => df t a (u t a)) = fun t => ((0 : ℝ), sin t ^ 2 * cos a.1) := by
    funext t
    ext <;> simp [df,A,pr,u]
    ring
  unfold mean
  rw [h, pairInt _ _ _ (by fun_prop) (by fun_prop), intervalIntegral.integral_mul_const,
    integral_sin_sq]
  ext <;> simp [smul_eq_mul]
  field_simp

local notation "comparisonData" => secondAverage (by positivity : 0 < 2*π) twiceF twiceG zeroMean

theorem means : meansType := by
  refine ⟨fun a => ⟨periodic a,zeroMean a⟩, center ▸ comparisonData.1,
    fun t a => (derivF t a).differentiableAt, fun a => ?_⟩
  simp_rw [fun t p => (derivF t p).fderiv]
  exact avg a

private lemma firstCoord {T ε : ℝ} {a : V} {z : ℝ → V} (hz : solution T ε a z)
    (t : ℝ) (ht : t ∈ Icc 0 (T/ε^2)) : (z t).1 = a.1 + ε * sin t := by
  have d : ∀ s ∈ Icc 0 (T/ε^2), HasDerivWithinAt (fun r => (z r).1 - ε * sin r)
      0 (Icc 0 (T/ε^2)) s := by
    intro s hs
    have h : HasDerivWithinAt (fun r => (z r).1) (ε * cos s) (Icc 0 (T/ε^2)) s :=
      pr.hasFDerivAt.comp_hasDerivWithinAt s (hz.2.2.2 s hs)
    simpa only [sub_self,Pi.sub_def] using h.sub ((hasDerivAt_sin s).const_mul ε).hasDerivWithinAt
  have h := norm_image_sub_le_of_norm_deriv_le_segment' d (C := 0)
    (fun _ _ => by simp) t ht
  simp [hz.2.1,sub_eq_zero] at h
  linarith

private def slow (a : V) (s : ℝ) : V := (a.1,a.2 + s * cos a.1 / 2)

private lemma slowSol (T : ℝ) (hT : 0 < T) (a : V) :
    SolvesIVP 0 T 0 (fun _ p => ((0:ℝ), cos p.1 / 2)) a (slow a) := by
  refine ⟨left_mem_Icc.mpr hT.le, by simp [slow], by unfold slow; fun_prop, fun t _ => ?_⟩
  have h := (hasDerivAt_const t a.1).prodMk
    ((((hasDerivAt_id' t).mul_const (cos a.1)).div_const 2).const_add a.2)
  unfold slow
  simpa [slow] using h.hasDerivWithinAt (s := Icc 0 T)

theorem inducedDrift : inducedDriftType := by
  intro T hT
  have hav : mean (2*π) (drift (2*π) forcing (fun _ _ => 0) df) =
      fun p => ((0:ℝ), cos p.1 / 2) := by
    funext p
    unfold drift
    simpa only [drift,center,zero_add] using avg p
  have h := (comparisonData.2 T hT).2
  simp only [hav,smul_zero,add_zero] at h
  obtain ⟨C,hC,η,hη,hh⟩ := h
  have est (ε : ℝ) (he : 0 < ε) (hs : ε < η) (a : V) (z : ℝ → V)
      (hz : solution T ε a z) (t : ℝ) (ht : t ∈ Icc 0 (T/ε^2)) :
      |(z t).2 - (a.2 + ε^2 * t * cos a.1 / 2)| ≤ C * ε := by
    have b := (hh ε he hs a).2 z (slow a) hz (slowSol T hT a) t ht
    exact (norm_snd_le (z t - slow a (ε^2*t))).trans b
  constructor
  · exact ⟨C,hC,η,hη,fun ε he hs a => ⟨(hh ε he hs a).1, fun z hz t ht =>
      ⟨firstCoord hz t ht,est ε he hs a z hz t ht⟩⟩⟩
  intro y
  classical
  let z : ℝ → ℝ → V := fun ε =>
    if h : 0 < ε ∧ ε < η then (hh ε h.1 h.2 (0,y)).1.choose else 0
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε < η :=
    (Eventually.and (eventually_mem_nhdsWithin)) (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hη))
  have sol : ∀ᶠ ε in 𝓝[>] (0 : ℝ), solution T ε (0,y) (z ε) := by
    filter_upwards [ev] with ε he
    dsimp [z]
    rw [dite_eq_left he]
    exact (hh ε he.1 he.2 (0,y)).1.choose_spec
  refine ⟨by positivity,z,sol, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have ht : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0) |> fun h => (tendsto_id.mono_left h).const_mul C
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ ht
  filter_upwards [ev,sol] with ε he hz
  have ep := he.1
  have b := est ε ep he.2 (0,y) _ hz (T/ε^2) (right_mem_Icc.mpr (by positivity))
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 ep.ne')] at b
  simpa [Real.norm_eq_abs, sub_sub_eq_add_sub,sub_add_eq_sub_sub] using b

end JointExpansions.AN15.Averaging.Planar
