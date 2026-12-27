import Mathlib.Analysis.Calculus.BumpFunction.Normed
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.PowerLift
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TraceSeries
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSynthesis
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VerticalProfiles
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.PartIV.HardyFixedMaximal
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Filter
open scoped ENNReal FourierTransform SchwartzMap Topology RealInnerProductSpace
open P102.Specs.U3 (Euclidean WeakTempered Test)
open AN06.Fourier.Tempered
open Specs.JointAnalysis.AN11.Diagonal Specs.JointAnalysis.AN11.PowerModel
open Specs.JointAnalysis.AN11.WeightedBlocks Specs.JointAnalysis.AN11.ScaledKernels
open Specs.JointAnalysis.AN11.VerticalProfiles Specs.JointAnalysis.AN11.PowerLift
open Specs.JointAnalysis.AN11.Peetre (Represents)
namespace JointAnalysis.AN11.PowerLift
variable {n : ℕ}
open private bands restrictTest from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TraceSeries
open private rep proj from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.TraceBlocks

private lemma joint :
    Continuous (fun z : Test n × Euclidean n => SchwartzMap.compSubConstCLM ℝ z.2 z.1) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨f,a⟩
  have h : Tendsto (fun z : Test n × Euclidean n =>
      SchwartzMap.compSubConstCLM ℝ z.2 (z.1 - f)) (𝓝 (f,a)) (𝓝 0) := by
    apply ((schwartz_withSeminorms ℝ (Euclidean n) ℂ).tendsto_nhds _ _).mpr
    rintro ⟨k,l⟩ ε he
    let P := (Finset.Iic (k,l)).sup (schwartzSeminormFamily ℝ (Euclidean n) ℂ)
    have hp : Continuous P := Seminorm.continuous_finsetSup fun i _ => (schwartz_withSeminorms ℝ (Euclidean n) ℂ).continuous_seminorm i
    have H : Continuous (fun z : Test n × Euclidean n =>
        2 ^ k * P (z.1 - f) * (1+‖z.2‖)^k) := by fun_prop
    filter_upwards [(H.tendsto (f,a)).eventually_lt_const (show
      2 ^ k * P (f - f) * (1+‖a‖)^k < ε by simpa)] with z hz
    rw [sub_zero]
    exact (SchwartzMap.translation_seminorm_growth _ _ _ _).trans_lt hz
  have hh := h.add (((SchwartzMap.continuous_compSubConst f).comp continuous_snd).tendsto
    ((f,a) : Test n × Euclidean n))
  unfold ContinuousAt
  simpa only [Function.comp_def, map_sub, sub_add_cancel, zero_add] using hh

private def cut (r : ℝ) (τ : Test (n+1)) : Test n :=
  restrictTest (SchwartzMap.compSubConstCLM ℝ (-(joinPoint (0 : Euclidean n) r)) τ)

private lemma cut_apply (r : ℝ) (τ : Test (n+1)) (x : Euclidean n) :
    cut r τ x = τ (joinPoint x r) := by
  change τ (joinPoint x 0 - -joinPoint 0 r) = _
  congr 1
  ext i
  cases i using Fin.lastCases <;> simp [joinPoint]

private lemma jointCut (b : ℝ) :
    Continuous (fun z : Test (n+1) × ℝ => cut (b*z.2) z.1) := by
  have hj : Continuous (fun r : ℝ => joinPoint (0 : Euclidean n) r) := by
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    cases i using Fin.lastCases <;> simp [continuous_const, continuous_id']
  exact restrictTest.continuous.comp (joint.comp
    (continuous_fst.prodMk ((hj.comp (continuous_const.mul continuous_snd)).neg)))

private def tensor (m : SchwartzMap ℝ ℂ) (hm : HasCompactSupport m) (b : ℝ)
    (T : WeakTempered n) : Test (n+1) →L[ℂ] ℂ := by
  let f := fun (τ : Test (n+1)) (r : ℝ) => m r * T (cut (b*r) τ)
  have hc : Continuous (Function.uncurry f) :=
    (m.continuous.comp continuous_snd).mul (T.continuous.comp (jointCut b))
  have hi (τ) : Integrable (f τ) volume :=
    (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport hm.mul_right
  refine ⟨⟨⟨fun τ => ∫ r, f τ r, ?_⟩, ?_⟩, ?_⟩
  · intro x y
    change (∫ r, f (x+y) r) = (∫ r, f x r) + ∫ r, f y r
    rw [← integral_add (hi x) (hi y)]
    simp [f,cut,map_add,mul_add]
  · intro c x
    change (∫ r, f (c • x) r) = c • ∫ r, f x r
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with r
    have e : cut (b*r) (c • x) = c • cut (b*r) x := by ext; simp [cut_apply]
    simp [f,e,mul_left_comm]
  · exact continuousOn_univ.mp (continuousOn_integral_of_compact_support
      (f := f) hm hc.continuousOn (by
        intro τ r _ hr
        simp [f,image_eq_zero_of_notMem_tsupport hr]))

private def phase (x : ℝ) := Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))

private lemma inv (m : SchwartzMap ℝ ℂ) (x : ℝ) :
    (𝓕⁻ m : SchwartzMap ℝ ℂ) x = ∫ r, m r * phase (x*r) := by
  change (𝓕 (m : ℝ → ℂ)) (-x) = _
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with r
  rw [smul_eq_mul,mul_comm,phase]
  congr 2
  push_cast
  ring


private lemma bump :
    ∃ m : SchwartzMap ℝ ℂ, HasCompactSupport m ∧
      (𝓕⁻ m : SchwartzMap ℝ ℂ) 0 = 1 ∧ ∀ r ∈ tsupport m, |r| ≤ 1 := by
  let f : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  have hc := (f.hasCompactSupport_normed (μ := volume)).comp_left Complex.ofReal_zero
  let m := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp f.contDiff_normed)
  refine ⟨m,hc,?_,?_⟩
  · rw [inv]
    simp only [zero_mul,phase,Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one]
    change (∫ r, (f.normed volume r : ℂ)) = 1
    rw [integral_complex_ofReal,f.integral_normed,Complex.ofReal_one]
  · intro r hr
    have H : r ∈ tsupport (f.normed volume) := by
      by_contra e
      apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hr
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp e] with y hy
      change (f.normed volume y : ℂ) = 0
      change f.normed volume y = 0 at hy
      rw [hy,Complex.ofReal_zero]
    rw [f.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] at H
    exact H

private lemma split_inner (x : Euclidean (n+1)) (y : Euclidean n) (r : ℝ) :
    ⟪x,joinPoint y r⟫ = ⟪tangential x,y⟫ + vertical x * r := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fin.sum_univ_castSucc]
  simp [joinPoint,tangential,vertical,mul_comm]

private def term (m : SchwartzMap ℝ ℂ) (hm : HasCompactSupport m) (a : Axis (n+1))
    (ψ : ℕ → Symbol n) (h : WeakTempered n) (j : ℕ) : WeakTempered (n+1) :=
  (AN06.Fourier.Tempered.fourier _).symm ((tensor m hm (2 ^ ((j:ℝ) * a (Fin.last n))) (AN06.Fourier.Tempered.fourier n (block ψ j h))) : WeakTempered (n+1))


set_option maxHeartbeats 900000
variable {m : SchwartzMap ℝ ℂ} {a : Axis (n+1)} {ψ : ℕ → Symbol n}
private lemma evaluate (hm : HasCompactSupport m) (h : WeakTempered n)
    (j : ℕ) (τ : Test (n+1)) :
    AN06.Fourier.Tempered.fourier _ (term m hm a ψ h j) τ =
    ∫ r, m r * AN06.Fourier.Tempered.fourier n h
      (SchwartzMap.smulLeftCLM ℂ (ψ j).val
        (cut (2 ^ ((j:ℝ) * a (Fin.last n)) * r) τ)) := by
  have H : AN06.Fourier.Tempered.fourier _ (term m hm a ψ h j) =
      tensor m hm (2 ^ ((j:ℝ) * a (Fin.last n))) (AN06.Fourier.Tempered.fourier n (block ψ j h)) :=
    (AN06.Fourier.Tempered.fourier _).apply_symm_apply _
  rw [H,block,multiplier_apply,ContinuousLinearEquiv.apply_symm_apply]
  rfl

private lemma geometry [NeZero n] (ha : Valid a) (j : ℕ) (y : Euclidean n)
    (r : ℝ) (hr : |r| ≤ 1) {c C : ℝ}
    (hy : rho (tangentialAxis a) y ≤ C * 2^j ∧
      (j ≠ 0 → c * 2^j ≤ rho (tangentialAxis a) y)) :
    let z := joinPoint y (2 ^ ((j:ℝ) * a (Fin.last n)) * r)
    rho a z ≤ max C 1 * 2^j ∧ (j ≠ 0 → c * 2^j ≤ rho a z) := by
  intro z
  have h (i : Fin n) : z i.castSucc = y i := by simp [z,joinPoint]
  constructor
  · apply ciSup_le
    intro i
    cases i using Fin.lastCases with
    | cast i =>
      rw [h]
      exact ((le_ciSup (Set.finite_range (fun k => |y k| ^ (1 / tangentialAxis a k))).bddAbove i).trans
        hy.1).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    | last =>
      let d := a (Fin.last n)
      have hd : 0 < d := lt_of_lt_of_le zero_lt_one (ha _)
      have hz : z (Fin.last n) = 2 ^ ((j:ℝ) * d) * r := by simp [z,joinPoint,d]
      rw [hz,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ ((j:ℝ) * d))]
      have le := Real.rpow_le_rpow (by positivity)
        (mul_le_of_le_one_right (by positivity : (0:ℝ) ≤ 2 ^ ((j:ℝ) * d)) hr)
        (by positivity : 0 ≤ 1 / d)
      rw [← Real.rpow_mul (by norm_num),mul_assoc,mul_one_div_cancel hd.ne',mul_one,Real.rpow_natCast] at le
      exact le.trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
  · intro hj
    refine (hy.2 hj).trans (ciSup_le fun i => ?_)
    rw [← h i]
    exact le_ciSup (Set.finite_range (fun k => |z k| ^ (1 / a k))).bddAbove i.castSucc

private lemma represent (hm : HasCompactSupport m) (hr : ∀ r ∈ tsupport m, |r| ≤ 1)
    [NeZero n] (ha : Valid a) (h : WeakTempered n) (j : ℕ) {c C : ℝ}
    (hs : ∀ y ∈ tsupport (ψ j).val, rho (tangentialAxis a) y ≤ C * 2^j ∧
      (j ≠ 0 → c * 2^j ≤ rho (tangentialAxis a) y)) :
    Represents (term m hm a ψ h j) (profile a (𝓕⁻ m) (blockFun ψ h) j) ∧
    Supported (term m hm a ψ h j) {ξ | rho a ξ ≤ max C 1 * 2^j ∧
      (j ≠ 0 → c * 2^j ≤ rho a ξ)} := by
  let b := (2:ℝ) ^ ((j:ℝ) * a (Fin.last n))
  have ht : (ψ j).val.HasTemperateGrowth :=
    ((ψ j).property.2.toSchwartzMap (ψ j).property.1).hasTemperateGrowth
  have H : Supported (term m hm a ψ h j) {ξ | rho a ξ ≤ max C 1 * 2^j ∧
      (j ≠ 0 → c * 2^j ≤ rho a ξ)} := by
    intro τ hτ
    rw [evaluate]
    rw [← integral_zero (α := ℝ) (G := ℂ) (μ := volume)]
    apply integral_congr_ae
    filter_upwards with r
    by_cases er : r ∈ tsupport m
    · suffices e : SchwartzMap.smulLeftCLM ℂ (ψ j).val (cut (b*r) τ) = 0 by
        unfold b at e
        rw [e,map_zero,mul_zero]
      ext y : 1
      rw [schwartzMultiply_apply ht,cut_apply]
      by_cases ey : y ∈ tsupport (ψ j).val
      · rw [(hτ _ (geometry ha j y r (hr r er) (hs y ey))).self_of_nhds,mul_zero]; rfl
      rw [image_eq_zero_of_notMem_tsupport ey,zero_mul]; rfl
    rw [image_eq_zero_of_notMem_tsupport er,zero_mul]
  refine ⟨?_,H⟩
  obtain ⟨l,hl⟩ := ScaledKernels.cutoff ha (max C 1 * 2^j)
  suffices e : profile a (𝓕⁻ m) (blockFun ψ h) j =
      blockFun (fun _ => l) (term m hm a ψ h j) 0 by
    rw [e]
    exact rep H l (fun x hx => hl x hx.1)
  funext x
  unfold profile blockFun
  rw [evaluate,inv,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with r
  rw [mul_assoc]
  by_cases er : r ∈ tsupport m
  · congr 1
    rw [← smul_eq_mul,← map_smul]
    congr 1
    ext y : 1
    rw [schwartzMultiply_apply ht,cut_apply]
    change phase (b * vertical x * r) * (phase ⟪tangential x,y⟫ * (ψ j).val y) =
      (ψ j).val y * (phase ⟪x,joinPoint y (b*r)⟫ * l.val (joinPoint y (b*r)))
    by_cases ey : y ∈ tsupport (ψ j).val
    · rw [(hl _ (geometry ha j y r (hr r er) (hs y ey)).1).self_of_nhds,split_inner,mul_one]
      unfold phase
      rw [← mul_assoc,← Complex.exp_add,mul_comm ((ψ j).val y)]
      congr 2
      push_cast
      ring
    simp [image_eq_zero_of_notMem_tsupport ey]
  rw [image_eq_zero_of_notMem_tsupport er,zero_mul,zero_mul]

private def tensorMap (hm : HasCompactSupport m) (b : ℝ) :
    WeakTempered n →ₗ[ℂ] WeakTempered (n+1) where
  toFun := tensor m hm b
  map_add' := by
    intro T U
    ext τ
    let f := fun (V : WeakTempered n) r => m r * V (cut (b*r) τ)
    have hi (V) : Integrable (f V) volume :=
      (m.continuous.mul (V.continuous.comp ((jointCut b).comp
        (continuous_const.prodMk continuous_id)))).integrable_of_hasCompactSupport hm.mul_right
    change (∫ r, f (T+U) r) = (∫ r, f T r) + ∫ r, f U r
    rw [← integral_add (hi T) (hi U)]
    apply integral_congr_ae
    filter_upwards with r
    exact mul_add _ _ _
  map_smul' := by
    intro c T
    ext τ
    change (∫ r, m r * (c * T (cut (b*r) τ))) = c * ∫ r, m r * T (cut (b*r) τ)
    rw [← integral_const_mul]
    simp only [mul_left_comm c]

private def termMap (hm : HasCompactSupport m) (a : Axis (n+1)) (ψ : ℕ → Symbol n)
    (j : ℕ) : WeakTempered n →ₗ[ℂ] WeakTempered (n+1) :=
  (AN06.Fourier.Tempered.fourier _).symm.toLinearEquiv.toLinearMap ∘ₗ
    tensorMap hm (2 ^ ((j:ℝ) * a (Fin.last n))) ∘ₗ
    (AN06.Fourier.Tempered.fourier _).toLinearEquiv.toLinearMap ∘ₗ
    (multiplier (ψ j).val).toLinearMap


/-- Extend the sum from the subspace on which it exists in the weak dual. -/
private lemma linearSum (L : ℕ → WeakTempered n →ₗ[ℂ] WeakTempered (n+1)) :
    ∃ E : WeakTempered n →ₗ[ℂ] WeakTempered (n+1), ∀ h v,
      (∀ τ : Test (n+1), HasSum (fun j => L j h τ) ((v : WeakTempered (n+1)) τ)) →
      E h = v := by
  let S := fun h (v : WeakTempered (n+1)) =>
    ∀ τ : Test (n+1), HasSum (fun j => L j h τ) (v τ)
  have add {h k v w} (hv : S h v) (hw : S k w) : S (h+k) (v+w) := by
    intro τ
    apply ((hv τ).add (hw τ)).congr_fun
    intro j
    rw [map_add]; rfl
  have smul (c : ℂ) {h v} (hv : S h v) : S (c • h) (c • v) := by
    intro τ
    apply ((hv τ).const_smul c).congr_fun
    intro j
    rw [map_smul]; rfl
  have unique {h v w} (hv : S h v) (hw : S h w) : v = w := by
    ext τ
    exact (hv τ).unique (hw τ)
  let D : Submodule ℂ (WeakTempered n) :=
    { carrier := {h | ∃ v, S h v}
      zero_mem' := ⟨0,fun τ => by simp only [map_zero]; exact
        (hasSum_zero (α := ℂ) (β := ℕ))⟩
      add_mem' := by
        rintro h k ⟨v,hv⟩ ⟨w,hw⟩
        exact ⟨_,add hv hw⟩
      smul_mem' := by
        rintro c h ⟨v,hv⟩
        exact ⟨_,smul c hv⟩ }
  have ex (h : D) : ∃ v, S h.val v := h.property
  choose f hf using ex
  let A : D →ₗ[ℂ] WeakTempered (n+1) :=
    { toFun := f
      map_add' := fun h k => unique (hf (h+k)) (add (hf h) (hf k))
      map_smul' := fun c h => unique (hf (c • h)) (smul c (hf h)) }
  obtain ⟨E,he⟩ := A.exists_extend
  refine ⟨E,fun h v hv => ?_⟩
  let x : D := ⟨h,v,hv⟩
  exact (DFunLike.congr_fun he x).trans (unique (hf x) hv)

private lemma recover [NeZero n] (ha : Valid a) (hψ : Admissible (tangentialAxis a) ψ)
    (h : WeakTempered n) {η : SchwartzMap ℝ ℂ} (he : η 0 = 1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {v : Lp ℂ p (volume : Measure (Euclidean n))}
    (hv : Specs.JointAnalysis.AN11.TraceSeries.Absolute p (profile a η (blockFun ψ h)) v) :
    regularLp v = h := by
  have eq (j) : slice (profile a η (blockFun ψ h) j) = blockFun ψ h j := by
    funext x
    have e : tangential (joinPoint x 0) = x := by ext i; simp [tangential,joinPoint]
    rw [slice,profile,e]; simp [vertical,joinPoint,he]
  obtain ⟨hm,_,hs⟩ := hv
  have hb (j) : regularLp ((hm j).toLp _) = block ψ j h := by
    obtain ⟨hg,eg⟩ := (ScaledKernels.action ψ h j).1
    rw [← eg,regularLp_eq_iff]
    intro τ
    rw [regularFunction_apply]
    apply integral_congr_ae
    filter_upwards [(hm j).coeFn_toLp] with x hx
    rw [hx,eq]
  ext τ
  let B : Lp ℂ p (volume : Measure (Euclidean n)) →L[ℂ] ℂ :=
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) ℂ τ).comp regularLp
  have H : HasSum (fun j => block ψ j h τ) (regularLp v τ) := by
    apply (hs.map B B.continuous).congr_fun
    intro j
    change _ = regularLp ((hm j).toLp _) τ
    rw [hb]
  exact H.unique (WeightedSeries.resolution (fun i => ha i.castSucc) hψ h τ)

private lemma profileBound {γ : ℝ} {p q : ℝ≥0∞} {t : Bool}
    (hr : besovRange a γ p q) (ht : t = true → p < ∞)
    (η : SchwartzMap ℝ ℂ) (s : ℝ) (ψ : ℕ → Symbol n) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ h : WeakTempered n,
      size t (weight γ) s p q (profile a η (blockFun ψ h)) ≤
        K * bSize 1 (s - sigma a γ p) p (if t then p else q) (blockFun ψ h) := by
  have meas (h : WeakTempered n) (j) : AEStronglyMeasurable (blockFun ψ h j) volume :=
    (ScaledKernels.action ψ h j).1.choose.1.continuous.aestronglyMeasurable
  have sp : spatial (1 : Euclidean n → ℝ) p = volume := by
    have e : (fun x : Euclidean n => ENNReal.ofReal ((1 : Euclidean n → ℝ) x)) = 1 := by
      ext; simp
    simp only [spatial,weighted,e,withDensity_one,ite_self]
  unfold bSize
  simp only [sp]
  cases t
  · obtain ⟨hk,H⟩ := VerticalProfiles.besov hr η
    exact ⟨_,hk,fun h => (H s _ (meas h)).le⟩
  · obtain ⟨K,hk,H⟩ := VerticalProfiles.triebel ⟨hr,ht rfl⟩ η
    exact ⟨K,hk,fun h => H s _ (meas h)⟩

open private profile from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WeightedSeries in
private lemma rescaled {φ} (hφ : Admissible a φ) :
    ∃ l : Symbol (n+1), (∀ᶠ x in 𝓝 0, l.val x = 0) ∧
      ∀ j, φ (j+1) = rescale a (j+1) l := profile hφ

theorem lift : liftType := by
  obtain ⟨m,hm,he,hr⟩ := bump
  refine ⟨𝓕⁻ m,he,by rw [FourierTransform.fourier_fourierInv_eq]; exact hm,?_⟩
  intro n hn a ha
  let : NeZero n := ⟨hn.ne'⟩
  have ha' : Valid (tangentialAxis a) := fun i => ha i.castSucc
  constructor
  · obtain ⟨χ,hχ⟩ := ScaledKernels.cutoff ha' 1
    refine ⟨_,Or.inl ⟨χ,hχ 0 ?_,rfl⟩⟩
    apply ciSup_le
    intro i
    simp only [PiLp.zero_apply,abs_zero]
    exact Real.rpow_le_one (by norm_num) (by norm_num) (by have := ha' i; positivity)
  intro ψ hψ
  obtain ⟨c,C,hc,hC,H⟩ := bands ha' hψ
  obtain ⟨E,hE⟩ := linearSum (termMap hm a ψ)
  have hC' : 0 < max C 1 := hC.trans_le (le_max_left _ _)
  refine ⟨E,c,max C 1,hc,hC',?_⟩
  intro φ hφ γ s p q hp t hR ht hs
  have hp' := lt_of_lt_of_le zero_lt_one hR.2.2.2.1
  have hq' := lt_of_lt_of_le zero_lt_one hR.2.2.2.2
  have hw := PowerModel.allowed a hR.2.2.1
  obtain ⟨K,hK,hbound⟩ := profileBound hR ht (𝓕⁻ m) s ψ
  obtain ⟨D,hD,hout⟩ := WeightedSynthesis.synthesis ha hφ hw s hp' hq' t
    (fun e => (ht e).ne) c (max C 1) hc hC' φ (rescaled hφ)
  refine ⟨D*K,ENNReal.mul_lt_top hD hK,?_⟩
  intro h M hM
  let u := term m hm a ψ h
  let g := profile a (𝓕⁻ m) (blockFun ψ h)
  have hg (j) : Represents (u j) (g j) := (represent hm hr ha h j (H j)).1
  have hu (j) : Supported (u j) {ξ | rho a ξ ≤ max C 1 * 2^j ∧
      (j ≠ 0 → c * 2^j ≤ rho a ξ)} := (represent hm hr ha h j (H j)).2
  have hf : size t (weight γ) s p q g < ∞ :=
    (hbound h).trans_lt (ENNReal.mul_lt_top hK hM)
  have hf' : bSize (weight γ) s p q g < ∞ ∨
      (p < ∞ ∧ fSize (weight γ) s p q g < ∞) := by
    cases t
    · exact Or.inl hf
    · exact Or.inr ⟨ht rfl,hf⟩
  obtain ⟨v,hv⟩ := (WeightedSeries.synthesis ha hw s hp' hq' c (max C 1)
    hc hC' u g hg hu hf').1.2
  have sum : ∀ τ : Test (n+1), HasSum (fun j => u j τ) (E h τ) := by
    rw [hE h v hv]
    exact hv
  refine ⟨⟨u,hg,hu,sum⟩,?_,?_⟩
  · rw [mul_assoc]
    exact (hout u g hg hu hf (E h) (Or.inl sum)).trans
      (mul_le_mul_right (hbound h) D)
  · obtain ⟨w,hw',htr⟩ := (TraceSeries.synthesis (t := t) (s := s)
      ⟨hR,ht,Or.inl hs⟩ hφ c (max C 1) hc hC' u g hg hu hf (E h) sum).2
    exact ⟨w,htr,recover ha hψ h he hw'⟩

end JointAnalysis.AN11.PowerLift
