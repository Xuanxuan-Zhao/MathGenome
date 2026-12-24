import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.WeakAnalysis.Resolvent
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.MultiplierL2
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.WeakTest
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Filter Set TopologicalSpace
open scoped ContDiff Topology ENNReal NNReal Interval InnerProductSpace

noncomputable section

namespace YeChenII.Resolvent

open MultiplierL2Spec QcSpec DiskSpec

abbrev Solves := ResolventSpec.Solves
abbrev HasSobolevOrder := ResolventSpec.HasSobolevOrder

private theorem mulMemLp (β : ℂ → ℂ) (hβ : AEStronglyMeasurable β planeArea) (k : ℝ)
    (hk : ∀ z, ‖β z‖ ≤ k) (u : PlaneL2) :
    MemLp (fun z => β z * u z) 2 planeArea :=
  (Lp.memLp u).of_le_mul (hβ.mul (Lp.aestronglyMeasurable u))
    (.of_forall fun z => by grw [norm_mul, hk])

private def multiply (β : ℂ → ℂ) (hβ : AEStronglyMeasurable β planeArea) (k : ℝ)
    (hk : ∀ z, ‖β z‖ ≤ k) : PlaneL2 →L[ℂ] PlaneL2 :=
  let L : PlaneL2 →ₗ[ℂ] PlaneL2 :=
    { toFun := fun u => (mulMemLp β hβ k hk u).toLp _
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(mulMemLp β hβ k hk (u + v)).coeFn_toLp,
          (mulMemLp β hβ k hk u).coeFn_toLp, (mulMemLp β hβ k hk v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((mulMemLp β hβ k hk u).toLp _)
            ((mulMemLp β hβ k hk v).toLp _)] with z h₁ h₂ h₃ h₄ h₅
        rw [h₁, h₅, Pi.add_apply, h₂, h₃, h₄, Pi.add_apply, mul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(mulMemLp β hβ k hk (c • u)).coeFn_toLp,
          (mulMemLp β hβ k hk u).coeFn_toLp, Lp.coeFn_smul c u,
          Lp.coeFn_smul c ((mulMemLp β hβ k hk u).toLp _)] with z h₁ h₂ h₃ h₄
        simp [h₁, h₂, h₃, h₄, smul_eq_mul, mul_left_comm] }
  L.mkContinuous k (fun u => Lp.norm_le_mul_norm_of_ae_le_mul (by
    filter_upwards [(mulMemLp β hβ k hk u).coeFn_toLp] with z hz
    grw [show L u z = β z * u z from hz, norm_mul, hk]))

private theorem ae_multiply (β : ℂ → ℂ) (hβ : AEStronglyMeasurable β planeArea) (k : ℝ)
    (hk : ∀ z, ‖β z‖ ≤ k) (u : PlaneL2) :
    (multiply β hβ k hk u : ℂ → ℂ) =ᵐ[planeArea] fun z => β z * u z :=
  (mulMemLp β hβ k hk u).coeFn_toLp

private theorem norm_multiply (β : ℂ → ℂ) (hβ : AEStronglyMeasurable β planeArea) (k : ℝ)
    (hk : ∀ z, ‖β z‖ ≤ k) (u : PlaneL2) :
    ‖multiply β hβ k hk u‖ ≤ k * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [ae_multiply β hβ k hk u] with z hz
  grw [hz, norm_mul, hk]

private theorem exists_fixed_point (T : PlaneL2 →L[ℂ] PlaneL2) (b : PlaneL2) (k : ℝ)
    (hk₀ : 0 ≤ k) (hk₁ : k < 1) (hT : ∀ u, ‖T u‖ ≤ k * ‖u‖) :
    ∃ u, u = b + T u ∧ (∀ v, v = b + T v → v = u) ∧ ‖u‖ ≤ ‖b‖ / (1 - k) := by
  let κ : ℝ≥0 := ⟨k, hk₀⟩
  let f : PlaneL2 → PlaneL2 := fun u => b + T u
  have hf : ContractingWith κ f := by
    refine ⟨hk₁, LipschitzWith.of_dist_le_mul fun u v => ?_⟩
    change dist (f u) (f v) ≤ k * dist u v
    simpa [f, dist_eq_norm, ← map_sub] using hT (u - v)
  let u := hf.fixedPoint
  have hu : u = b + T u := hf.fixedPoint_isFixedPt.eq.symm
  refine ⟨u, hu, fun v hv => hf.fixedPoint_unique (show Function.IsFixedPt f v from hv.symm), ?_⟩
  have h : ‖u‖ ≤ ‖b‖ + k * ‖u‖ := by
    calc
      ‖u‖ = ‖b + T u‖ := congrArg norm hu
      _ ≤ ‖b‖ + ‖T u‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (hT u) _
  exact (le_div_iff₀ (sub_pos.mpr hk₁)).mpr (by linarith)

theorem solve : ResolventSpec.solve_type := by
  intro B _ b β k hb hb' hβ _ hk hk₁
  let hb₂ : MemLp b 2 planeArea := by
    unfold planeArea
    exact hb.continuous.memLp_of_hasCompactSupport hb'
  let T := (multiply β hβ.continuous.aestronglyMeasurable k hk).comp
    B.toContinuousLinearMap
  have hT (u : PlaneL2) : ‖T u‖ ≤ k * ‖u‖ := by
    simpa [T] using norm_multiply β hβ.continuous.aestronglyMeasurable k hk (B u)
  have heq (u : PlaneL2) : u = hb₂.toLp b + T u ↔ Solves B b β u := by
    have h : (⇑(hb₂.toLp b + T u) : ℂ → ℂ) =ᵐ[planeArea] fun z => b z + β z * B u z := by
      filter_upwards [Lp.coeFn_add (hb₂.toLp b) (T u), hb₂.coeFn_toLp,
        ae_multiply β hβ.continuous.aestronglyMeasurable k hk (B u)] with z ha hh ht
      exact ha.trans (congrArg₂ (· + ·) hh ht)
    change _ ↔ (⇑u : ℂ → ℂ) =ᵐ[planeArea] fun z => b z + β z * B u z
    constructor
    · intro hu
      filter_upwards [h] with z hz
      exact (congrArg (fun v : PlaneL2 => v z) hu).trans hz
    · intro hu
      exact Lp.ext (hu.trans h.symm)
  obtain ⟨u, hu, huniq, hn⟩ := exists_fixed_point T (hb₂.toLp b) k
    ((norm_nonneg (β 0)).trans (hk 0)) hk₁ hT
  have hus := (heq u).mp hu
  refine ⟨u, hus, fun v hv => huniq v ((heq v).mpr hv), ?_, hn⟩
  filter_upwards [hus] with z hz hout
  rw [hz, image_eq_zero_of_notMem_tsupport (fun hz' => hout (Or.inl hz')),
    image_eq_zero_of_notMem_tsupport (fun hz' => hout (Or.inr hz')), zero_mul, zero_add]


private abbrev BoundedCoefficient := BoundedContinuousFunction ℂ ℂ

private def bounded (f : ℂ → ℂ) (hf : Continuous f) (hs : HasCompactSupport f) :
    BoundedCoefficient :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf
    (hs.exists_bound_of_continuous hf).choose (hs.exists_bound_of_continuous hf).choose_spec

private def shiftBounded (a : ℂ) (f : BoundedCoefficient) : BoundedCoefficient :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => f (z + a))
    (f.continuous.comp (continuous_id.add continuous_const)) ‖f‖
    (fun z => f.norm_coe_le_norm (z + a))

private def mulBounded : BoundedCoefficient →L[ℝ] PlaneL2 →L[ℝ] PlaneL2 :=
  let M (f : BoundedCoefficient) : PlaneL2 →L[ℝ] PlaneL2 :=
    (multiply f f.continuous.aestronglyMeasurable ‖f‖ f.norm_coe_le_norm).restrictScalars ℝ
  have hM (f : BoundedCoefficient) (u : PlaneL2) :
      (M f u : ℂ → ℂ) =ᵐ[planeArea] fun z => f z * u z :=
    ae_multiply f f.continuous.aestronglyMeasurable ‖f‖ f.norm_coe_le_norm u
  let L : BoundedCoefficient →ₗ[ℝ] PlaneL2 →L[ℝ] PlaneL2 :=
    { toFun := M
      map_add' := fun f g => by
        ext1 u
        apply Lp.ext
        filter_upwards [hM (f + g) u, hM f u, hM g u, Lp.coeFn_add (M f u) (M g u)] with z h₁ h₂ h₃ h₄
        change M (f + g) u z = (M f u + M g u) z
        rw [h₁, h₄, Pi.add_apply, h₂, h₃, BoundedContinuousFunction.add_apply, add_mul]
      map_smul' := fun r f => by
        ext1 u
        apply Lp.ext
        filter_upwards [hM (r • f) u, hM f u,
          Lp.coeFn_smul r (M f u)] with z h₁ h₂ h₃
        change M (r • f) u z = (r • M f u) z
        rw [h₁, h₃, Pi.smul_apply, h₂, BoundedContinuousFunction.smul_apply, smul_mul_assoc] }
  L.mkContinuous 1 (fun f => by
    rw [one_mul]
    change ‖M f‖ ≤ ‖f‖
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun u =>
      norm_multiply f f.continuous.aestronglyMeasurable ‖f‖ f.norm_coe_le_norm u))

private theorem ae_mulBounded (f : BoundedCoefficient) (u : PlaneL2) :
    (mulBounded f u : ℂ → ℂ) =ᵐ[planeArea] fun z => f z * u z :=
  ae_multiply f f.continuous.aestronglyMeasurable ‖f‖ f.norm_coe_le_norm u

private theorem partial_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (e : ℂ) :
    ContDiff ℝ ∞ (planePartial e f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem partial_compact {f : ℂ → ℂ} (hf : HasCompactSupport f) (e : ℂ) :
    HasCompactSupport (planePartial e f) :=
  (hf.fderiv ℝ).comp_left (g := fun L : ℂ →L[ℝ] ℂ => L e) rfl

private theorem line_hasDeriv {f : ℂ → ℂ} (hf : Differentiable ℝ f) (e z : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z + s • e)) (planePartial e f (z + t • e)) t := by
  have hl : HasDerivAt (fun s : ℝ => z + s • e) e t := by
    simpa using (hasDerivAt_id t).smul_const e |>.const_add z
  exact (hf _).hasFDerivAt.comp_hasDerivAt t hl

-- Uniform continuity of the directional derivative controls all base points
-- in the difference quotient of a translated coefficient.
private theorem shiftBounded_hasDeriv {f : ℂ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) (e : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => shiftBounded (s • e) (bounded f hf.continuous hs))
      (shiftBounded (t • e) (bounded (planePartial e f)
        (partial_contDiff hf e).continuous (partial_compact hs e))) t := by
  let F := fun s : ℝ => shiftBounded (s • e) (bounded f hf.continuous hs)
  let d := planePartial e f
  let D := shiftBounded (t • e) (bounded d (partial_contDiff hf e).continuous (partial_compact hs e))
  change HasDerivAt F D t
  apply hasDerivAt_iff_tendsto_slope.mpr
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
    ((partial_compact hs e).uniformContinuous_of_continuous (partial_contDiff hf e).continuous)
    (ε / 2) (by positivity)
  have hsmall : ∀ᶠ s : ℝ in 𝓝[≠] t, |s - t| * ‖e‖ < δ := by
    have hh : ContinuousAt (fun s : ℝ => |s - t| * ‖e‖) t := by fun_prop
    exact (hh.eventually_lt continuousAt_const (by simpa using hδ)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall, self_mem_nhdsWithin] with s hsmall hst
  have hst' : s - t ≠ 0 := sub_ne_zero.mpr (by simpa using hst)
  rw [dist_eq_norm]
  apply lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (by positivity : 0 ≤ ε / 2)).mpr ?_)
    (by linarith)
  intro z
  let x := z + t • e
  let v := (s - t) • e
  let g := fun r : ℝ => f (x + r • v) - r • ((s - t) • d x)
  have hg (r : ℝ) :
      HasDerivAt g ((s - t) • (d (x + r • v) - d x)) r := by
    have h := (line_hasDeriv (hf.differentiable (by simp)) v x r).sub
      ((hasDerivAt_id r).smul_const ((s - t) • d x))
    simpa only [g, d, v, planePartial, map_smul, smul_sub, Pi.sub_def, id_eq, one_smul] using h
  have hnorm : ‖g 1 - g 0‖ ≤ |s - t| * (ε / 2) := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun r _ => (hg r).hasDerivWithinAt)
    intro r hr
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply le_of_lt
    rw [← dist_eq_norm]
    apply huc
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hr.1, show ‖v‖ = |s - t| * ‖e‖ by
        rw [norm_smul, Real.norm_eq_abs] ]
    exact (mul_le_of_le_one_left (by positivity) hr.2.le).trans_lt hsmall
  have hx : x + v = z + s • e := by
    change (z + t • e) + (s - t) • e = z + s • e
    rw [add_assoc, ← add_smul, add_sub_cancel]

  have heq : ((slope F t s - D) : BoundedCoefficient) z =
      (s - t)⁻¹ • (g 1 - g 0) := by
    change (s - t)⁻¹ • (f (z + s • e) - f x) - d x = _
    have hz₀ : g 0 = f x := by simp only [g, zero_smul, add_zero, sub_zero]
    have hz₁ : g 1 = f (z + s • e) - (s - t) • d x := by simp only [g, one_smul, hx]
    rw [hz₀, hz₁, sub_right_comm (f (z + s • e))]
    simp only [smul_sub, smul_smul,
      inv_mul_cancel₀ hst', one_smul]
  rw [heq, norm_smul, Real.norm_eq_abs, abs_inv]
  calc
    |s - t|⁻¹ * ‖g 1 - g 0‖ ≤ |s - t|⁻¹ * (|s - t| * (ε / 2)) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = ε / 2 := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hst'), one_mul]


private theorem ae_translate (a : ℂ) (u : PlaneL2) :
    (translate a u : ℂ → ℂ) =ᵐ[planeArea] fun z => u (z + a) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right (volume : Measure ℂ) a)

private theorem translate_zero (u : PlaneL2) : translate 0 u = u :=
  Lp.ext ((ae_translate 0 u).trans (.of_forall fun z => by simp))

private theorem translate_add (a b : ℂ) (u : PlaneL2) :
    translate a (translate b u) = translate (a + b) u := by
  apply Lp.ext
  have h := (measurePreserving_add_right (volume : Measure ℂ) a).quasiMeasurePreserving.ae_eq_comp (ae_translate b u)
  filter_upwards [ae_translate a (translate b u), ae_translate (a + b) u, h] with z hz hw h
  rw [hz, hw, ← add_assoc]
  exact h

private theorem continuous_translate (u : PlaneL2) : Continuous (fun a : ℂ => translate a u) := by
  have hzero : Tendsto (fun a : ℂ => translate a u) (𝓝 0) (𝓝 u) := by
    have he : (Lp.memLp u).toLp (u : ℂ → ℂ) = u := Lp.ext (Lp.memLp u).coeFn_toLp
    have htarget : 𝓝 u = 𝓝 ((Lp.memLp u).toLp (u : ℂ → ℂ)) := congrArg nhds he.symm
    rw [htarget]
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm _ _ (Lp.memLp u)).mpr
    have hneg : Tendsto (fun a : ℂ => -a) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using continuous_neg.tendsto (0 : ℂ)
    have h := (Mollify.translation_tendsto (𝕜 := ℂ) (p := 2) (by norm_num) (by simp)
      (Lp.memLp u)).comp hneg
    apply (by simpa only [neg_zero, Function.comp_def, sub_neg_eq_add] using h :
      Tendsto (fun a : ℂ => eLpNorm (fun z => u (z + a) - u z) 2 planeArea)
        (𝓝 0) (𝓝 0)).congr
    intro a
    apply eLpNorm_congr_ae
    exact (ae_translate a u).symm.sub (EventuallyEq.rfl)
  apply continuous_iff_continuousAt.mpr
  intro a
  have h : Tendsto (fun z : ℂ => z - a) (𝓝 a) (𝓝 0) := by
    have hc : Continuous (fun z : ℂ => z - a) := by fun_prop
    simpa using hc.tendsto a
  have hh := ((translate a).continuous.tendsto u).comp (hzero.comp h)
  simpa [ContinuousAt, Function.comp_def, translate_add, sub_eq_add_neg, add_left_comm a] using hh

private theorem translate_toLp_hasDeriv {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) (e : ℂ) (t : ℝ) :
    ∀ (hm : MemLp f 2 planeArea) (hd : MemLp (planePartial e f) 2 planeArea),
      HasDerivAt (fun s : ℝ => translate (s • e) (hm.toLp f))
        (translate (t • e) (hd.toLp (planePartial e f))) t := by
  intro hm hd
  let d := planePartial e f
  obtain ⟨R, hR⟩ := (IsCompact.union hs (partial_compact hs e)).isBounded.subset_closedBall 0
  let K := Metric.closedBall (0 : ℂ) (R + (|t| + 1) * ‖e‖)
  have hK : planeArea K ≠ ⊤ := by
    unfold planeArea
    exact (isCompact_closedBall _ _).measure_lt_top.ne
  let w : PlaneL2 := indicatorConstLp 2 (μ := planeArea) Metric.isClosed_closedBall.measurableSet hK 1
  have support_bound (s : ℝ) (hst : |s - t| ≤ 1) (z : ℂ) :
      z + s • e ∈ tsupport f ∪ tsupport d → z ∈ K := by
    intro hz
    have hzs : ‖z + s • e‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
    have hs' : |s| ≤ |t| + 1 := by
      have h := abs_add_le (s - t) t
      rw [sub_add_cancel] at h
      linarith
    have hz' := norm_sub_le (z + s • e) (s • e)
    rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs] at hz'
    exact Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]
      exact hz'.trans (add_le_add hzs (mul_le_mul_of_nonneg_right hs' (norm_nonneg _))))
  have compare (q : ℂ → ℂ) (hq : Continuous q) (hq' : HasCompactSupport q)
      (hmem : MemLp q 2 planeArea) (hsub : tsupport q ⊆ tsupport f ∪ tsupport d)
      (s : ℝ) (hst : |s - t| ≤ 1) :
      translate (s • e) (hmem.toLp q) = mulBounded (shiftBounded (s • e) (bounded q hq hq')) w := by
    apply Lp.ext
    have h := (measurePreserving_add_right (volume : Measure ℂ) (s • e)).quasiMeasurePreserving.ae_eq_comp
      hmem.coeFn_toLp
    filter_upwards [ae_translate (s • e) (hmem.toLp q), h,
      ae_mulBounded (shiftBounded (s • e) (bounded q hq hq')) w,
      indicatorConstLp_coeFn (μ := planeArea) (p := 2)
        (hs := Metric.isClosed_closedBall.measurableSet) (hμs := hK) (c := (1 : ℂ))] with z h₁ h₂ h₃ h₄
    rw [h₁, show (hmem.toLp q) (z + s • e) = q (z + s • e) from h₂, h₃, h₄]
    change q (z + s • e) = q (z + s • e) * K.indicator (fun _ => 1) z
    by_cases hz : z ∈ K
    · simp [hz]
    · rw [indicator_of_notMem hz, mul_zero]
      exact image_eq_zero_of_notMem_tsupport (fun h => hz (support_bound s hst z (hsub h)))
  let L := (ContinuousLinearMap.apply ℝ PlaneL2 w).comp mulBounded
  have hh := L.hasFDerivAt.comp_hasDerivAt t (shiftBounded_hasDeriv hf hs e t)
  change HasDerivAt (fun s => mulBounded (shiftBounded (s • e) (bounded f hf.continuous hs)) w)
    (mulBounded (shiftBounded (t • e) (bounded d (partial_contDiff hf e).continuous (partial_compact hs e))) w) t at hh
  rw [← compare d (partial_contDiff hf e).continuous (partial_compact hs e) hd
    subset_union_right t (by simp)] at hh
  apply hh.congr_of_eventuallyEq
  have hball : ∀ᶠ s : ℝ in 𝓝 t, s ∈ Metric.ball t 1 := Metric.ball_mem_nhds t zero_lt_one
  exact hball.mono fun s hst => compare f hf.continuous hs hm subset_union_left s
    (by simpa only [Metric.mem_ball, Real.dist_eq] using (Metric.mem_ball.mp hst).le)


private def pair (u : PlaneL2) : PlaneL2 →L[ℝ] ℂ :=
  (innerSL ℂ ((RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.compLp u)).restrictScalars ℝ

private theorem pair_eq (u v : PlaneL2) : pair u v = ∫ z, u z * v z ∂planeArea := by
  change ⟪(RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.compLp u, v⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(RCLike.conjCLE (K := ℂ)).toContinuousLinearMap.coeFn_compLp u] with z hz
  rw [RCLike.inner_apply', hz]
  change star (star (u z)) * v z = _
  rw [star_star]

private theorem pair_comm (u v : PlaneL2) : pair u v = pair v u := by
  simp only [pair_eq, mul_comm]

private theorem pair_translate (u v : PlaneL2) (a : ℂ) :
    pair v (translate a u) = pair u (translate (-a) v) := by
  have h₁ : pair v (translate a u) = ∫ z, v z * u (z + a) ∂planeArea := by
    rw [pair_eq]
    apply integral_congr_ae
    filter_upwards [ae_translate a u] with z hz
    rw [hz]
  have h₂ : pair u (translate (-a) v) = ∫ z, u z * v (z + -a) ∂planeArea := by
    rw [pair_eq]
    apply integral_congr_ae
    filter_upwards [ae_translate (-a) v] with z hz
    rw [hz]
  rw [h₁, h₂]
  change (∫ z, v z * u (z + a)) = ∫ z, u z * v (z + -a)
  rw [← integral_add_right_eq_self (fun z : ℂ => u z * v (z + -a)) a]
  simp [mul_comm]

private abbrev Test := PlaneTest (⊤ : Opens ℂ) ℂ

private theorem memLp_smooth {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    MemLp f 2 planeArea := by
  unfold planeArea
  exact hf.continuous.memLp_of_hasCompactSupport hs

private def embedTest (φ : Test) : PlaneL2 :=
  (memLp_smooth φ.contDiff φ.hasCompactSupport).toLp φ

private theorem locIntegrable (v : PlaneL2) : LocallyIntegrableOn v univ planeArea :=
  (Lp.memLp v).locallyIntegrable (by norm_num) |>.locallyIntegrableOn univ

private theorem pair_embedTest (v : PlaneL2) (φ : Test) :
    pair (embedTest φ) v = planeTestPairing univ v φ := by
  rw [pair_comm, pair_eq, planeTestPairing, Measure.restrict_univ]
  apply integral_congr_ae
  filter_upwards [(memLp_smooth φ.contDiff φ.hasCompactSupport).coeFn_toLp] with z hz
  rw [show embedTest φ z = φ z from hz]

private theorem pair_test_separates (v w : PlaneL2)
    (h : ∀ φ : Test, pair (embedTest φ) v = pair (embedTest φ) w) : v = w := by
  apply Lp.ext
  simpa only [Measure.restrict_univ] using
    (Mollify.ae_eq_of_tests isOpen_univ (locIntegrable v) (locIntegrable w)
      (fun φ _ => by simpa only [pair_embedTest] using h φ))

private def shiftTest (φ : Test) (a : ℂ) : Test :=
  ⟨fun z => φ (z + a), φ.contDiff.comp (by fun_prop),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a), subset_univ _⟩

private theorem shifted_partial (φ : Test) (e a : ℂ) (z : ℂ) :
    planePartial e (shiftTest φ a) z = planePartial e φ (z + a) := by
  have ht : HasFDerivAt (fun z : ℂ => z + a) (ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).add_const a
  exact congrFun (congrArg DFunLike.coe
    (((φ.contDiff.differentiable (by simp) (z + a)).hasFDerivAt.comp z ht).fderiv)) e

private theorem pairing_hasDeriv (u : PlaneL2) (φ : Test) (e : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => pair (embedTest φ) (translate (s • e) u))
      (-(planeTestPairing univ u (planePartial e (shiftTest φ (-(t • e)))))) t := by
  have hm := memLp_smooth φ.contDiff φ.hasCompactSupport
  have hd := memLp_smooth (partial_contDiff φ.contDiff (-e)) (partial_compact φ.hasCompactSupport (-e))
  have ht := (pair u).hasFDerivAt.comp_hasDerivAt t
    (translate_toLp_hasDeriv φ.contDiff φ.hasCompactSupport (-e) t hm hd)
  have hv : pair u (translate (t • (-e)) (hd.toLp _)) =
      -(planeTestPairing univ u (planePartial e (shiftTest φ (-(t • e))))) := by
    rw [pair_eq, planeTestPairing, Measure.restrict_univ, ← integral_neg]
    apply integral_congr_ae
    have hh := (measurePreserving_add_right (volume : Measure ℂ) (t • (-e))).quasiMeasurePreserving.ae_eq_comp
      hd.coeFn_toLp
    filter_upwards [ae_translate (t • (-e)) (hd.toLp _), hh] with z hz hh
    rw [hz, show hd.toLp _ (z + t • (-e)) = _ from hh, shifted_partial, smul_neg]
    simp only [Function.comp_apply, planePartial, map_neg, mul_neg]
  rw [hv] at ht
  exact ht.congr_of_eventuallyEq (.of_forall fun s => by
    simp only [Function.comp_apply]
    rw [pair_translate, ← smul_neg]
    rfl)

private theorem weak_of_orbit_deriv (e : ℂ) (u v : PlaneL2)
    (h : HasDerivAt (fun t : ℝ => translate (t • e) u) v 0) :
    HasWeakPartial univ e u v := by
  refine ⟨isOpen_univ, locIntegrable u, locIntegrable v, fun φ _ => ?_⟩
  have he := ((pair (embedTest φ)).hasFDerivAt.comp_hasDerivAt 0 h).unique
    (pairing_hasDeriv u φ e 0)
  rw [pair_embedTest] at he
  simpa only [zero_smul, neg_zero, show (shiftTest φ 0 : ℂ → ℂ) = φ from
    funext (fun z => by change φ (z + 0) = φ z; rw [add_zero])] using he

-- Test against a translated smooth function, then use the fundamental theorem
-- of calculus to recover the integral identity in L².
private theorem orbit_deriv_of_weak (e : ℂ) (u v : PlaneL2)
    (h : HasWeakPartial univ e u v) (t : ℝ) :
    HasDerivAt (fun s : ℝ => translate (s • e) u) (translate (t • e) v) t := by
  let U := fun s : ℝ => translate (s • e) u
  let V := fun s : ℝ => translate (s • e) v
  have hV : Continuous V := (continuous_translate v).comp (by fun_prop)
  have hi (r : ℝ) : ∫ s in 0..r, V s = U r - U 0 := by
    apply pair_test_separates
    intro φ
    rw [← (pair (embedTest φ)).intervalIntegral_comp_comm (hV.intervalIntegrable _ _), map_sub]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _
      (((pair (embedTest φ)).continuous.comp hV).intervalIntegrable _ _)
    intro s _
    have ht := pairing_hasDeriv u φ e s
    rw [← h.2.2.2 (shiftTest φ (-(s • e))) (subset_univ _)] at ht
    convert ht using 1
    simp only [Function.comp_apply, V]
    rw [pair_translate, pair_eq]
    simp only [planeTestPairing, Measure.restrict_univ]
    apply integral_congr_ae
    have hh := (measurePreserving_add_right (volume : Measure ℂ) (-(s • e))).quasiMeasurePreserving.ae_eq_comp
      (memLp_smooth φ.contDiff φ.hasCompactSupport).coeFn_toLp
    filter_upwards [ae_translate (-(s • e)) (embedTest φ), hh] with z hz hz'
    rw [hz]
    exact congrArg (fun v' => v z * v') hz'
  have hd := intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable 0 t)
    (hV.stronglyMeasurable.stronglyMeasurableAtFilter) (hV.continuousAt (x := t))
  have he := hd.add_const (U 0)
  convert he using 1
  ext r
  rw [hi, sub_add_cancel]

theorem commutes_weak_partial : ResolventSpec.commutes_weak_partial_type := by
  intro B hB e u v h
  apply weak_of_orbit_deriv
  have hd := orbit_deriv_of_weak e u v h 0
  have hh := (B.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (fun t : ℝ => B (translate (t • e) u)) =
      (fun t : ℝ => translate (t • e) (B u)) :=
    funext (fun t => MultiplierL2.commutes_translation B hB _ _)
  change HasDerivAt (fun t : ℝ => B (translate (t • e) u)) (B (translate (0 • e) v)) 0 at hh
  rwa [he, zero_smul, translate_zero] at hh


private theorem shiftBounded_zero (f : BoundedCoefficient) : shiftBounded 0 f = f := by
  ext z
  change f (z + 0) = f z
  rw [add_zero]

private theorem translate_mulBounded (a : ℂ) (f : BoundedCoefficient) (u : PlaneL2) :
    translate a (mulBounded f u) = mulBounded (shiftBounded a f) (translate a u) := by
  apply Lp.ext
  have h := (measurePreserving_add_right (volume : Measure ℂ) a).quasiMeasurePreserving.ae_eq_comp
    (ae_mulBounded f u)
  filter_upwards [ae_translate a (mulBounded f u), ae_translate a u, h,
    ae_mulBounded (shiftBounded a f) (translate a u)] with z h₁ h₂ h₃ h₄
  rw [h₁, h₄, h₂]
  exact h₃

private theorem mul_weak (e : ℂ) (u v : PlaneL2) (hu : HasWeakPartial univ e u v)
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    HasWeakPartial univ e (mulBounded (bounded f hf.continuous hs) u)
      ((mulBounded (bounded (planePartial e f) (partial_contDiff hf e).continuous
        (partial_compact hs e)) u + mulBounded (bounded f hf.continuous hs) v : PlaneL2) : ℂ → ℂ) := by
  apply weak_of_orbit_deriv
  have hc := mulBounded.hasFDerivAt.comp_hasDerivAt 0 (shiftBounded_hasDeriv hf hs e 0)
  have h := hc.clm_apply (orbit_deriv_of_weak e u v hu 0)
  simp only [Function.comp_apply, zero_smul, translate_zero, shiftBounded_zero] at h
  apply h.congr_of_eventuallyEq
  exact .of_forall fun t => translate_mulBounded _ _ _

private theorem add_weak (e : ℂ) {u v u' v' : PlaneL2}
    (hu : HasWeakPartial univ e u u') (hv : HasWeakPartial univ e v v') :
    HasWeakPartial univ e ((u + v : PlaneL2) : ℂ → ℂ) ((u' + v' : PlaneL2) : ℂ → ℂ) := by
  apply weak_of_orbit_deriv
  simpa only [zero_smul, translate_zero] using
    (((orbit_deriv_of_weak e u u' hu 0).add (orbit_deriv_of_weak e v v' hv 0)).congr_of_eventuallyEq
      (.of_forall fun t => map_add (translate (t • e)) u v))

private theorem smooth_order (n : ℕ) {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hs : HasCompactSupport f) : HasSobolevOrder n ((memLp_smooth hf hs).toLp f) := by
  induction n generalizing f with
  | zero => trivial
  | succ n ih =>
    intro e
    have hd := partial_contDiff hf e
    have hds := partial_compact hs e
    refine ⟨(memLp_smooth hd hds).toLp _, weak_of_orbit_deriv e _ _ ?_, ih hd hds⟩
    simpa only [zero_smul, translate_zero] using
      translate_toLp_hasDeriv hf hs e 0 (memLp_smooth hf hs) (memLp_smooth hd hds)

private theorem add_order (n : ℕ) {u v : PlaneL2}
    (hu : HasSobolevOrder n u) (hv : HasSobolevOrder n v) : HasSobolevOrder n (u + v) := by
  induction n generalizing u v with
  | zero => trivial
  | succ n ih =>
    intro e
    obtain ⟨u', hu', hnu⟩ := hu e
    obtain ⟨v', hv', hnv⟩ := hv e
    exact ⟨u' + v', add_weak e hu' hv', ih hnu hnv⟩

private theorem order_down (n : ℕ) {u : PlaneL2}
    (h : HasSobolevOrder (n + 1) u) : HasSobolevOrder n u := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    intro e
    obtain ⟨v, hv, hn⟩ := h e
    exact ⟨v, hv, ih hn⟩

private theorem mul_order (n : ℕ) {u : PlaneL2} (hu : HasSobolevOrder n u)
    {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    HasSobolevOrder n (mulBounded (bounded f hf.continuous hs) u) := by
  induction n generalizing u f with
  | zero => trivial
  | succ n ih =>
    intro e
    obtain ⟨v, hv, hn⟩ := hu e
    exact ⟨_, mul_weak e u v hv hf hs, add_order n
      (ih (order_down n hu) (partial_contDiff hf e) (partial_compact hs e)) (ih hn hf hs)⟩

private theorem beurling_order (n : ℕ) (B : PlaneL2 →ₗᵢ[ℂ] PlaneL2) (hB : HasBeurlingSymbol B)
    {u : PlaneL2} (hu : HasSobolevOrder n u) : HasSobolevOrder n (B u) := by
  induction n generalizing u with
  | zero => trivial
  | succ n ih =>
    intro e
    obtain ⟨v, hv, hn⟩ := hu e
    exact ⟨B v, commutes_weak_partial B hB e u v hv, ih hn⟩

private theorem derivative_equation (B : PlaneL2 →ₗᵢ[ℂ] PlaneL2) (hB : HasBeurlingSymbol B)
    {β : ℂ → ℂ} (hβ : ContDiff ℝ ∞ β) (hs : HasCompactSupport β) (k : ℝ)
    (hk : ∀ z, ‖β z‖ ≤ k) (hk₁ : k < 1) (e : ℂ) (u b b' : PlaneL2)
    (h : u = b + mulBounded (bounded β hβ.continuous hs) (B u))
    (hb : HasWeakPartial univ e b b') :
    ∃ v : PlaneL2, HasWeakPartial univ e u v ∧
      v = (b' + mulBounded (bounded (planePartial e β) (partial_contDiff hβ e).continuous
        (partial_compact hs e)) (B u)) + mulBounded (bounded β hβ.continuous hs) (B v) := by
  let U := fun t : ℝ => translate (t • e) u
  let F := fun t : ℝ => translate (t • e) b
  let a := bounded β hβ.continuous hs
  let da := bounded (planePartial e β) (partial_contDiff hβ e).continuous (partial_compact hs e)
  let C := fun t : ℝ => mulBounded (shiftBounded (t • e) a)
  let BR := B.toContinuousLinearMap.restrictScalars ℝ
  let T := fun t : ℝ => (C t).comp BR
  let A : ℝ → PlaneL2 →L[ℝ] PlaneL2 := fun t => 1 - T t
  have hshift (t : ℝ) : U t = F t + C t (B (U t)) := by
    have ht := congrArg (translate (t • e)) h
    simpa only [U, F, C, a, map_add, translate_mulBounded,
      ← MultiplierL2.commutes_translation B hB] using ht
  have hA (t : ℝ) : A t (U t) = F t := by
    change U t - C t (B (U t)) = F t
    rw [sub_eq_iff_eq_add]
    exact hshift t
  have hnorm (t : ℝ) : ‖T t‖ < 1 := by
    have hk₀ : 0 ≤ k := (norm_nonneg _).trans (hk 0)
    refine (ContinuousLinearMap.opNorm_le_bound _ hk₀ (fun v => ?_)).trans_lt hk₁
    change ‖C t (B v)‖ ≤ k * ‖v‖
    rw [← B.norm_map v]
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [ae_mulBounded (shiftBounded (t • e) a) (B v)] with z hz
    change ‖C t (B v) z‖ ≤ _
    rw [hz, norm_mul]
    exact mul_le_mul_of_nonneg_right (hk (z + t • e)) (norm_nonneg (B v z))
  have hinv (t : ℝ) : IsUnit (A t) := (Units.oneSub (T t) (hnorm t)).isUnit
  -- Solve the translated equations before differentiating. The uniform bound
  -- on the coefficient keeps each operator inside the domain of inversion.
  have heq : U = fun t => Ring.inverse (A t) (F t) := by
    funext t
    rw [← hA t]
    have hh := congrArg (fun L : PlaneL2 →L[ℝ] PlaneL2 => L (U t))
      (Ring.inverse_mul_cancel (A t) (hinv t))
    exact hh.symm
  have hF := orbit_deriv_of_weak e b b' hb 0
  have hC := mulBounded.hasFDerivAt.comp_hasDerivAt 0 (shiftBounded_hasDeriv hβ hs e 0)
  have hCd : HasDerivAt C (mulBounded da) 0 := by
    simpa only [zero_smul, shiftBounded_zero, Function.comp_def, C, a, da] using hC
  have hT : DifferentiableAt ℝ T 0 :=
    (hCd.clm_comp (hasDerivAt_const 0 BR)).differentiableAt
  have hAd : DifferentiableAt ℝ A 0 := (hasDerivAt_const 0 (1 : PlaneL2 →L[ℝ] PlaneL2)).differentiableAt.sub hT
  have hUd : DifferentiableAt ℝ U 0 := by
    rw [heq]
    exact ((differentiableAt_inverse (𝕜 := ℝ) (hinv 0)).comp 0 hAd).clm_apply hF.differentiableAt
  let v := deriv U 0
  have hv : HasDerivAt U v 0 := hUd.hasDerivAt
  refine ⟨v, weak_of_orbit_deriv e u v hv, ?_⟩
  have hBU := BR.hasFDerivAt.comp_hasDerivAt 0 hv
  change HasDerivAt (fun t : ℝ => B (U t)) (B v) 0 at hBU
  have hR := hF.add (hCd.clm_apply hBU)
  have h' := hv.unique (hR.congr_of_eventuallyEq (.of_forall hshift))
  simpa only [U, C, F, BR, Function.comp_apply, zero_smul, translate_zero, shiftBounded_zero,
    ← add_assoc, a, da] using h'

private theorem solution_order (B : PlaneL2 →ₗᵢ[ℂ] PlaneL2) (hB : HasBeurlingSymbol B)
    {β : ℂ → ℂ} (hβ : ContDiff ℝ ∞ β) (hs : HasCompactSupport β) (k : ℝ)
    (hk : ∀ z, ‖β z‖ ≤ k) (hk₁ : k < 1)
    (n : ℕ) {u b : PlaneL2} (hb : HasSobolevOrder n b)
    (h : u = b + mulBounded (bounded β hβ.continuous hs) (B u)) :
    HasSobolevOrder n u := by
  induction n generalizing b u with
  | zero => trivial
  | succ n ih =>
    have hu := ih (order_down n hb) h
    intro e
    obtain ⟨b', hb', hbn⟩ := hb e
    obtain ⟨v, hv, hv'⟩ := derivative_equation B hB hβ hs k hk hk₁ e u b b' h hb'
    refine ⟨v, hv, ih (add_order n hbn ?_) hv'⟩
    exact mul_order n (beurling_order n B hB hu) (partial_contDiff hβ e) (partial_compact hs e)

theorem all_orders : ResolventSpec.all_orders_type := by
  intro B hB b β k hb hbs hβ hs hk hk₁ u hu n
  let hb₂ := memLp_smooth hb hbs
  have heq : u = hb₂.toLp b + mulBounded (bounded β hβ.continuous hs) (B u) := by
    apply Lp.ext
    filter_upwards [hu, hb₂.coeFn_toLp, ae_mulBounded (bounded β hβ.continuous hs) (B u),
      Lp.coeFn_add (hb₂.toLp b) (mulBounded (bounded β hβ.continuous hs) (B u))]
      with z h₁ h₂ h₃ h₄
    rw [h₄, Pi.add_apply, h₂, h₃]
    exact h₁
  exact solution_order B hB hβ hs k hk hk₁ n (smooth_order n hb hbs) heq

end YeChenII.Resolvent
