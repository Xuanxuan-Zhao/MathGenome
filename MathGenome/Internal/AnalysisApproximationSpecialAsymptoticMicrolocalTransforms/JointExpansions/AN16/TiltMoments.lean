import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.TiltMoments
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ConvexSeparation
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.MomentUniqueness
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ProjectionFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ParametricIntegral
import Batteries.Tactic.OpenPrivate

noncomputable section
open JointExpansions.AN19 MeasureTheory Metric Filter Set
open scoped Topology
open private splitIntegral phase from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_02
open private maximum from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.ConvexSeparation
namespace JointExpansions.AN16.TiltMoments
open ConvexSeparation
variable {n : ℕ} {K : Set (E n)} {f : E n → ℂ}

private def Vanishes (K : Set (E n)) (f : E n → ℂ) : Prop :=
  ∀ (v : E n), v ≠ 0 → ∀ b : ℝ, supportFunction K v < b →
    ∀ φ : ℝ → ℂ, Continuous φ → (∀ s ≤ b, φ s = 0) →
      (∫ x, φ (dot x v) * f x) = 0

private lemma base (hK : IsSupportSet K) (hf : Continuous f) (hc : HasCompactSupport f)
    (hr : ∀ ω : Direction n, tsupport (R f ω) ⊆ supportInterval K ω.val) :
    Vanishes K f := by
  intro v hv b hb φ hφ hz
  let ω : Direction n := ⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm hv)⟩
  have he : ‖v‖ • ω.val = v := smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) v
  have hi : Integrable (fun x => φ (dot x v) * f x) :=
    ((hφ.comp (continuous_id.inner continuous_const)).mul hf).integrable_of_hasCompactSupport
      (hc.mul_left (f := fun x : E n => φ (dot x v)))
  change (∫ x, φ (dot x v) * f x ∂euclideanVolume n) = 0
  rw [splitIntegral ω _ hi]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [] with s
  have ep (y : perp ω) : dot (s • ω.val + y.val) v = s * ‖v‖ := by
    simpa only [he] using phase ω ‖v‖ s y
  simp_rw [ep, integral_const_mul]
  change φ (s * ‖v‖) * R f ω s = 0
  by_cases hs : s ∈ tsupport (R f ω)
  · have hs' := hr ω hs
    rw [← projectionImage hK] at hs'
    obtain ⟨p,hp,hps⟩ := hs'
    have hpv : dot p v ≤ supportFunction K v := (maximum hK v).2 ⟨p,hp,rfl⟩
    have eq : s * ‖v‖ = dot p v := by
      change dot p ω.val = s at hps
      rw [← hps, mul_comm]
      unfold dot
      rw [← real_inner_smul_right, he]
    rw [hz _ (eq.le.trans (hpv.trans hb.le)), zero_mul]
  · rw [image_eq_zero_of_notMem_tsupport hs, mul_zero]

set_option maxHeartbeats 350000 in
private lemma step (hK : IsSupportSet K) (hf : Continuous f) (hc : HasCompactSupport f)
    (h : Vanishes K f) (i : Fin n) :
    Vanishes K (fun x => (x i : ℂ) * f x) := by
  intro v hv b hb φ hφ hz
  let ψ (u : ℝ) := ∫ s in b..u, φ s
  have hd (u : ℝ) : HasDerivAt ψ (φ u) u :=
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
  have cp : Continuous ψ := continuous_iff_continuousAt.mpr fun u => (hd u).continuousAt
  have zp (u : ℝ) (hu : u ≤ b) : ψ u = 0 := by
    refine (intervalIntegral.integral_congr ?_).trans intervalIntegral.integral_zero
    intro s hs
    rw [uIcc_of_ge hu] at hs
    exact hz s hs.2
  let w (t : ℝ) := v + t • EuclideanSpace.single i (1 : ℝ)
  have cw : Continuous w := by unfold w; fun_prop
  have w0 : w 0 = v := by simp [w]
  let F (t : ℝ) (x : E n) := ψ (dot x (w t)) * f x
  let g (x : E n) := (x i : ℂ) * f x
  let D (t : ℝ) (x : E n) := φ (dot x (w t)) * g x
  have cg : Continuous g := by unfold g; fun_prop
  have ig : Integrable g := cg.integrable_of_hasCompactSupport
    (hc.mul_left (f := fun x : E n => (x i : ℂ)))
  have cf (t) : Continuous (F t) := by unfold F dot; fun_prop
  have cd : Continuous (D 0) := by unfold D dot; fun_prop
  have df (t : ℝ) (x : E n) : HasDerivAt (fun r => F r x) (D t x) t := by
    have dx : HasDerivAt (fun r => dot x (w r)) (x i) t := by
      simp only [w, dot, inner_add_right, real_inner_smul_right,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]
      simpa using (((hasDerivAt_id' t).mul_const (x i)).const_add (dot x v))
    have d := ((hd (dot x (w t))).scomp t dx).mul_const (f x)
    simpa only [Function.comp_def, F, D, g, Complex.real_smul, mul_assoc,
      mul_left_comm] using d
  have c : Continuous (fun p : ℝ × E n => φ (dot p.2 (w p.1))) := by unfold dot; fun_prop
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (show IsCompact (tsupport f) from hc)).exists_bound_of_continuousOn c.continuousOn
  have bound : ∀ᵐ x ∂volume, ∀ t ∈ Icc (-1 : ℝ) 1, ‖D t x‖ ≤ C * ‖g x‖ := by
    filter_upwards [] with x t ht
    by_cases hx : x ∈ tsupport f
    · unfold D
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC (t,x) ⟨ht,hx⟩) (norm_nonneg _)
    · simp [D, g, image_eq_zero_of_notMem_tsupport hx]
  have hdF := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (bound := fun x => C * ‖g x‖) (s := Icc (-1) 1) (F := F) (F' := D) (x₀ := (0 : ℝ)) (Icc_mem_nhds (by norm_num) (by norm_num))
    (.of_forall fun t => (cf t).aestronglyMeasurable)
    ((cf 0).integrable_of_hasCompactSupport (hc.mul_left (f := fun x : E n => ψ (dot x (w 0)))))
    cd.aestronglyMeasurable bound (ig.norm.const_mul C)
    (.of_forall fun x t _ => df t x)).2
  have ez : (fun t => ∫ x, F t x) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
    filter_upwards [cw.continuousAt.eventually_ne (show w 0 ≠ 0 by rwa [w0]),
      ((continuousSupport hK).comp cw).continuousAt.eventually
        (gt_mem_nhds (show supportFunction K (w 0) < b by rwa [w0]))] with t ht he
    exact h _ ht b he ψ cp zp
  have res := hdF.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ez)
  simpa only [D, w0, g] using res

private lemma allWeights (hK : IsSupportSet K) (hf : Continuous f)
    (hc : HasCompactSupport f) (h : Vanishes K f) (α : Fin n → ℕ) (S : Finset (Fin n)) :
    Vanishes K (fun x => (∏ j ∈ S, (x j : ℂ) ^ α j) * f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    let g (x : E n) := (∏ j ∈ S, (x j : ℂ) ^ α j) * f x
    have cg : Continuous g := by unfold g; fun_prop
    have kg : HasCompactSupport g :=
      hc.mul_left (f := fun x : E n => ∏ j ∈ S, (x j : ℂ) ^ α j)
    have powers (k : ℕ) : Vanishes K (fun x => (x i : ℂ) ^ k * g x) := by
      induction k with
      | zero => simpa [g] using ih
      | succ k hk =>
        have c : Continuous (fun x : E n => (x i : ℂ) ^ k * g x) := by fun_prop
        simpa only [pow_succ', mul_assoc] using
          step hK c (kg.mul_left (f := fun x : E n => (x i : ℂ) ^ k)) hk i
    simpa only [Finset.prod_insert hi, mul_assoc, g] using powers (α i)

theorem support : Expected.support := by
  intro n hn K hK f hf hc hr x hx
  obtain ⟨p,_,_,he⟩ := nearestSeparation hK x hx
  let v := ‖x - p‖⁻¹ • (x - p)
  have hv : v ≠ 0 := norm_ne_zero_iff.mp (he.1.trans_ne one_ne_zero)
  obtain ⟨b,hb,hu⟩ := exists_between (show supportFunction K v < dot x v from he.2.2)
  let φ (s : ℝ) : ℂ := ↑(max (s - b) 0)
  have cp : Continuous φ := by unfold φ; fun_prop
  have zp (s : ℝ) (hs : s ≤ b) : φ s = 0 := by
    simp [φ, max_eq_right (sub_nonpos.mpr hs)]
  let g (y : E n) := φ (dot y v) * f y
  have cg : Continuous g := by
    have cf := hf.continuous
    unfold g dot
    fun_prop
  have kg : HasCompactSupport g := hc.mul_left (f := fun y => φ (dot y v))
  have hg : g = 0 := by
    apply MomentUniqueness.euclidean (by omega) g cg kg
    intro α
    have hm := allWeights hK hf.continuous hc (base hK hf.continuous hc hr) α
      Finset.univ v hv b hb φ cp zp
    simpa only [g, mul_left_comm] using hm
  have eq : φ (dot x v) * f x = 0 := congrFun hg x
  exact (mul_eq_zero.mp eq).resolve_left (by
    unfold φ
    rw [max_eq_left (sub_pos.mpr hu).le]
    exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hu).ne')

end JointExpansions.AN16.TiltMoments
