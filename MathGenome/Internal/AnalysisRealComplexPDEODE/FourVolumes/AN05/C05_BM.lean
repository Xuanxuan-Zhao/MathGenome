import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C05_BM
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RealStokes
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.KernelFlux
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Batteries.Tactic.OpenPrivate

/-!
The cutoff is zero on |x-z|² ≤ t and one on |x-z|² ≥ 2t. Stokes on G thus
retains the outer trace for small t. The extra derivative term is a weighted
average of f. In polar coordinates its radial density after angular integration
is exactly the derivative of r ↦ cut t (r²), so it has mass one.
-/

noncomputable section
open MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
namespace FourVolumes.AN05.BM
open RealStokes FormCalculus
open private topCoeff coeffV from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RealStokes
variable {n : ℕ} {G : Set (Cn n)} {A : BoundaryAtlas n} {f : Cn n → ℂ}
open KernelFlux hiding bmKernel
set_option maxHeartbeats 800000

def cut (t s : ℝ) := Real.smoothTransition (s/t - 1)
lemma smooth (t : ℝ) : ContDiff ℝ 1 (cut t) :=
  Real.smoothTransition.contDiff.comp (by fun_prop : ContDiff ℝ 1 (fun s : ℝ => s/t - 1))

lemma full {t s : ℝ} (ht : 0 < t) (hs : 2*t ≤ s) : cut t s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_sub_iff_add_le, le_div_iff₀ ht]; linarith)

def weight (n : ℕ) (t r : ℝ) := 2 * deriv (cut t) (r^2) * r^2 / (bmSigma n * r^(2*n))
lemma positive {t : ℝ} (ht : 0 < t) (s : ℝ) : 0 ≤ deriv (cut t) s :=
  Monotone.deriv_nonneg (g := cut t) (fun _ _ h =>
    Real.smoothTransition.monotone (by gcongr))
lemma outside {t r : ℝ} (ht : 0 < t) (hr : 2*t < r^2) : weight n t r = 0 := by
  have e : cut t =ᶠ[𝓝 (r^2)] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hr] with s hs using full ht (le_of_lt hs)
  simp [weight, e.deriv_eq]

abbrev E (n : ℕ) := EuclideanSpace ℝ (Axis n)
def coord (n : ℕ) := (coordinatesMeasurable n).trans (MeasurableEquiv.toLp 2 (Axis n → ℝ))
lemma coordNorm (x : Cn n) : ‖coord n x‖ = euclideanLength x := by
  rw [euclideanLength, EuclideanSpace.norm_eq, Fintype.sum_sum_type, ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  change ‖(x j).re‖^2 + ‖(x j).im‖^2 = _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]

lemma dim : Module.finrank ℝ (E n) = 2*n := by simp [E, Axis, two_mul]
/-- Compare the complex sphere normalization with real paired coordinates. -/
lemma sigma : bmSigma n = (2*n : ℕ) * (volume : Measure (E n)).real (Metric.ball 0 1) := by
  let V := EuclideanSpace ℂ (Fin n)
  have d : Module.finrank ℝ V = 2*n := by
    rw [← Module.finrank_mul_finrank ℝ ℂ V]
    simp [V, Complex.finrank_real_complex]
  let b := (stdOrthonormalBasis ℝ V).reindex
    (Fintype.equivOfCardEq (show Fintype.card (Fin (Module.finrank ℝ V)) = Fintype.card (Axis n)
      by simp [d, Axis, two_mul]))
  unfold bmSigma bmAngular
  rw [Measure.toSphere_real_apply_univ, d]
  congr 1
  rw [← b.measurePreserving_repr.measureReal_preimage measurableSet_ball.nullMeasurableSet]
  simp [Set.preimage, Metric.ball]
  rfl

lemma wpos (hn : 0 < n) {t : ℝ} (ht : 0 < t) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ weight n t r := by
  have := positive ht (r^2)
  have := sigma_pos hn
  unfold weight
  positivity

lemma mass (hn : 0 < n) (z : Cn n) {t : ℝ} (ht : 0 < t) :
    (∫ x, weight n t (euclideanDist x z)) = 1 := by
  let : NeZero n := ⟨hn.ne'⟩
  have mp : MeasurePreserving (coord n) := (coordinates_preserve n).trans
    (PiLp.volume_preserving_toLp _)
  rw [← integral_add_right_eq_self _ z]
  simp only [euclideanDist, add_sub_cancel_right, ← coordNorm]
  rw [mp.integral_comp (coord n).measurableEmbedding (fun x : E n => weight n t ‖x‖),
    integral_fun_norm_addHaar, dim, smul_eq_mul, nsmul_eq_mul, ← mul_assoc, ← sigma]
  have hs := sigma_pos hn
  let g := fun r : ℝ => cut t (r^2) / bmSigma n
  have hd : ∀ r ∈ Set.Ioi (0:ℝ), HasDerivAt g (r^(2*n-1) • weight n t r) r := by
    intro r hr
    change 0 < r at hr
    have h := (((smooth t).differentiable one_ne_zero (r^2)).hasDerivAt.comp r
      ((hasDerivAt_id' r).pow 2)).div_const (bmSigma n)
    convert h using 1
    all_goals try rfl
    simp only [smul_eq_mul, weight, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
    rw [show r^(2*n) = r^(2*n-1)*r by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
    field_simp
  have he : Tendsto g atTop (𝓝 (1 / bmSigma n)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (2*t+1)] with r hr
    simp [g, full ht (show 2*t ≤ r^2 by nlinarith)]
  rw [integral_Ioi_of_hasDerivAt_of_nonneg (g := g)
    ((((smooth t).continuous.comp (continuous_id.pow 2)).div_const _).continuousWithinAt)
    hd (fun r hr => smul_nonneg (pow_nonneg (le_of_lt hr) _) (wpos hn ht _ (le_of_lt hr))) he]
  simp [g, cut, Real.smoothTransition.zero_of_nonpos, hs.ne']

lemma productC1 (ho : IsOpen G) (hf : C1UpToClosure G f)
    {k : Cn n → ℂ} (hk : ContDiff ℝ 1 k) : C1UpToClosure G (f*k) := by
  have hc := hf.1.mul hk.continuous.continuousOn
  refine ⟨hc, hf.2.1.mul hk.contDiffOn, ?_⟩
  intro j hj
  have hj' : j ≤ 1 := by exact_mod_cast hj
  interval_cases j
  · rw [iteratedFDeriv_zero_eq_comp]
    exact ⟨_, (continuousMultilinearCurryFin0 ℝ (Cn n) ℂ).symm.continuous.comp_continuousOn hc,
      Set.eqOn_refl _ _⟩
  obtain ⟨a,ha,ea⟩ := hf.2.2 1 le_rfl
  let L := continuousMultilinearCurryFin1 ℝ (Cn n) ℂ
  have h := (hf.1.smul (hk.continuous_fderiv one_ne_zero).continuousOn).add
    (hk.continuous.continuousOn.smul (L.continuous.comp_continuousOn ha))
  refine ⟨_, L.symm.continuous.comp_continuousOn h, ?_⟩
  intro x hx
  apply L.injective
  rw [Function.comp_apply, L.apply_symm_apply]
  ext1 v
  simp [L, ea hx, fderiv_mul ((hf.2.1.differentiableOn one_ne_zero x hx).differentiableAt
    (ho.mem_nhds hx)) (hk.differentiable one_ne_zero x)]

def q (z x : Cn n) := (Q (x-z)).re
lemma qdist (z x : Cn n) : q z x = euclideanDist x z ^ 2 := by
  simp [q, qeq, ← Complex.ofReal_pow, euclideanDist]
@[fun_prop] lemma conjCD : ContDiff ℝ 1 (conj : ℂ → ℂ) := Complex.conjCLE.contDiff
lemma qcd (z : Cn n) : ContDiff ℝ 1 (q z) := by
  apply Complex.reCLM.contDiff.comp (f := fun x => Q (x-z))
  unfold Q
  fun_prop
def χ (z : Cn n) (t : ℝ) (x : Cn n) : ℂ := cut t (q z x)
lemma χcd (z : Cn n) (t : ℝ) : ContDiff ℝ 1 (χ z t) :=
  Complex.ofRealCLM.contDiff.comp ((smooth t).comp (qcd z))

lemma kernelCD (hn : 0 < n) (z : Cn n) (I J : Finset (Fin n)) {x : Cn n} (hx : x ≠ z) :
    ContDiffAt ℝ 1 (bmKernel z I J) x := by
  rw [funext (fun y => expand z y I J)]
  have hs : (bmSigma n : ℂ) ≠ 0 := by exact_mod_cast (sigma_pos hn).ne'
  have hq : Q (x-z) ≠ 0 := by
    rw [qeq]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (length_pos (sub_ne_zero.mpr hx)).ne')
  apply ContDiffAt.sum
  intro j _
  simp only [div_eq_mul_inv]
  apply ContDiffAt.mul
  · fun_prop
  · apply ContDiffAt.inv
    · unfold Q
      fun_prop
    · exact mul_ne_zero hs (pow_ne_zero n hq)

def reg (f : Cn n → ℂ) (z : Cn n) (t : ℝ) : FunctionForm n :=
  fun I J => f * (χ z t * bmKernel z I J)
lemma regC1 (hn : 0 < n) (ho : IsOpen G) (hf : C1UpToClosure G f) (z : Cn n)
    {t : ℝ} (ht : 0 < t) : FormUpToClosure 1 G (reg f z t) := by
  intro I J
  apply productC1 ho hf
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = z
  · subst x
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have h : q z z < t := by simpa [q,Q]
    filter_upwards [(qcd z).continuous.continuousAt.eventually (gt_mem_nhds h)] with y hy
    have hy' : q z y / t - 1 ≤ 0 := sub_nonpos.mpr ((div_le_one ht).mpr (le_of_lt hy))
    simp [χ,cut,Real.smoothTransition.zero_of_nonpos hy']
  exact (χcd z t).contDiffAt.mul (kernelCD hn z I J hx)

lemma barMul {x : Cn n} {k : Cn n → ℂ} (hf : DifferentiableAt ℝ f x)
    (hk : DifferentiableAt ℝ k x) (j : Fin n) :
    partialZBar j (f*k) x = partialZBar j f x * k x + f x * partialZBar j k x := by
  simp only [partialZBar, partialX, partialY, (hf.mul hk).lineDeriv_eq_fderiv,
    hf.lineDeriv_eq_fderiv, hk.lineDeriv_eq_fderiv, fderiv_mul hf hk,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

lemma bulkEq (f : Cn n → ℂ) (z x : Cn n) :
    bmBulk f z x = (coeffV n)⁻¹ * ∑ j, partialZBar j f x *
      (((-1 : ℂ)^n * rankSign j univ) * bmKernel z univ (univ.erase j) x) := by
  simp only [bmBulk, topCoeff, Finset.sum_apply, Pi.smul_apply, createBar, mem_univ,
    ite_true, card_univ, Fintype.card_fin, smul_eq_mul]

lemma barCut (z x : Cn n) (t : ℝ) (j : Fin n) :
    partialZBar j (χ z t) x = ↑(deriv (cut t) (q z x)) * (x-z) j := by
  have line (a : ℂ) : lineDeriv ℝ (χ z t) x (Pi.single j a) =
      (↑(deriv (cut t) (q z x)) : ℂ) * ((a * conj ((x-z) j) + (x-z) j * conj a).re : ℂ) := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (qpath x z j a)
    have d := (((smooth t).differentiable one_ne_zero _).hasDerivAt.comp 0 h).ofReal_comp.deriv
    unfold lineDeriv
    convert d using 1
    · rfl
    · simp [q, Function.comp_def]
  rw [partialZBar, partialX, partialY, line, line]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

lemma bulkCut (z x : Cn n) (t : ℝ) :
    bmBulk (χ z t) z x = (weight n t (euclideanDist x z) : ℂ) := by
  have v : (coeffV n)⁻¹ * volumeForm n univ univ = 1 := by
    rw [← topCoeff, topVolume]
  rw [bulkEq]
  trans (coeffV n)⁻¹ * ∑ j, (volumeForm n univ univ *
    (2 * (↑(deriv (cut t) (q z x)) : ℂ)) * ((x-z) j * conj ((x-z) j)) /
      ((bmSigma n : ℂ) * Q (x-z)^n))
  · congr 1
    apply sum_congr rfl
    intro j _
    rw [barCut, erasedBar z univ univ j (mem_univ _), card_univ, Fintype.card_fin]
    conv_rhs => rw [← one_mul (volumeForm n univ univ), ← squareSign n j univ]
    ring
  rw [← sum_div, ← mul_sum, ← Q, ← mul_div_assoc, ← mul_assoc, ← mul_assoc, v, one_mul,
    qdist, qeq, weight, euclideanDist]
  push_cast
  rw [pow_mul]

/-- The two terms of d(f χ M) after using closedness and the type of M. -/
lemma derivative (hn : 0 < n) (z x : Cn n) (hx : x ≠ z) (hf : DifferentiableAt ℝ f x)
    (t : ℝ) :
    topEvaluation (fun I J => formD (reg f z t) I J x) =
      χ z t x * bmBulk f z x + weight n t (euclideanDist x z) • f x := by
  have h := (bmClosed hn z x hx univ univ).1
  rw [Complex.real_smul, ← bulkCut, topCoeff, formD_split, Pi.add_apply, Pi.add_apply,
    Pi.add_apply, bulkEq, bulkEq]
  simp only [formDel, formDelBar, formDerivative, Finset.sum_apply, createBar, createZ,
    mem_univ, ite_true, Pi.smul_apply, smul_eq_mul, card_univ, Fintype.card_fin] at h ⊢
  have hz : ∀ j : Fin n, partialZ j (reg f z t (univ.erase j) univ) x = 0 := by
    intro j
    simp [reg, erasedZ hn, partialZ, partialX, partialY, lineDeriv]
  simp only [hz, mul_zero, sum_const_zero, zero_add]
  conv_lhs =>
    rhs
    apply (show ∀ w : ℂ, w = w - (f x * χ z t x) * (∑ j, ((-1 : ℂ)^n * rankSign j univ) * partialZBar j (bmKernel z univ (univ.erase j)) x) from fun w => by rw [h, mul_zero, sub_zero])
  rw [mul_sum, ← sum_sub_distrib]
  simp only [mul_sum, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have hk := (kernelCD hn z univ (univ.erase j) hx).differentiableAt one_ne_zero
  have hc := (χcd z t).differentiable one_ne_zero x
  rw [reg, barMul hf (hc.mul hk), barMul hc hk, Pi.mul_apply]
  ring

lemma bulkInt (hn : 0 < n) (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hf : C1UpToClosure G f) (z : Cn n) : IntegrableOn (bmBulk f z) G := by
  obtain ⟨_,_,h⟩ := bmEstimate hn
  rw [funext (bulkEq f z)]
  apply Integrable.const_mul
  apply integrable_finsetSum
  intro j _
  obtain ⟨a,ha,ea⟩ := derivativeExtension hf (Pi.single j 1)
  obtain ⟨b,hb',eb⟩ := derivativeExtension hf (Pi.single j Complex.I)
  let u := fun x => (a x + Complex.I * b x) / 2
  have hu : ContinuousOn u (closure G) := by unfold u; fun_prop
  have he : Set.EqOn u (partialZBar j f) G := by
    intro x hx
    have hd := (hf.2.1.differentiableOn one_ne_zero x hx).differentiableAt (ho.mem_nhds hx)
    simp [u, ea hx, eb hx, partialZBar, partialX, partialY, hd.lineDeriv_eq_fderiv]
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hu
  have hi : IntegrableOn (bmKernel z univ (univ.erase j)) G :=
    ((h z _ _).1.integrableOn_isCompact hb.isCompact_closure).mono_set subset_closure
  apply (hi.const_mul _).bdd_mul (c := C)
  · exact ((hu.mono subset_closure).congr he.symm).aestronglyMeasurable ho.measurableSet
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  rw [← he hx]
  exact hC x (subset_closure hx)

lemma small (ho : IsOpen G) {z : Cn n} (hz : z ∈ G) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ ∀ x ∉ G, 2*t < euclideanDist x z ^ 2 := by
  obtain ⟨r,hr,h⟩ := Metric.isOpen_iff.mp ho z hz
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < r^2/2 by positivity))] with t ht ht'
  refine ⟨ht, fun x hx => ?_⟩
  have le : r ≤ dist x z := le_of_not_gt (fun h' => hx (h h'))
  rw [dist_eq_norm] at le
  change t < r^2/2 at ht'
  have := le.trans (length_bound (x-z))
  unfold euclideanDist
  nlinarith

lemma cutBound (z x : Cn n) (t : ℝ) : ‖χ z t x‖ ≤ 1 := by
  rw [χ, Complex.norm_real, Real.norm_eq_abs, cut, abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

lemma cutLimit (hn : 0 < n) (z : Cn n) (hi : IntegrableOn (bmBulk f z) G) :
    Tendsto (fun t => ∫ x in G, χ z t x * bmBulk f z x) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x in G, bmBulk f z x)) := by
  let : NeZero n := ⟨hn.ne'⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖bmBulk f z x‖)
  · exact Eventually.of_forall fun t =>
      (χcd z t).continuous.aestronglyMeasurable.mul hi.aestronglyMeasurable
  · exact Eventually.of_forall fun t => Eventually.of_forall fun x =>
      (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (cutBound z x t))
  · exact hi.norm
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne (volume : Measure (Cn n)) z)] with x hx
  apply tendsto_const_nhds.congr'
  have hp : 0 < q z x := by
    rw [qdist]
    exact pow_pos (length_pos (sub_ne_zero.mpr hx)) _
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (half_pos hp))] with t ht hu
  change t < q z x / 2 at hu
  simp [χ, full (show 0 < t from ht) (show 2*t ≤ q z x by linarith)]

lemma avgInt (hn : 0 < n) (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hf : C1UpToClosure G f) (z : Cn n) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun x => weight n t (euclideanDist x z) • f x) G := by
  have hi : Integrable (fun x => weight n t (euclideanDist x z)) := by
    by_contra h
    exact one_ne_zero ((mass hn z ht).symm.trans (integral_undef h))
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hf.1
  exact hi.integrableOn.smul_bdd C ((hf.1.mono subset_closure).aestronglyMeasurable
    ho.measurableSet) ((ae_restrict_mem ho.measurableSet).mono fun x hx => hC x (subset_closure hx))

lemma avgLimit (hn : 0 < n) (ho : IsOpen G) (hb : Bornology.IsBounded G)
    (hf : C1UpToClosure G f) {z : Cn n} (hz : z ∈ G) :
    Tendsto (fun t => ∫ x in G, weight n t (euclideanDist x z) • f x)
      (𝓝[>] (0:ℝ)) (𝓝 (f z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc := hf.1.continuousAt (mem_of_superset (ho.mem_nhds hz) subset_closure)
  obtain ⟨r,hr,h⟩ := Metric.continuousAt_iff.mp hc (ε/2) (half_pos hε)
  filter_upwards [small ho hz, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < r^2/2 by positivity))] with t ht hu
  change t < r^2/2 at hu
  let w := fun x => weight n t (euclideanDist x z)
  have hm : ∫ x in G, w x = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => outside ht.1 (ht.2 x hx))]
    exact mass hn z ht.1
  have hi : IntegrableOn w G := by
    by_contra h'
    exact one_ne_zero (hm.symm.trans (integral_undef h'))
  have he : (∫ x in G, w x • f z) = f z := by rw [integral_smul_const, hm, one_smul]
  rw [dist_eq_norm, ← he, ← integral_sub (avgInt hn ho hb hf z ht.1) (hi.smul_const _)]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (hi.mul_const (ε/2)) _)
  · rw [integral_mul_const, hm, one_mul]
    exact half_lt_self hε
  apply Eventually.of_forall
  intro x
  change ‖w x • f x - w x • f z‖ ≤ w x * _
  by_cases hx : 2*t < euclideanDist x z ^ 2
  · simp [w, outside ht.1 hx]
  have hw := wpos hn ht.1 (euclideanDist x z) (Real.sqrt_nonneg _)
  have hd : dist x z < r := by
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (length_bound _)
    unfold euclideanDist at hx
    nlinarith
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using (h hd).le) hw

lemma faces (ho : IsOpen G) (ha : IsOutwardAtlas G A) {z : Cn n} {t : ℝ}
    (ht : 0 < t) (h : ∀ x ∉ G, 2*t < euclideanDist x z ^ 2) (i : Fin A.count) :
    Set.EqOn (facePullback (A.face i) (reg f z t))
      (facePullback (A.face i) (fun I J x => f x * bmKernel z I J x)) (A.face i).source := by
  intro u hu
  have hx := (ha.1 i).2.2.2.1 (Set.mem_image_of_mem _ hu)
  have he := h _ (show (A.face i).param u ∉ G by
    rw [frontier, ho.interior_eq] at hx
    exact hx.2)
  simp [facePullback, reg, χ, qdist, full ht he.le]

theorem bochnerMartinelli : Expected.bochnerMartinelli := by
  intro n hn G A hg hb ha f hf z hz
  have ho := hg.1
  let : NeZero n := ⟨hn.ne'⟩
  have hi := bulkInt hn ho hb hf z
  refine ⟨hi, ?_, ?_⟩
  · obtain ⟨t,ht,h⟩ := (small ho hz).exists
    intro i
    exact ((stokes hn ho hb ha _ (regC1 hn ho hf z ht)).2.1 i).congr_fun
      (faces ho ha ht h i) (ha.1 i).1.measurableSet
  apply tendsto_nhds_unique (avgLimit hn ho hb hf hz)
  apply (tendsto_const_nhds.sub (cutLimit hn z hi)).congr'
  filter_upwards [small ho hz] with t ht
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  have hc : IntegrableOn (fun x => χ z t x * bmBulk f z x) G :=
    hi.bdd_mul (c := 1) (χcd z t).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x => cutBound z x t)
  rw [← integral_add hc (avgInt hn ho hb hf z ht.1)]
  refine Eq.trans ?_ ((stokes hn ho hb ha _ (regC1 hn ho hf z ht.1)).2.2.symm.trans ?_)
  · apply sum_congr rfl
    intro i _
    exact setIntegral_congr_fun (ha.1 i).1.measurableSet (faces ho ha ht.1 ht.2 i).symm
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet,
      ae_restrict_of_ae (Measure.ae_ne (volume : Measure (Cn n)) z)] with x hx hxz
    exact derivative hn z x hxz ((hf.2.1.differentiableOn one_ne_zero x hx).differentiableAt
      (ho.mem_nhds hx)) t

end FourVolumes.AN05.BM
