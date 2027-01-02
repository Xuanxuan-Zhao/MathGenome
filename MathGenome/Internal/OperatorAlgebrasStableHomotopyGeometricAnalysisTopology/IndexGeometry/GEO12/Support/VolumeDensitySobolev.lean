import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakEmbedding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.VolumeDensitySobolev

noncomputable section
open MeasureTheory Set Module
open scoped ENNReal ContDiff Manifold NNReal
namespace IndexGeometry.GEO12.VolumeLower.LocalEstimate
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem sobolevReal {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f)
    {p : ℝ} (hp : Real.HolderConjugate (finrank ℝ E) p) :
    (∫ x, ‖f x‖ ^ p) ≤ (lintegralPowLePowLIntegralFDerivConst (volume : Measure E) p : ℝ) *
      (∫ x, ‖fderiv ℝ f x‖) ^ p := by
  have hi := (hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (μ := volume) (hs.fderiv ℝ)
  have h := lintegral_pow_le_pow_lintegral_fderiv volume hf hs hp
  rw [← ofReal_integral_norm_eq_lintegral_enorm hi,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.symm.nonneg] at h
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal (by positivity)] at h'
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => by
    exact Real.rpow_nonneg (norm_nonneg (f x)) p)
    ((hf.continuous.norm.rpow_const fun _ => Or.inr hp.symm.nonneg).aestronglyMeasurable)]
  simp_rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.symm.nonneg,
    ofReal_norm]
  exact h'

def cost (f : E → ℝ) (x : E) := ‖f x‖ + ‖fderiv ℝ f x‖

omit [FiniteDimensional ℝ E] in
lemma cost_int {f : E → ℝ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) :
    Integrable (cost f) volume :=
  (hf.continuous.integrable_of_hasCompactSupport hs).norm.add
    ((hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hs.fderiv ℝ)).norm

abbrev Aux := ℝ × ℝ

omit [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  [FiniteDimensional ℝ E] in
lemma deriv_prod {f : E → ℝ} {b : Aux → ℝ} (hf : ContDiff ℝ 1 f) (hb : ContDiff ℝ 1 b)
    (z : E × Aux) :
    ‖fderiv ℝ (fun w : E × Aux => f w.1 * b w.2) z‖ ≤ cost f z.1 * cost b z.2 := by
  have H := (((hf.differentiable one_ne_zero z.1).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ E Aux).hasFDerivAt).mul
    ((hb.differentiable one_ne_zero z.2).hasFDerivAt.comp z
      (ContinuousLinearMap.snd ℝ E Aux).hasFDerivAt)).fderiv
  refine le_trans (le_of_eq (congrArg (fun L : E × Aux →L[ℝ] ℝ => ‖L‖) H)) ?_
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul]
  have hn {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
      (L : A →L[ℝ] ℝ) (P : E × Aux →L[ℝ] A) (hP : ‖P‖ ≤ 1) :
      ‖L.comp P‖ ≤ ‖L‖ := (L.opNorm_comp_le P).trans (mul_le_of_le_one_right (norm_nonneg _) hP)
  refine (add_le_add (mul_le_mul_of_nonneg_left (hn _ _ (ContinuousLinearMap.norm_snd_le ..))
    (norm_nonneg _)) (mul_le_mul_of_nonneg_left (hn _ _ (ContinuousLinearMap.norm_fst_le ..))
    (norm_nonneg _))).trans ?_
  simp only [Function.comp_apply, cost]
  nlinarith [mul_nonneg (norm_nonneg (f z.1)) (norm_nonneg (b z.2)),
    mul_nonneg (norm_nonneg (fderiv ℝ f z.1)) (norm_nonneg (fderiv ℝ b z.2))]

/-- Tensor with a fixed bump on ℝ² so the critical exponent is finite and at most two,
even when the original model has dimension zero or one. -/
theorem euclidean (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] :
    ∃ p C : ℝ, 1 < p ∧ p ≤ 2 ∧ 0 ≤ C ∧ ∀ f : E → ℝ, ContDiff ℝ 1 f →
      HasCompactSupport f → (∫ x, ‖f x‖ ^ p) ≤ C * (∫ x, cost f x) ^ p := by
  have : Measure.IsAddHaarMeasure (volume : Measure Aux) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℝ).prod volume)
    infer_instance
  have : Measure.IsAddHaarMeasure (volume : Measure (E × Aux)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure E).prod (volume : Measure Aux))
    infer_instance
  let n : ℝ := finrank ℝ (E × Aux)
  have hn : 2 ≤ n := by simp [n, Module.finrank_prod]
  let p := Real.conjExponent n
  have hp : Real.HolderConjugate n p := Real.HolderConjugate.conjExponent (by linarith)
  let b : ContDiffBump (0 : Aux) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ 1 b := b.contDiff
  let B := ∫ y, ‖b y‖ ^ p
  have hB : 0 < B := by
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Aux))
      (hb.continuous.norm.rpow_const (fun _ => Or.inr hp.symm.nonneg))
    · apply HasCompactSupport.intro b.hasCompactSupport
      intro y hy
      rw [image_eq_zero_of_notMem_tsupport hy, norm_zero, Real.zero_rpow hp.symm.pos.ne']
    · exact fun _ => Real.rpow_nonneg (norm_nonneg _) _
    · rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le), norm_one, Real.one_rpow]; exact one_ne_zero
  let A : ℝ := lintegralPowLePowLIntegralFDerivConst (volume : Measure (E × Aux)) p
  have hA : 0 ≤ A := NNReal.coe_nonneg _
  have hcost (y : Aux) : 0 ≤ cost b y := by unfold cost; positivity
  have hI : 0 ≤ ∫ y, cost b y := integral_nonneg hcost
  refine ⟨p, A * (∫ y, cost b y)^p / B, hp.symm.lt, ?_, by positivity, ?_⟩
  · nlinarith [hp.sub_one_mul_conj, mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hp.symm.lt.le)]
  intro f hf hs
  let F := fun z : E × Aux => f z.1 * b z.2
  have hF : ContDiff ℝ 1 F := (hf.comp contDiff_fst).mul (hb.comp contDiff_snd)
  have hS : HasCompactSupport F := by
    apply HasCompactSupport.intro (IsCompact.prod hs b.hasCompactSupport)
    intro z hz
    by_cases h : z.1 ∈ tsupport f
    · simp [F, image_eq_zero_of_notMem_tsupport (show z.2 ∉ tsupport b from fun h' => hz ⟨h,h'⟩)]
    · simp [F, image_eq_zero_of_notMem_tsupport h]
  have hi : (∫ z, ‖fderiv ℝ F z‖) ≤ (∫ x, cost f x) * ∫ y, cost b y := by
    rw [← integral_prod_mul]
    exact integral_mono ((hF.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
      (hS.fderiv ℝ)).norm ((cost_int hf hs).mul_prod (cost_int hb b.hasCompactSupport))
      (deriv_prod hf hb)
  have he : (∫ z, ‖F z‖ ^ p) = (∫ x, ‖f x‖ ^ p) * B := by
    simp only [F, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    exact integral_prod_mul (fun x => ‖f x‖ ^ p) (fun y => ‖b y‖ ^ p)
  rw [div_mul_eq_mul_div, le_div_iff₀ hB, ← he]
  refine (sobolevReal hF hS hp).trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hi hp.symm.nonneg) hA).trans ?_)
  rw [Real.mul_rpow (show 0 ≤ ∫ x, cost f x from integral_nonneg fun _ => by unfold cost; positivity) hI]
  exact le_of_eq (by ring)
end
open Geometry RicciFlow Sobolev Filter
open scoped Topology
local instance meas (N : Manifold) : MeasurableSpace N := borel N
local instance borelSpace (N : Manifold) : BorelSpace N := ⟨rfl⟩
variable {M : Manifold} {g : RiemannianMetric M}
theorem gradient_smooth (g : RiemannianMetric M) {z : M → ℝ} (hz : ScalarOn M univ z) :
    VectorFieldOn M univ (Geometry.gradient g z) := by
  let u : Transport.Global M := ⟨z, (SmoothManifolds.mem_globalSmoothAlgebra_iff
    M.presentation z).mpr (fun x =>
      (Support.AtlasComparison.scalars M univ isOpen_univ z).mp hz x (mem_univ x))⟩
  let Y := P202.ScalarData.gradient (Transport.metric g) u
  suffices Geometry.gradient g z = Transport.liftField (M := M) Y by
    rw [this]
    exact Transport.lift_smooth Y
  funext x
  apply Transport.Native.metric_ext g x
  intro i
  rw [Geometry.gradient, Transport.Native.sharp_basis, g.symm,
    ← Transport.derivative_eq isOpen_univ hz (mem_univ x),
    ← Transport.pairing_eq g x]
  have hy : Atlas.tangentEquiv M x (Transport.liftField (M := M) Y x) = Y.val x :=
    LinearEquiv.apply_symm_apply _ _
  rw [hy]
  exact (P202.Geometry.ScalarCalculus.gradient_pairing (Transport.metric g) u x _).symm

theorem gradSq_smooth (g : RiemannianMetric M) {z : M → ℝ} (hz : ScalarOn M univ z) :
    ScalarOn M univ (gradSq g z) :=
  g.smooth _ isOpen_univ _ _ (gradient_smooth g hz) (gradient_smooth g hz)

lemma cs (x : M) (v w : Tangent M x) :
    |g.g x v w| ≤ Real.sqrt (g.g x v v) * Real.sqrt (g.g x w w) := by
  by_cases hv : v = 0
  · simp [hv]
  have ha := g.positive x v hv
  have hn (z : Tangent M x) : 0 ≤ g.g x z z := by
    by_cases h : z = 0
    · simp [h]
    exact (g.positive x z h).le
  have h := hn (g.g x v v • w - g.g x v w • v)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    g.symm x w v] at h
  rw [← Real.sqrt_mul ha.le, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  apply le_of_mul_le_mul_left _ ha
  nlinarith only [h]

def frameCost (g : RiemannianMetric M) (a x : M) : ℝ :=
  ∑ i, Real.sqrt (g.g x (coordField a i x) (coordField a i x))

lemma frame_cont (g : RiemannianMetric M) (a : M) :
    ContinuousOn (frameCost g a) (chart a).source := by
  apply continuousOn_finsetSum
  intro i _
  have h := Transport.Native.extend_smooth a (basis a i)
  exact (g.smooth _ (isOpen_extChartAt_source a) _ _ h h).continuousOn.sqrt

lemma pairing (u : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x v (Geometry.gradient g u x) = d u x v := by
  let L : Tangent M x →ₗ[ℝ] ℝ := LinearMap.flip (g.g x) (Geometry.gradient g u x)
  let R : Tangent M x →ₗ[ℝ] ℝ := (mfderiv M.model 𝓘(ℝ, ℝ) u x).toLinearMap
  have he : L = R := (basis x).ext fun i => Transport.Native.sharp_basis g x (d u x) i
  exact DFunLike.congr_fun he v

/-- Estimate the operator norm using the sum of the lengths of the coordinate fields. -/
lemma derivative (a : M) {u : M → ℝ} (hu : ScalarOn M univ u) {y : Model M}
    (hy : y ∈ interior (chart a).target) :
    ‖fderiv ℝ (u ∘ (chart a).symm) y‖ ≤
      frameCost g a ((chart a).symm y) * Real.sqrt (gradSq g u ((chart a).symm y)) := by
  let c := chart a
  let x := c.symm y
  have hx : x ∈ c.source := c.map_target (interior_subset hy)
  have hc := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt
    (mem_interior_iff_mem_nhds.mp hy)
  have hf := (hu.contMDiffAt (x := x) univ_mem).mdifferentiableAt (by simp)
  have H := mfderiv_comp y hf (hc.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at H
  have hi := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := M.model)
    (x := a) (interior_subset hy)
  rw [mfderivWithin_of_mem_nhds (mem_of_superset (mem_interior_iff_mem_nhds.mp hy)
    (extChartAt_target_subset_range a))] at hi
  let e := Pi.basisFun ℝ (Fin M.dim)
  have he (i : Fin M.dim) : mfderiv 𝓘(ℝ, Model M) M.model c.symm y (e i) = coordField a i x := by
    unfold coordField Geometry.extend components
    symm
    apply (isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mpr
    rw [mfderiv_extChartAt_self]
    exact (DFunLike.congr_fun hi (e i)).symm
  let L := fderiv ℝ (u ∘ c.symm) y
  have hb (i : Fin M.dim) : ‖L (e i)‖ ≤
      Real.sqrt (g.g x (coordField a i x) (coordField a i x)) * Real.sqrt (gradSq g u x) := by
    have hh : L (e i) = d u x (mfderiv 𝓘(ℝ, Model M) M.model c.symm y (e i)) :=
      DFunLike.congr_fun H (e i)
    rw [hh, he, ← pairing (g := g), Real.norm_eq_abs]
    exact cs _ _ _
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold frameCost; positivity)
  intro v
  change ‖L v‖ ≤ frameCost g a x * Real.sqrt (gradSq g u x) * ‖v‖
  conv_lhs => rw [← e.sum_repr v, map_sum]
  unfold frameCost
  rw [Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul (hb i) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)

def weight (V : Volume g) (a : M) (y : Model M) := rho V.density a ((chart a).symm y)

lemma weight_pos (V : Volume g) (a : M) {y : Model M} (hy : y ∈ (chart a).target) :
    0 < weight V a y := WeakEmbedding.rho_positive V.density a _ ((chart a).map_target hy)

lemma weight_cont (V : Volume g) (a : M) : ContinuousOn (weight V a) (chart a).target :=
  (WeakEmbedding.rho_smooth V.density a).continuousOn.comp
    (continuousOn_extChartAt_symm a) (chart a).mapsTo_symm

/-- Restrict the density formula to a measurable part of the chart target. -/
lemma changeVariables (V : Volume g) (a : M) {K : Set (Model M)} (hm : MeasurableSet K)
    (hs : K ⊆ (chart a).target) {F : M → ℝ} (hf : Continuous F) :
    (∫ x in (chart a).source ∩ (chart a) ⁻¹' K, F x ∂V.measure.μ) =
      ∫ y in K, weight V a y * F ((chart a).symm y) := by
  let c := chart a
  let μ := V.measure.μ
  have ho : MeasurableSet c.source := (isOpen_extChartAt_source a).measurableSet
  have hcm : AEMeasurable c (μ.restrict c.source) :=
    (continuousOn_extChartAt a).aemeasurable ho
  have hmap : Measure.map c (μ.restrict (c.source ∩ c ⁻¹' K)) =
      (volume.restrict K).withDensity (fun y => ENNReal.ofReal (weight V a y)) := by
    rw [inter_comm, ← Measure.restrict_restrict' ho, ← Measure.restrict_map_of_aemeasurable hcm hm,
      V.measure.formula a, restrict_withDensity hm, Measure.restrict_restrict_of_subset hs]
    rfl
  have hm' : AEStronglyMeasurable (F ∘ c.symm)
      (Measure.map c (μ.restrict (c.source ∩ c ⁻¹' K))) := by
    rw [inter_comm, ← Measure.restrict_restrict' ho, ← Measure.restrict_map_of_aemeasurable hcm hm]
    exact (hf.comp_continuousOn ((continuousOn_extChartAt_symm a).mono hs)).aestronglyMeasurable hm
  have hm'' : AEMeasurable c (μ.restrict (c.source ∩ c ⁻¹' K)) :=
    hcm.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  have h := integral_map hm'' hm'
  rw [hmap, integral_withDensity_eq_integral_toReal_smul₀ (f := fun y => ENNReal.ofReal (weight V a y)) (μ := volume.restrict K)
    (ENNReal.continuous_ofReal.comp_continuousOn ((weight_cont V a).mono hs) |>.aemeasurable hm)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono (μ := μ)
      (show c.source ∩ c ⁻¹' K ⊆ c.source from inter_subset_left) le_rfl)
      (ae_restrict_mem ho)] with x hx
    simp only [Function.comp_apply, c.left_inv hx]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem hm] with y hy
    rw [ENNReal.toReal_ofReal (weight_pos V a (hs hy)).le]
    rfl

def localized (a : M) (b : ContDiffBump (chart a a)) (u : M → ℝ) : Model M → ℝ :=
  fun y => b y * u ((chart a).symm y)

lemma local_support (a : M) (b : ContDiffBump (chart a a)) (u : M → ℝ) :
    tsupport (localized a b u) ⊆ tsupport b := tsupport_mul_subset_left

lemma inverse_smooth (a : M) {u : M → ℝ} (hu : ScalarOn M univ u) {y : Model M}
    (hy : y ∈ interior (chart a).target) :
    ContDiffAt ℝ 1 (u ∘ (chart a).symm) y := by
  have hc := (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a).contMDiffAt
    (mem_interior_iff_mem_nhds.mp hy)
  exact (contMDiffAt_iff_contDiffAt.mp ((hu.contMDiffAt univ_mem).comp y hc)).of_le (by simp)

lemma local_smooth (a : M) (b : ContDiffBump (chart a a)) (hs : tsupport b ⊆ interior (chart a).target)
    {u : M → ℝ} (hu : ScalarOn M univ u) : ContDiff ℝ 1 (localized a b u) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ tsupport b
  · exact b.contDiffAt.mul (inverse_smooth a hu (hs hy))
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (local_support a b u h))


/-- This continuous coefficient absorbs both the product rule and division by the chart density. -/
def factor (V : Volume g) (a : M) (b : ContDiffBump (chart a a)) (y : Model M) :=
  (1 + ‖fderiv ℝ b y‖ + frameCost g a ((chart a).symm y)) / weight V a y

lemma factor_cont (V : Volume g) (a : M) (b : ContDiffBump (chart a a)) :
    ContinuousOn (factor V a b) (chart a).target := by
  have hb : ContDiff ℝ 1 b := b.contDiff
  exact ((continuous_const.add (hb.continuous_fderiv one_ne_zero).norm).continuousOn.add
    ((frame_cont g a).comp (continuousOn_extChartAt_symm a) (chart a).mapsTo_symm)).div
    (weight_cont V a) (fun y hy => (weight_pos V a hy).ne')

def energy (g : RiemannianMetric M) (u : M → ℝ) (x : M) := u x + Real.sqrt (gradSq g u x)

lemma cost_bound (V : Volume g) (a : M) (b : ContDiffBump (chart a a)) {u : M → ℝ}
    (hu : Normalized V u) {y : Model M} (hy : y ∈ interior (chart a).target) {D : ℝ}
    (hD : factor V a b y ≤ D) :
    cost (localized a b u) y ≤ D * (weight V a y * energy g u ((chart a).symm y)) := by
  let x := (chart a).symm y
  let v := u ∘ (chart a).symm
  have hx : 0 < v y := hu.2.1 x
  have h1 : ‖b y‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_of_nonneg b.nonneg]; exact b.le_one
  have hd := fderiv_mul (𝕜 := ℝ) (c := (b : Model M → ℝ)) (d := v)
    ((show ContDiff ℝ 1 b from b.contDiff).differentiable one_ne_zero y)
    ((inverse_smooth a hu.1 hy).differentiableAt one_ne_zero)
  change ‖b y * v y‖ + ‖fderiv ℝ ((b : Model M → ℝ) * v) y‖ ≤ _
  rw [norm_mul, hd]
  refine (add_le_add (mul_le_of_le_one_left (norm_nonneg _) h1) (norm_add_le _ _)).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs (v y), abs_of_pos hx]
  have hv : ‖b y‖ * ‖fderiv ℝ v y‖ ≤ frameCost g a x * Real.sqrt (gradSq g u x) :=
    (mul_le_of_le_one_left (norm_nonneg _) h1).trans (derivative a hu.1 hy)
  have hfac := (div_le_iff₀ (weight_pos V a (interior_subset hy))).mp hD
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfac
    (show 0 ≤ energy g u x by unfold energy; exact add_nonneg (hu.2.1 x).le (Real.sqrt_nonneg _)))
  have hfr : 0 ≤ frameCost g a x := by unfold frameCost; positivity
  change v y + _ ≤ (1 + ‖fderiv ℝ b y‖ + frameCost g a x) * (v y + Real.sqrt (gradSq g u x))
  nlinarith only [hv, mul_nonneg hfr hx.le, Real.sqrt_nonneg (gradSq g u x),
    mul_nonneg (norm_nonneg (fderiv ℝ b y)) (Real.sqrt_nonneg (gradSq g u x))]

lemma cost_integral [CompactSpace M] (V : Volume g) [IsFiniteMeasure V.measure.μ]
    (a : M) (b : ContDiffBump (chart a a)) (hs : tsupport b ⊆ interior (chart a).target)
    {u : M → ℝ} (hu : Normalized V u) {D : ℝ} (hd : 0 ≤ D)
    (hD : ∀ y ∈ tsupport b, factor V a b y ≤ D) :
    (∫ y, cost (localized a b u) y) ≤ D * (1 + ∫ x, Real.sqrt (gradSq g u x) ∂V.measure.μ) := by
  have hc : Continuous u := continuousOn_univ.mp hu.1.continuousOn
  have hg := (continuousOn_univ.mp (gradSq_smooth g hu.1).continuousOn).sqrt
  have he : Continuous (energy g u) := hc.add hg
  have hi : Integrable (energy g u) V.measure.μ := he.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have ht : tsupport b ⊆ (chart a).target := hs.trans interior_subset
  have hk : IsCompact (tsupport b) := b.hasCompactSupport
  have hw := ((weight_cont V a).mono ht).mul
    (he.comp_continuousOn ((continuousOn_extChartAt_symm a).mono ht))
  have hzero (y : Model M) (hy : y ∉ tsupport b) : cost (localized a b u) y = 0 := by
    have h : y ∉ tsupport (localized a b u) := fun h => hy (local_support a b u h)
    simp [cost, image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hcomp : HasCompactSupport (localized a b u) :=
    HasCompactSupport.intro hk fun _ hy => image_eq_zero_of_notMem_tsupport
      (fun h => hy (local_support a b u h))
  refine (setIntegral_mono_on (cost_int (local_smooth a b hs hu.1) hcomp).integrableOn
    ((hw.integrableOn_compact (μ := volume) hk).const_mul D) hk.measurableSet
    (fun y hy => cost_bound V a b hu (hs hy) (hD y hy))).trans ?_
  rw [integral_const_mul]
  change D * (∫ y in tsupport b, weight V a y * energy g u ((chart a).symm y)) ≤ _
  rw [← changeVariables V a hk.measurableSet ht he]
  apply mul_le_mul_of_nonneg_left _ hd
  refine (integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun x => add_nonneg (hu.2.1 x).le (Real.sqrt_nonneg _)) hi).trans ?_
  rw [integral_add (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), hu.2.2]

open Metric

lemma moment_integral (V : Volume g) (a : M) (b : ContDiffBump (chart a a))
    (hs : tsupport b ⊆ interior (chart a).target) {u : M → ℝ} (hu : Normalized V u)
    {p W : ℝ} (hp : 0 < p) (hw : 0 ≤ W) (hW : ∀ y ∈ tsupport b, weight V a y ≤ W) :
    (∫ x in (chart a).source ∩ (chart a) ⁻¹' ball (chart a a) b.rIn, ‖u x‖ ^ p ∂V.measure.μ) ≤
      W * ∫ y, ‖localized a b u y‖ ^ p := by
  let B := ball (chart a a) b.rIn
  have hB : B ⊆ tsupport b := by
    rw [b.tsupport_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall b.rIn_lt_rOut.le)
  have ht : tsupport b ⊆ (chart a).target := hs.trans interior_subset
  have hk : IsCompact (tsupport b) := b.hasCompactSupport
  have hc : Continuous (fun x => ‖u x‖ ^ p) :=
    (continuousOn_univ.mp hu.1.continuousOn).norm.rpow_const fun _ => Or.inr hp.le
  have hfc := (local_smooth a b hs hu.1).continuous.norm.rpow_const (p := p) fun _ => Or.inr hp.le
  have hi : Integrable (fun y => ‖localized a b u y‖ ^ p) volume := by
    apply hfc.integrable_of_hasCompactSupport
    apply HasCompactSupport.intro hk
    intro y hy
    have h : y ∉ tsupport (localized a b u) := fun h => hy (local_support a b u h)
    simp [image_eq_zero_of_notMem_tsupport h, Real.zero_rpow hp.ne']
  have hl := (((weight_cont V a).mono ht).mul
    (hc.comp_continuousOn ((continuousOn_extChartAt_symm a).mono ht))).integrableOn_compact
      (μ := volume) hk
  rw [changeVariables V a measurableSet_ball (hB.trans ht) hc]
  refine (setIntegral_mono_on (hl.mono_set hB) (hi.const_mul W).integrableOn
    measurableSet_ball ?_).trans ?_
  · intro y hy
    change weight V a y * ‖u ((chart a).symm y)‖ ^ p ≤ W * ‖localized a b u y‖ ^ p
    rw [localized, b.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
    exact mul_le_mul_of_nonneg_right (hW y (hB hy)) (by positivity)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_mono_measure Measure.restrict_le_self
      (Eventually.of_forall fun _ => by positivity) hi) hw

/-- The inner ball controls the moment. The larger compact support controls the cost. -/
lemma patch_bound [CompactSpace M] (hm : Closed M) (V : Volume g) [IsFiniteMeasure V.measure.μ]
    {p A : ℝ} (hp : 1 < p) (hp2 : p ≤ 2) (ha : 0 ≤ A)
    (hA : ∀ f : Model M → ℝ, ContDiff ℝ 1 f → HasCompactSupport f →
      (∫ x, ‖f x‖ ^ p) ≤ A * (∫ x, cost f x) ^ p) (a : M) :
    ∃ (U : Set M) (C : ℝ), IsOpen U ∧ a ∈ U ∧ 0 ≤ C ∧ ∀ u : M → ℝ, Normalized V u →
      (∫ x in U, ‖u x‖ ^ p ∂V.measure.μ) ≤
        C * (1 + (∫ x, Real.sqrt (gradSq g u x) ∂V.measure.μ)^2) := by
  have hbd := ModelWithCorners.Boundaryless.of_boundary_eq_empty hm.2
  have hy : chart a a ∈ interior (chart a).target :=
    ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hy)
  let b : ContDiffBump (chart a a) := ⟨r/2, r, by linarith, by linarith⟩
  have hs : tsupport b ⊆ interior (chart a).target := by rw [b.tsupport_eq]; exact hr'
  have ht := hs.trans interior_subset
  have hk : IsCompact (tsupport b) := b.hasCompactSupport
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn ((factor_cont V a b).mono ht)
  obtain ⟨W,hW⟩ := hk.exists_bound_of_continuousOn ((weight_cont V a).mono ht)
  have hd : 0 ≤ |D| := abs_nonneg _
  have hw : 0 ≤ |W| := abs_nonneg _
  refine ⟨(chart a).source ∩ (chart a) ⁻¹' ball (chart a a) b.rIn, |W| * (A * (|D|^p * 2)),
    (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) isOpen_ball,
    ⟨mem_extChartAt_source a, mem_ball_self b.rIn_pos⟩, by positivity, ?_⟩
  intro u hu
  have hp0 : 0 < p := by linarith
  have h1 := moment_integral V a b hs hu hp0 hw fun y h =>
    (le_abs_self _).trans ((hW y h).trans (le_abs_self _))
  have h2 := cost_integral V a b hs hu hd fun y h =>
    (le_abs_self _).trans ((hD y h).trans (le_abs_self _))
  have hf : HasCompactSupport (localized a b u) :=
    HasCompactSupport.intro hk fun _ hy => image_eq_zero_of_notMem_tsupport
      (fun h => hy (local_support a b u h))
  let t := ∫ x, Real.sqrt (gradSq g u x) ∂V.measure.μ
  have htn : 0 ≤ t := integral_nonneg fun _ => Real.sqrt_nonneg _
  have ht' : (1 + t)^p ≤ 2 * (1 + t^2) := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 1+t) hp2).trans ?_
    rw [Real.rpow_two]
    nlinarith [sq_nonneg (1-t)]
  refine h1.trans ?_
  rw [mul_assoc |W|, mul_assoc A, mul_assoc (|D|^p)]
  apply mul_le_mul_of_nonneg_left _ hw
  refine (hA _ (local_smooth a b hs hu.1) hf).trans (mul_le_mul_of_nonneg_left ?_ ha)
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => by unfold cost; positivity) h2 hp0.le).trans ?_
  rw [Real.mul_rpow hd (show 0 ≤ 1+t by linarith)]
  exact mul_le_mul_of_nonneg_left ht' (by positivity)

lemma cover_integral {μ : Measure M} (U : M → Set M) (ho : ∀ a, IsOpen (U a))
    (s : Finset M) (hs : univ ⊆ ⋃ a ∈ s, U a) {f : M → ℝ} (hi : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂μ) ≤ ∑ a ∈ s, ∫ x in U a, f x ∂μ := by
  classical
  let F := fun a => (U a).indicator f
  have hF (a : M) (_ : a ∈ s) : Integrable (F a) μ := hi.indicator (ho a).measurableSet
  have hb (x : M) : f x ≤ ∑ a ∈ s, F a x := by
    obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    have he : F a x = f x := indicator_of_mem hx _
    exact he.ge.trans (Finset.single_le_sum (f := fun i => F i x)
      (fun i _ => indicator_nonneg (fun y _ => hn y) x) ha)
  refine (integral_mono hi (integrable_finsetSum s hF) hb).trans ?_
  rw [integral_finsetSum s hF]
  exact le_of_eq (Finset.sum_congr rfl (fun i _ => integral_indicator (ho i).measurableSet))

end IndexGeometry.GEO12.VolumeLower.LocalEstimate

namespace IndexGeometry.GEO12.VolumeLower
open Geometry RicciFlow LocalEstimate
attribute [local instance] LocalEstimate.meas LocalEstimate.borelSpace

theorem densitySobolev : Specs.IndexGeometry.GEO12.VolumeLower.densitySobolevType := by
  intro M hm _ g V hμ
  have hcompact := hm.1
  obtain ⟨p,A,hp,hp2,ha,hA⟩ := euclidean (Model M)
  choose U C ho hu hc hb using patch_bound hm V hp hp2 ha hA
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hu x⟩)
  have hC : 0 ≤ ∑ a ∈ s, C a := Finset.sum_nonneg fun a _ => hc a
  refine ⟨p-1, (∑ a ∈ s, C a) + 1, by linarith, by linarith, ?_⟩
  intro u h
  have he (x : M) : u x * (u x)^(p-1) = ‖u x‖ ^ p := by
    rw [Real.norm_eq_abs, abs_of_pos (h.2.1 x), mul_comm,
      ← Real.rpow_add_one (h.2.1 x).ne', sub_add_cancel]
  simp_rw [he]
  have hf : Continuous (fun x => ‖u x‖ ^ p) :=
    (continuousOn_univ.mp h.1.continuousOn).norm.rpow_const fun _ => Or.inr (by linarith)
  refine (cover_integral U ho s hs
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => by positivity)).trans ?_
  refine (Finset.sum_le_sum (fun a _ => hb a u h)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end IndexGeometry.GEO12.VolumeLower
