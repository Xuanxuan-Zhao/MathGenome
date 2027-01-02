import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EntropySobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_03
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Manifold ENNReal Topology
namespace IndexGeometry.GEO12
namespace EntropySobolev
open Geometry RicciFlow EntropyProof HeatIdentity
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
set_option maxHeartbeats 1000000

section Euclidean
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def cost (u : E → ℝ) (x : E) := ‖u x‖ + ‖fderiv ℝ u x‖

lemma cost_nn (u : E → ℝ) (x) : 0 ≤ cost u x := by unfold cost; positivity

lemma cost_cont {u : E → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (cost u) :=
  hu.continuous.norm.add (hu.continuous_fderiv one_ne_zero).norm

lemma cost_supp {u : E → ℝ} (hs : HasCompactSupport u) : HasCompactSupport (cost u) :=
  hs.norm.add (hs.fderiv ℝ).norm

lemma product_bound {u : E → ℝ} {v : F → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (x : E × F) :
    ‖fderiv ℝ (fun y : E × F => u y.1 * v y.2) x‖ ≤ cost u x.1 * cost v x.2 := by
  have d := ((hu.differentiable one_ne_zero x.1).hasFDerivAt.comp x
    (hasFDerivAt_fst (𝕜 := ℝ))).mul
    ((hv.differentiable one_ne_zero x.2).hasFDerivAt.comp x (hasFDerivAt_snd (𝕜 := ℝ)))
  rw [show fderiv ℝ (fun y : E × F => u y.1 * v y.2) x = _ from d.fderiv]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Function.comp_apply]
  have a := (fderiv ℝ u x.1).opNorm_comp_le (ContinuousLinearMap.fst ℝ E F)
  have b := (fderiv ℝ v x.2).opNorm_comp_le (ContinuousLinearMap.snd ℝ E F)
  have a' := a.trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..))
  have b' := b.trans (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ..))
  unfold cost
  nlinarith [mul_le_mul_of_nonneg_left a' (norm_nonneg (v x.2)),
    mul_le_mul_of_nonneg_left b' (norm_nonneg (u x.1)),
    mul_nonneg (norm_nonneg (u x.1)) (norm_nonneg (v x.2)),
    mul_nonneg (norm_nonneg (fderiv ℝ u x.1)) (norm_nonneg (fderiv ℝ v x.2))]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma gns (μ : Measure E) [μ.IsAddHaarMeasure] {u : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hs : HasCompactSupport u) {p : ℝ}
    (hp : Real.HolderConjugate (Module.finrank ℝ E) p) :
    (∫ x, ‖u x‖ ^ p ∂μ) ≤ (lintegralPowLePowLIntegralFDerivConst μ p : ℝ) *
      (∫ x, ‖fderiv ℝ u x‖ ∂μ) ^ p := by
  have hi := (hu.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (μ := μ) (hs.fderiv ℝ)
  have h := lintegral_pow_le_pow_lintegral_fderiv μ hu hs hp
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp.symm.nonneg hi.hasFiniteIntegral.ne)) h
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
    Real.rpow_nonneg (norm_nonneg (u x)) p)
    (hu.continuous.norm.rpow_const (fun _ => Or.inr hp.symm.nonneg)).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x =>
      norm_nonneg (fderiv ℝ u x)) hi.norm.aestronglyMeasurable]
  simpa only [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.symm.nonneg,
    ofReal_norm, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_rpow] using he

/-- Two extra dimensions put every chart in the range of the L¹ Sobolev inequality. -/
abbrev Plane := ℝ × ℝ

lemma euclidean (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ}
    (hp : Real.HolderConjugate (Module.finrank ℝ (E × Plane)) p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : E → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      (∫ x, ‖u x‖ ^ p ∂μ) ≤ C * (∫ x, cost u x ∂μ) ^ p := by
  obtain ⟨v, _, hs, hv, _, hv0⟩ :=
    exists_contDiff_tsupport_subset (n := 1) (univ_mem : (univ : Set Plane) ∈ 𝓝 0)
  change ContDiff ℝ 1 v at hv
  let ν : Measure Plane := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let B := ∫ y, ‖v y‖ ^ p ∂ν
  let A := ∫ y, cost v y ∂ν
  let D : ℝ := lintegralPowLePowLIntegralFDerivConst (μ.prod ν) p
  have hD : 0 ≤ D := NNReal.coe_nonneg _
  have hA : 0 ≤ A := integral_nonneg (cost_nn v)
  have hB : 0 < B := by
    have hc := hv.continuous.norm.rpow_const (p := p) (fun _ => Or.inr hp.symm.nonneg)
    have hk : HasCompactSupport (fun y => ‖v y‖ ^ p) :=
      hs.norm.comp_left (g := fun t : ℝ => t ^ p) (Real.zero_rpow hp.symm.pos.ne')
    exact integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport hk) (fun _ => by dsimp; positivity)
      (x := 0) (by simp [hv0])
  refine ⟨D * A ^ p / B, by positivity, fun u hu ht => ?_⟩
  let w := fun x : E × Plane => u x.1 * v x.2
  have hw : ContDiff ℝ 1 w := (hu.comp contDiff_fst).mul (hv.comp contDiff_snd)
  have hk : HasCompactSupport w := by
    apply HasCompactSupport.intro (ht.isCompact.prod hs.isCompact)
    intro x hx
    by_cases h : x.1 ∈ tsupport u
    · simp [w, image_eq_zero_of_notMem_tsupport (show x.2 ∉ tsupport v from fun q => hx ⟨h,q⟩)]
    · simp [w, image_eq_zero_of_notMem_tsupport h]
  have hi := (cost_cont hu).integrable_of_hasCompactSupport (μ := μ) (cost_supp ht)
  have hj := (cost_cont hv).integrable_of_hasCompactSupport (μ := ν) (cost_supp hs)
  have hb := integral_mono (((hw.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport
    (hk.fderiv ℝ)).norm) (hi.mul_prod hj) (product_bound hu hv)
  rw [integral_prod_mul] at hb
  have h := (gns (μ.prod ν) hw hk hp).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (integral_nonneg (fun _ => norm_nonneg _))
      hb hp.symm.nonneg) hD)
  simp only [w, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)] at h
  rw [integral_prod_mul (fun x => ‖u x‖ ^ p) (fun y => ‖v y‖ ^ p)] at h
  rw [Real.mul_rpow (integral_nonneg (cost_nn u)) hA] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ hB]
  unfold D B
  exact h.trans_eq (by ring)

end Euclidean
open TensorCalculus Transport.Native
variable {M : Manifold} {g : RiemannianMetric M}

lemma metric_nn (g : RiemannianMetric M) (x : M) (v : Tangent M x) :
    0 ≤ g.g x v v := by
  by_cases h : v = 0
  · simp [h]
  exact (g.positive x v h).le

def energy (g : RiemannianMetric M) (z : M → ℝ) (x : M) := z x ^ 2 + gradSq g z x
lemma energy_nn (g : RiemannianMetric M) (z : M → ℝ) (x : M) : 0 ≤ energy g z x :=
  add_nonneg (sq_nonneg _) (metric_nn g x _)

/-- Apply metric positivity to the gradient plus and minus the scaled test vector. -/
lemma square_deriv (g : RiemannianMetric M) {z : M → ℝ} (hz : Sm z) (x : M)
    (v : Tangent M x) :
    ‖d (fun y => z y * z y) x v‖ ≤ (1 + ‖g.g x v v‖) * energy g z x := by
  rw [d_mul (HeatIdentity.diff x hz) (HeatIdentity.diff x hz), ← dual g, Real.norm_eq_abs]
  let w := Geometry.gradient g z x
  have a := metric_nn g x (w - z x • v)
  have b := metric_nn g x (w + z x • v)
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, g.symm x w v] at a b
  unfold energy gradSq
  rw [Real.norm_eq_abs, abs_of_nonneg (metric_nn _ _ _)]
  change |z x * g.g x v w + z x * g.g x v w| ≤ (1 + g.g x v v) * (z x ^ 2 + g.g x w w)
  apply abs_le.mpr
  constructor <;> nlinarith [mul_nonneg (metric_nn g x v) (metric_nn g x w)]

abbrev e (a : M) := extChartAt M.model a

lemma pull_smooth {z : M → ℝ} (hz : Sm z) {a : M} {y : Model M}
    (hy : y ∈ interior (e a).target) : ContDiffAt ℝ 1 (z ∘ (e a).symm) y := by
  have hc := (hz.comp (contMDiffOn_extChartAt_symm (I := M.model) (n := ∞) a)
    (fun _ _ => mem_univ _)).contDiffOn
  exact (hc.contDiffAt (mem_interior_iff_mem_nhds.mp hy)).of_le (by simp)

lemma pull_d {z : M → ℝ} {a : M} {x : M} (hx : x ∈ (e a).source)
    (hy : e a x ∈ interior (e a).target) (hz : Sm z) (i : Fin M.dim) :
    fderiv ℝ (z ∘ (e a).symm) (e a x) (Pi.basisFun ℝ (Fin M.dim) i) =
      d z x (coordField a i x) := by
  have he : z =ᶠ[𝓝 x] (z ∘ (e a).symm) ∘ e a := by
    filter_upwards [(isOpen_extChartAt_source a).mem_nhds hx] with t ht
    simp only [Function.comp_apply, (e a).left_inv ht]
  have hd : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (e a) x :=
    contMDiffAt_extChartAt' (by simpa [e] using hx)
  have h : components a x (coordField a i x) = Pi.basisFun ℝ (Fin M.dim) i :=
    ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm.trans (coord_basis i)
  rw [d_congr he]
  unfold d
  rw [mfderiv_comp x ((pull_smooth hz hy).differentiableAt one_ne_zero).mdifferentiableAt
    (hd.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  change _ = fderiv ℝ (z ∘ (e a).symm) (e a x) (components a x (coordField a i x))
  rw [h]

lemma op_bound (L : Model M →L[ℝ] ℝ) {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ i, ‖L (Pi.basisFun ℝ (Fin M.dim) i)‖ ≤ A) : ‖L‖ ≤ M.dim * A := by
  apply L.opNorm_le_bound (by positivity)
  intro v
  let b := Pi.basisFun ℝ (Fin M.dim)
  calc
    ‖L v‖ = ‖L (∑ i, b.repr v i • b i)‖ := by rw [b.sum_repr]
    _ ≤ ∑ _i : Fin M.dim, ‖v‖ * A := by
      rw [map_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [map_smul, norm_smul, Pi.basisFun_repr]
      exact mul_le_mul (norm_le_pi_norm v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring


def weight (V : Volume g) (a : M) (y : Model M) :=
  Sobolev.rho V.density a ((e a).symm y)

lemma weight_pos (V : Volume g) (a : M) {y} (hy : y ∈ (e a).target) : 0 < weight V a y :=
  rhoPos V a ⟨_, by rw [← extChartAt_source M.model]; exact (e a).map_target hy⟩

lemma weight_cont (V : Volume g) (a : M) : ContinuousOn (weight V a) (e a).target := by
  have hc : ContinuousOn (Sobolev.rho V.density a) (e a).source := by
    rw [e, extChartAt_source, continuousOn_iff_continuous_domRestrict]
    exact rhoCont V a
  exact hc.comp (continuousOn_extChartAt_symm a) (e a).mapsTo_symm

/-- Convert the chart formula for the volume measure into an integral identity. -/
lemma transfer (V : Volume g) (a : M) {H : Model M → ℝ}
    (hc : ContinuousOn H (e a).target)
    (hi : IntegrableOn (H ∘ e a) (e a).source V.measure.μ) :
    IntegrableOn (fun y => weight V a y * H y) (e a).target volume ∧
    (∫ x in (e a).source, H (e a x) ∂V.measure.μ) =
      ∫ y in (e a).target, weight V a y * H y := by
  have ht : MeasurableSet (e a).target := by
    rw [e, extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have hm : AEMeasurable (e a) (V.measure.μ.restrict (e a).source) :=
    (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  let r := fun y => ENNReal.ofReal (weight V a y)
  have hr : AEMeasurable r (volume.restrict (e a).target) :=
    (weight_cont V a).aemeasurable ht |>.ennreal_ofReal
  have he : (fun y => (r y).toReal • H y) =ᵐ[volume.restrict (e a).target]
      fun y => weight V a y * H y := by
    filter_upwards [ae_restrict_mem ht] with y hy
    simp [r, ENNReal.toReal_ofReal (weight_pos V a hy).le]
  have hf : Measure.map (e a) (V.measure.μ.restrict (e a).source) =
      (volume.restrict (e a).target).withDensity r := V.measure.formula a
  have hh : AEStronglyMeasurable H (Measure.map (e a) (V.measure.μ.restrict (e a).source)) := by
    rw [hf]
    exact (hc.aestronglyMeasurable ht).mono_ac (withDensity_absolutelyContinuous _ _)
  have hi' := (integrable_map_measure hh hm).mpr hi
  have h := integral_map hm hh
  rw [hf] at hi' h
  have hfin : ∀ᵐ y ∂volume.restrict (e a).target, r y < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  exact ⟨((integrable_withDensity_iff_integrable_smul₀' hr hfin).mp hi').congr he,
    h.symm.trans ((integral_withDensity_eq_integral_toReal_smul₀ hr hfin H).trans
      (integral_congr_ae he))⟩

def traceBound (g : RiemannianMetric M) (a x : M) :=
  ∑ i, ‖g.g x (coordField a i x) (coordField a i x)‖

lemma trace_cont (g : RiemannianMetric M) (a : M) :
    ContinuousOn (traceBound g a) (e a).source := by
  apply continuousOn_finsetSum
  intro i _
  exact (g.smooth _ (isOpen_extChartAt_source a) _ _ (extend_smooth a (basis a i))
    (extend_smooth a (basis a i))).continuousOn.norm

def localSquare (a : M) (b : Model M → ℝ) (z : M → ℝ) :=
  b * ((fun x => z x * z x) ∘ (e a).symm)

lemma local_smooth {a : M} {b : Model M → ℝ} (hb : ContDiff ℝ 1 b)
    (hs : tsupport b ⊆ interior (e a).target) {z : M → ℝ} (hz : Sm z) :
    ContDiff ℝ 1 (localSquare a b z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y ∈ tsupport b
  · exact hb.contDiffAt.mul (pull_smooth (a := a) (hz.mul hz) (hs hy))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy] with t ht
    simp [localSquare, image_eq_zero_of_notMem_tsupport (show t ∉ tsupport b from ht)]


lemma mul_cost {a : M} {b : Model M → ℝ} (hb : ContDiff ℝ 1 b)
    {z : M → ℝ} (hz : Sm z) {y : Model M} (hy : y ∈ interior (e a).target) :
    cost (localSquare a b z) y ≤ cost b y *
      ((1 + M.dim * (1 + traceBound g a ((e a).symm y))) * energy g z ((e a).symm y)) := by
  let x := (e a).symm y
  let f := (fun t => z t * z t) ∘ (e a).symm
  have ht := interior_subset hy
  have hx : x ∈ (e a).source := (e a).map_target ht
  have he : e a x = y := (e a).right_inv ht
  have hn : 0 ≤ traceBound g a x := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hr := energy_nn g z x
  have hd : ‖fderiv ℝ f y‖ ≤ M.dim * ((1 + traceBound g a x) * energy g z x) := by
    apply op_bound _ (by positivity)
    intro i
    have h := pull_d hx (he.symm ▸ hy) (hz.mul hz) i
    rw [he] at h
    change fderiv ℝ f y _ = _ at h
    rw [h]
    refine (square_deriv g hz x _).trans (mul_le_mul_of_nonneg_right
      (add_le_add_right ?_ _) hr)
    exact Finset.single_le_sum (f := fun j => ‖g.g x (coordField a j x) (coordField a j x)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
  have hf : ‖f y‖ ≤ energy g z x := by
    change ‖z x * z x‖ ≤ z x ^ 2 + gradSq g z x
    rw [← sq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact le_add_of_nonneg_right (metric_nn g x _)
  calc
    _ ≤ cost b y * cost f y := by
      have hff : DifferentiableAt ℝ f y :=
        (pull_smooth (a := a) (hz.mul hz) hy).differentiableAt one_ne_zero
      change ‖b y * f y‖ + ‖fderiv ℝ (b * f) y‖ ≤ _
      rw [fderiv_mul (hb.differentiable one_ne_zero y) hff, norm_mul]
      refine (add_le_add le_rfl (norm_add_le _ _)).trans ?_
      rw [norm_smul, norm_smul]
      unfold cost
      nlinarith [mul_nonneg (norm_nonneg (fderiv ℝ b y)) (norm_nonneg (fderiv ℝ f y))]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((add_le_add hf hd).trans_eq (by dsimp [x]; ring))
      (cost_nn _ _)

lemma local_support {a : M} {b : Model M → ℝ} (z : M → ℝ) :
    tsupport (localSquare a b z) ⊆ tsupport b := by
  apply closure_mono
  intro y hy h
  exact hy (by simp [localSquare, h])

lemma cost_integral (V : Volume g) {a : M} {b : Model M → ℝ} (hb : ContDiff ℝ 1 b)
    (hk : HasCompactSupport b) (hs : tsupport b ⊆ interior (e a).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : M → ℝ, Sm z → Integrable (energy g z) V.measure.μ →
      (∫ y, cost (localSquare a b z) y) ≤ C * ∫ x, energy g z x ∂V.measure.μ := by
  let R := fun y => 1 + (M.dim : ℝ) * (1 + traceBound g a ((e a).symm y))
  have ht : tsupport b ⊆ (e a).target := hs.trans interior_subset
  have hc : ContinuousOn R (e a).target := continuousOn_const.add
    (continuousOn_const.mul (continuousOn_const.add ((trace_cont g a).comp
      (continuousOn_extChartAt_symm a) (e a).mapsTo_symm)))
  obtain ⟨C,hC⟩ := hk.isCompact.exists_bound_of_continuousOn
    ((((cost_cont hb).continuousOn.mul hc).div (weight_cont V a)
      (fun _ hy => (weight_pos V a hy).ne')).mono ht)
  refine ⟨|C|, abs_nonneg _, fun z hz hi => ?_⟩
  let u := localSquare a b z
  have h0 (y) (hy : y ∉ tsupport b) : cost u y = 0 := by
    have h : y ∉ tsupport u := fun h => hy (local_support z h)
    simp [cost, image_eq_zero_of_notMem_tsupport h, fderiv_of_notMem_tsupport ℝ h]
  let H := energy g z ∘ (e a).symm
  have he : Continuous (energy g z) :=
    ((cont hz).pow 2).add (cont (sqSm g hz))
  have heq : EqOn (H ∘ e a) (energy g z) (e a).source := by
    intro x hx
    exact congrArg (energy g z) ((e a).left_inv hx)
  have hm := (isOpen_extChartAt_source (I := M.model) a).measurableSet
  have hi' : IntegrableOn (H ∘ e a) (e a).source V.measure.μ :=
    hi.integrableOn.congr_fun heq.symm hm
  obtain ⟨hw,hw'⟩ := transfer V a (H := H) (he.comp_continuousOn (continuousOn_extChartAt_symm a)) hi'
  have htrans := hw'.symm.trans (setIntegral_congr_fun hm heq)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (e a).target) (fun y hy => h0 y (fun h => hy (ht h)))]
  refine le_trans (setIntegral_mono_of_nonneg (fun _ _ => cost_nn _ _) ?_
    (hw.const_mul |C|)) ?_
  · intro y hy
    by_cases h : y ∈ tsupport b
    · have hh : cost b y * R y / weight V a y ≤ |C| :=
        (le_abs_self _).trans ((hC y h).trans (le_abs_self _))
      have hh' := (div_le_iff₀ (weight_pos V a hy)).mp hh
      refine (mul_cost (g := g) hb hz (hs h)).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hh' (energy_nn _ _ _)
    · rw [h0 y h]
      exact mul_nonneg (abs_nonneg _) (mul_nonneg (weight_pos V a hy).le (energy_nn _ _ _))
  · rw [integral_const_mul, htrans]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
      (Eventually.of_forall (energy_nn _ _))) (abs_nonneg _)

lemma moment (V : Volume g) [IsFiniteMeasure V.measure.μ] {a : M} {b : Model M → ℝ}
    (hb : ContDiff ℝ 1 b) (hk : HasCompactSupport b)
    (hs : tsupport b ⊆ interior (e a).target) {p : ℝ} (hp : 0 < p) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : M → ℝ, Sm z → (∀ x, 0 < z x) →
      (∫ x in (e a).source ∩ {x | 1 < b (e a x)}, z x ^ (2 * p) ∂V.measure.μ) ≤
        D * ∫ y, ‖localSquare a b z y‖ ^ p := by
  have ht : tsupport b ⊆ (e a).target := hs.trans interior_subset
  obtain ⟨D,hD⟩ := hk.isCompact.exists_bound_of_continuousOn ((weight_cont V a).mono ht)
  refine ⟨|D|, abs_nonneg _, fun z hz hpos => ?_⟩
  let u := localSquare a b z
  let H := fun y => ‖u y‖ ^ p
  have hc : Continuous H :=
    (local_smooth hb hs hz).continuous.norm.rpow_const (fun _ => Or.inr hp.le)
  have h0 (y) (hy : y ∉ tsupport b) : H y = 0 := by
    have h : y ∉ tsupport u := fun h => hy (local_support z h)
    simp [H, image_eq_zero_of_notMem_tsupport h, Real.zero_rpow hp.ne']
  have hH : HasCompactSupport H := HasCompactSupport.intro hk.isCompact h0
  have hn (y) : 0 ≤ H y := Real.rpow_nonneg (norm_nonneg _) _
  have hi : IntegrableOn (H ∘ e a) (e a).source V.measure.μ := by
    obtain ⟨A,hA⟩ := (hH.isCompact_range hc).exists_bound_of_continuousOn continuousOn_id
    apply (integrable_const A).mono'
      ((hc.comp_continuousOn (continuousOn_extChartAt a)).aestronglyMeasurable
        (isOpen_extChartAt_source a).measurableSet)
    exact Eventually.of_forall fun x => hA _ (mem_range_self _)
  have hI := hc.integrable_of_hasCompactSupport (μ := volume) hH
  obtain ⟨_,htrans⟩ := transfer V a hc.continuousOn hi
  refine le_trans (setIntegral_mono_of_nonneg
    (fun x _ => Real.rpow_nonneg (hpos x).le _) ?_ (hi.mono_set inter_subset_left)) ?_
  · intro x hx
    change z x ^ (2 * p) ≤ ‖b (e a x) *
      (z ((e a).symm (e a x)) * z ((e a).symm (e a x)))‖ ^ p
    rw [(e a).left_inv hx.1, Real.rpow_mul (hpos x).le, Real.rpow_two]
    apply Real.rpow_le_rpow (sq_nonneg _) _ hp.le
    rw [← sq, Real.norm_eq_abs]
    exact (le_mul_of_one_le_left (sq_nonneg _) (le_of_lt hx.2)).trans (le_abs_self _)
  · refine (setIntegral_mono_set hi (Eventually.of_forall fun x => hn (e a x))
      (Eventually.of_forall fun x hx => hx.1)).trans (htrans.le.trans ?_)
    refine le_trans (setIntegral_mono_of_nonneg
      (fun y hy => mul_nonneg (weight_pos V a hy).le (hn y)) ?_
      ((hI.const_mul |D|).integrableOn)) ?_
    · intro y hy
      by_cases h : y ∈ tsupport b
      · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hD y h).trans
          (le_abs_self _))) (hn y)
      · simp only [h0 y h, mul_zero, le_refl]
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hI (Eventually.of_forall hn)) (abs_nonneg _)

/-- A cutoff larger than one on a neighborhood bounds the full moment there. -/
lemma local_estimate (hM : Closed M) (V : Volume g) [IsFiniteMeasure V.measure.μ]
    {p : ℝ} (hp : Real.HolderConjugate (Module.finrank ℝ (Model M × Plane)) p)
    (a : M) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ z : M → ℝ, Sm z → (∀ x, 0 < z x) → Integrable (energy g z) V.measure.μ →
        (∫ x in U, z x ^ (2 * p) ∂V.measure.μ) ≤
          C * (∫ x, energy g z x ∂V.measure.μ) ^ p := by
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hM.2
  have hy : e a a ∈ interior (e a).target :=
    ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint
  obtain ⟨f,hf,hk,hc,_,h1⟩ := exists_contDiff_tsupport_subset (n := 1)
    (isOpen_interior.mem_nhds hy)
  let b := fun y => 2 * f y
  have hb : ContDiff ℝ 1 b := contDiff_const.mul hc
  have hb' : HasCompactSupport b := hk.mono (fun y h he => h (by simp [b, he]))
  have hs : tsupport b ⊆ interior (e a).target :=
    Subset.trans (closure_mono (show Function.support b ⊆ Function.support f from
      fun y h he => h (by simp [b, he]))) hf
  obtain ⟨A,hA,he⟩ := euclidean volume hp
  obtain ⟨B,hB,hcost⟩ := cost_integral V hb hb' hs
  obtain ⟨D,hD,hpow⟩ := moment V hb hb' hs hp.symm.pos
  refine ⟨(e a).source ∩ {x | 1 < b (e a x)}, ?_, ⟨mem_extChartAt_source a, ?_⟩,
    D * (A * B ^ p), by positivity, fun z hz hpos hi => ?_⟩
  · exact (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a)
      (isOpen_lt (continuous_const (y := (1 : ℝ))) hb.continuous)
  · change 1 < 2 * f (e a a)
    rw [h1]
    norm_num
  · have hu : HasCompactSupport (localSquare a b z) :=
      hb'.isCompact.of_isClosed_subset isClosed_closure (local_support z)
    refine (hpow z hz hpos).trans ?_
    have h := (he _ (local_smooth hb hs hz) hu).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (integral_nonneg (cost_nn _))
        (hcost z hz hi) hp.symm.nonneg) hA)
    rw [Real.mul_rpow hB (integral_nonneg (energy_nn _ _))] at h
    exact (mul_le_mul_of_nonneg_left h hD).trans_eq (by ring)

lemma cover_bound [CompactSpace M] {μ : Measure M} {f : M → ℝ}
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    (U : M → Set M) (ho : ∀ a, IsOpen (U a)) (s : Finset M)
    (hs : (univ : Set M) ⊆ ⋃ a ∈ s, U a) :
    (∫ x, f x ∂μ) ≤ ∑ a ∈ s, ∫ x in U a, f x ∂μ := by
  classical
  let F := fun a => (U a).indicator f
  have hi (a) (_ : a ∈ s) : Integrable (F a) μ := hf.indicator (ho a).measurableSet
  calc
    _ ≤ ∫ x, ∑ a ∈ s, F a x ∂μ := by
      apply integral_mono hf (integrable_finsetSum _ hi)
      intro x
      obtain ⟨a,ha,hx⟩ := mem_iUnion₂.mp (hs (mem_univ x))
      exact (indicator_of_mem hx f).symm.le.trans (Finset.single_le_sum
        (f := fun a => F a x) (fun a _ => indicator_nonneg (fun y _ => hn y) _) ha)
    _ = _ := by
      rw [integral_finsetSum _ hi]
      exact Finset.sum_congr rfl fun a _ => integral_indicator (ho a).measurableSet

end EntropySobolev
open EntropySobolev Geometry RicciFlow EntropyProof HeatIdentity

theorem entropySobolev : Specs.IndexGeometry.GEO12.entropySobolev := by
  intro N _ hn g V
  letI : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : CompactSpace N := hn.1
  let : IsFiniteMeasure V.measure.μ := (measureFacts N hn g V).1
  let n : ℝ := Module.finrank ℝ (Model N × Plane)
  have hdim : 1 < n := by
    simp [n, Module.finrank_prod]
    <;> linarith [Nat.cast_nonneg (α := ℝ) N.dim]
  let p := Real.conjExponent n
  have hp : Real.HolderConjugate n p := .conjExponent hdim
  have h1 : 1 < p := (Real.holderConjugate_iff.mp hp.symm).1
  choose U ho ha hC using local_estimate hn V hp
  choose C hc hlocal using hC
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x,ha x⟩)
  have hsum := Finset.sum_nonneg (s := s) (fun a _ => hc a)
  refine ⟨p - 1, 1 + ∑ a ∈ s, C a, sub_pos.mpr h1, by positivity, ?_⟩
  intro z hz hpos hnorm
  rw [show 1 + (p - 1) = p by ring]
  have int {f : N → ℝ} (hf : Continuous f) : Integrable f V.measure.μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hz2 : Integrable (fun x => z x ^ 2) V.measure.μ := int ((cont hz).pow 2)
  have hg := int (cont (sqSm g hz))
  have hi : Integrable (energy g z) V.measure.μ := hz2.add hg
  have hE : (∫ x, energy g z x ∂V.measure.μ) ≤
      1 + 4 * ∫ x, gradSq g z x ∂V.measure.μ := by
    unfold energy
    rw [integral_add hz2 hg, hnorm]
    have hn' : 0 ≤ ∫ x, gradSq g z x ∂V.measure.μ :=
      integral_nonneg fun x => metric_nn g x _
    linarith
  have hm := int ((cont hz).rpow_const (p := 2 * p) (fun x => Or.inl (hpos x).ne'))
  refine (cover_bound hm (fun x => Real.rpow_nonneg (hpos x).le _) U ho s hs).trans ?_
  refine (Finset.sum_le_sum (fun a _ => hlocal a z hz hpos hi)).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (Real.rpow_le_rpow (integral_nonneg (energy_nn g z)) hE hp.symm.nonneg)
    (Real.rpow_nonneg (integral_nonneg (energy_nn g z)) _) (by positivity)

end IndexGeometry.GEO12
