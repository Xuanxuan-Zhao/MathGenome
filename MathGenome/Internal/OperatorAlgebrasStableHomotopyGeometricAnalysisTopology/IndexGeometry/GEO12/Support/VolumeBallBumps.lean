import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Topology.TietzeExtension
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.VolumeBallBumps
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter
namespace IndexGeometry.GEO12.VolumeLower
open _root_.IndexGeometry.GEO12.Geometry RicciFlow
open P202.CompleteExponentialData P202.Geometry.CompleteExponentialMinimizers

variable {M : Manifold} {g : RiemannianMetric M}

private theorem gradient_clip {z : M → ℝ} (hz : ScalarOn M univ z)
    (x : M) {φ : ℝ → ℝ} {a : ℝ} (ha : HasDerivAt φ a (z x)) :
    gradient g (φ ∘ z) x = a • gradient g z x := by
  have hd : MDifferentiableAt M.model 𝓘(ℝ,ℝ) z x :=
    (hz.contMDiffAt (isOpen_univ.mem_nhds (mem_univ x))).mdifferentiableAt (by simp)
  have hp : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) φ (z x) :=
    mdifferentiableAt_iff_differentiableAt.mpr ha.differentiableAt
  have he (v : Tangent M x) : d (φ ∘ z) x v = a * d z x v := by
    unfold d
    rw [mfderiv_comp x hp hd, mfderiv_eq_fderiv]
    change fderiv ℝ φ (z x) (d z x v) = a * d z x v
    rw [fderiv_eq_deriv_mul, ha.deriv]
  unfold Geometry.gradient sharp
  simp only [he, Finset.smul_sum, smul_smul, mul_left_comm]

/- Approximating the unscaled distance lets us use the same derivative bound at every radius. -/
def SmoothApproximation : Prop :=
  ∀ (M : Manifold), Closed M → ∀ (g : RiemannianMetric M) (f : M → ℝ),
    Continuous f → (∀ y z, ENNReal.ofReal |f y - f z| ≤ distance g y z) →
    ∀ ε : ℝ, 0 < ε → ∃ u : M → ℝ, ScalarOn M univ u ∧
      (∀ y, |u y - f y| ≤ ε) ∧ ∀ y, gradSq g u y ≤ 9

/- Clip at radii 5/8 and 7/8 after scaling. At zeros the derivative vanishes by nonnegativity. -/
set_option maxHeartbeats 800000 in
theorem bumps_of_approximation (approximation : SmoothApproximation) :
    Specs.IndexGeometry.GEO12.VolumeLower.ballBumpsOfDistance := by
  intro n
  let b : ContDiffBump (0 : ℝ) := ⟨5/8, 7/8, by norm_num, by norm_num⟩
  have hb : ContDiff ℝ ∞ b := b.contDiff
  obtain ⟨C,hC⟩ := (hb.continuous_deriv (by simp)).bounded_above_of_compact_support
    b.hasCompactSupport.deriv
  refine ⟨36*C ^ 2, by positivity, ?_⟩
  intro M _ hm hc g h r hr x s
  obtain ⟨S,m,he⟩ := h
  let f : M → ℝ := lengthDistance m x
  have hf : Continuous f := (lengthDistance_continuous m).comp
    (continuous_const.prodMk continuous_id)
  have hl (y z : M) : ENNReal.ofReal |f y - f z| ≤ distance g y z := by
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    have h₁ := lengthDistance_triangle m x z y
    rw [lengthDistance_comm m z y] at h₁
    unfold f
    exact abs_le.mpr ⟨by linarith [lengthDistance_triangle m x y z], by linarith⟩
  obtain ⟨u,hu,heps,hg⟩ := approximation M hm g f hf hl (r/8) (by positivity)
  let φ : ℝ → ℝ := fun t => b (t/r)
  have hd (t : ℝ) : HasDerivAt φ (deriv b (t/r) / r) t := by
    simpa [φ, Function.comp_def, div_eq_mul_inv] using
      ((hb.differentiable (by simp) (t/r)).hasDerivAt.comp t
        ((hasDerivAt_id' t).div_const r))
  have hzero (y : M) (hy : y ∉ s) : b (u y/r) = 0 := by
    change ¬ distance g x y < ENNReal.ofReal r at hy
    rw [he, ENNReal.ofReal_lt_ofReal_iff hr, not_lt] at hy
    change r ≤ f y at hy
    apply b.zero_of_le_dist
    rw [Real.dist_eq, sub_zero]
    exact le_trans (show 7/8 ≤ u y/r from (le_div_iff₀ hr).mpr
      (by linarith [(abs_le.mp (heps y)).1])) (le_abs_self _)
  refine ⟨φ ∘ u, ?_, fun y => b.nonneg, hzero, ?_, ?_⟩
  · have hp : ContDiff ℝ ∞ φ := hb.comp (contDiff_id.div_const r)
    exact ((contMDiff_iff_contDiff.mpr hp).comp (contMDiffOn_univ.mp hu)).contMDiffOn
  · intro y hy
    rw [he, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hy
    change f y < r/2 at hy
    apply b.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    change |u y/r| ≤ 5/8
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_le]
    have hn : 0 ≤ f y := lengthDistance_nonneg m x y
    constructor <;> linarith [(abs_le.mp (heps y)).1, (abs_le.mp (heps y)).2]
  · intro y
    unfold gradSq
    rw [gradient_clip hu y (hd _), map_smul, map_smul, LinearMap.smul_apply,
      smul_eq_mul, smul_eq_mul]
    by_cases hy : y ∈ s
    · rw [indicator_of_mem hy]
      have hC' := hC (u y/r)
      rw [Real.norm_eq_abs] at hC'
      calc
        _ = 4 * (deriv b (u y/r))^2 * gradSq g u y := by
          unfold gradSq
          field_simp
        _ ≤ 4 * C ^ 2 * 9 := by
          apply le_trans (mul_le_mul_of_nonneg_left (hg y) (by positivity))
          gcongr 4 * ?_ * 9
          exact sq_le_sq.mpr (hC'.trans (le_abs_self _))
        _ = _ := by ring
    · have hmin : IsLocalMin b (u y/r) :=
        Eventually.of_forall fun z => (hzero y hy).le.trans b.nonneg
      rw [indicator_of_notMem hy, hmin.deriv_eq_zero]
      simp

namespace Smoothing
open VectorField
variable {x : M} {u f : M → ℝ}

def speed (g : RiemannianMetric M) (x : M) (v : Tangent M x) :=
  Real.sqrt (g.g x v v)

theorem pos (g : RiemannianMetric M) (x : M) (v : Tangent M x) : 0 ≤ g.g x v v := by
  by_cases h : v = 0
  · simp [h]
  exact (g.positive x v h).le

theorem dual (g : RiemannianMetric M) (u : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x v (gradient g u x) = d u x v := by
  have he : g.g x (gradient g u x) = (mvfderiv M.model u x).toLinearMap := by
    apply (basis x).ext
    intro i
    rw [g.symm]
    exact Transport.Native.sharp_basis g x (d u x) i
  rw [g.symm, he]
  rfl

theorem bound (g : RiemannianMetric M) (u : M → ℝ) (x : M) (v : Tangent M x) :
    |d u x v| ≤ Real.sqrt (gradSq g u x) * speed g x v := by
  by_cases h : v = 0
  · subst v
    rw [← dual g]
    simp [speed]
  have hp := g.positive x v h
  have hh := pos g x (g.g x v v • gradient g u x - d u x v • v)
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    g.symm x (gradient g u x) v, dual g u x v] at hh
  unfold speed
  rw [← Real.sqrt_mul (show 0 ≤ gradSq g u x from pos g x _)]
  apply Real.le_sqrt_of_sq_le
  · rw [sq_abs]
    unfold gradSq
    apply le_of_mul_le_mul_left _ hp
    nlinarith only [hh]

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

theorem bounded [CompactSpace M] (g : RiemannianMetric M) (hu : ScalarOn M univ u) :
    ∃ C : ℝ, 0 < C ∧ ∀ x v, |d u x v| ≤ C * speed g x v := by
  have hgrad := gradient_smooth g hu
  have hc : Continuous (fun x => Real.sqrt (gradSq g u x)) :=
    (continuousOn_univ.mp (g.smooth _ isOpen_univ _ _ hgrad hgrad).continuousOn).sqrt
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 1, by positivity, fun x v => (bound g u x v).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hC x (mem_univ x) :
    |Real.sqrt (gradSq g u x)| ≤ C).trans (le_max_left _ _))

structure Good (g : RiemannianMetric M) (f u : M → ℝ) (ε K : ℝ) (x : M) : Prop where
  smooth : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ u x
  close : |u x - f x| ≤ ε
  deriv : ∀ v, |d u x v| ≤ K * speed g x v

def ApproxOn (g : RiemannianMetric M) (f : M → ℝ) (s : Set M) :=
  ∀ ε : ℝ, 0 < ε → ∀ K : ℝ, 2 < K → ∃ u : M → ℝ, ∀ x ∈ s, Good g f u ε K x

variable {w a : M → ℝ} {ε δ K L C : ℝ}

theorem Good.transfer (hu : Good g f u δ L x) (he : w =ᶠ[𝓝 x] u)
    (hδ : δ ≤ ε) (hL : L ≤ K) : Good g f w ε K x := by
  refine ⟨hu.smooth.congr_of_eventuallyEq he, he.eq_of_nhds.symm ▸ hu.close.trans hδ, ?_⟩
  intro v
  have hd : d w x v = d u x v := by
    unfold d
    rw [he.mfderiv_eq]
    rfl
  rw [hd]
  exact (hu.deriv v).trans (mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _))

private theorem avg {a b c D : ℝ} (hc : c ∈ Icc (0 : ℝ) 1)
    (ha : |a| ≤ D) (hb : |b| ≤ D) : |a + c*(b-a)| ≤ D := by
  rw [show a+c*(b-a) = (1-c)*a+c*b by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hc.1, abs_of_nonneg (sub_nonneg.mpr hc.2)]
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hc.2),
    mul_le_mul_of_nonneg_left hb hc.1]

set_option maxHeartbeats 500000 in
theorem Good.blend (hu : Good g f u δ L x) (hw : Good g f w δ L x)
    (ha : ContMDiffAt M.model 𝓘(ℝ, ℝ) ∞ a x) (hac : a x ∈ Icc (0 : ℝ) 1)
    (had : ∀ v, |d a x v| ≤ C * speed g x v) (hδ : δ ≤ ε)
    (hL : L + 2*δ*C ≤ K) : Good g f (u + a * (w-u)) ε K x := by
  refine ⟨hu.smooth.add (ha.mul (hw.smooth.sub hu.smooth)), ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
    convert (avg hac hu.close hw.close).trans hδ using 2
    ring
  intro v
  have du := hu.smooth.mdifferentiableAt (by simp)
  have dw := hw.smooth.mdifferentiableAt (by simp)
  have da := ha.mdifferentiableAt (by simp)
  have eq : d (u + a * (w-u)) x v =
      (d u x v + a x * (d w x v - d u x v)) + (w x - u x) * d a x v := by
    change mvfderiv M.model (u + a * (w-u)) x v = _
    rw [mvfderiv_add du (da.mul (dw.sub du)), mvfderiv_mul da (dw.sub du),
      mvfderiv_sub dw du]
    simp only [add_apply, sub_apply,
      smul_apply, Pi.sub_apply, smul_eq_mul, add_assoc]
    rfl
  rw [eq]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  have hw' : |w x - u x| ≤ 2*δ := by
    rw [show w x-u x = (w x-f x) - (u x-f x) by ring]
    exact (abs_sub _ _).trans (by linarith [hu.close, hw.close])
  apply (add_le_add (avg hac (hu.deriv v) (hw.deriv v))
    (mul_le_mul hw' (had v) (abs_nonneg _) ((abs_nonneg _).trans hw'))).trans
  convert mul_le_mul_of_nonneg_right hL (show 0 ≤ speed g x v from Real.sqrt_nonneg _) using 1
  ring

def Near (g : RiemannianMetric M) (f : M → ℝ) (s : Set M) :=
  ∃ U : Set M, IsOpen U ∧ closure s ⊆ U ∧ ApproxOn g f U

/- Join the two approximants by a smooth weight. Choose the approximation tolerance after bounding the differential of the weight. -/
set_option maxHeartbeats 800000 in
theorem Near.union [CompactSpace M] {s t : Set M} (hs : Near g f s) (ht : Near g f t) :
    Near g f (s ∪ t) := by
  obtain ⟨U,hU,hsU,hu⟩ := hs
  obtain ⟨V,hV,htV,hv⟩ := ht
  let A := closure (s ∪ t)
  have hA : IsClosed A := isClosed_closure
  have hsub : A ⊆ U ∪ V := by
    unfold A
    rw [closure_union]
    exact union_subset_union hsU htV
  have hdis : Disjoint (A \ V) (A \ U) := by
    rw [disjoint_left]
    exact fun x hx hy => (hsub hx.1).elim hy.2 hx.2
  obtain ⟨a,ha,hb,hc⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (hA.inter hV.isClosed_compl) (hA.inter hU.isClosed_compl) hdis (n := ⊤)
  obtain ⟨C,hC,hD⟩ := bounded g (u := a) a.contMDiff.contMDiffOn
  let W := (U ∩ V) ∪ (U ∩ interior {x | a x = 0}) ∪ (V ∩ interior {x | a x = 1})
  refine ⟨W, ((hU.inter hV).union (hU.inter isOpen_interior)).union
    (hV.inter isOpen_interior), ?_, ?_⟩
  · intro x hx
    by_cases hvx : x ∈ V
    · by_cases hux : x ∈ U
      · exact Or.inl (Or.inl ⟨hux,hvx⟩)
      exact Or.inr ⟨hvx, mem_interior_iff_mem_nhds.mpr
        (eventually_nhdsSet_iff_forall.mp hb x ⟨hx,hux⟩)⟩
    exact Or.inl (Or.inr ⟨(hsub hx).resolve_right hvx, mem_interior_iff_mem_nhds.mpr
      (eventually_nhdsSet_iff_forall.mp ha x ⟨hx,hvx⟩)⟩)
  intro ε hε K hK
  let L := (2 + K)/2
  have hl : 2 < L := by unfold L; linarith
  have hk : L < K := by unfold L; linarith
  let δ := min ε ((K-L)/(2*C))
  have hd : 0 < δ := by unfold δ; exact lt_min hε (div_pos (sub_pos.mpr hk) (by positivity))
  have hd' : δ ≤ ε := min_le_left _ _
  have hle : L + 2*δ*C ≤ K := by
    have hh : δ ≤ (K-L)/(2*C) := min_le_right _ _
    linarith [(le_div_iff₀ (by positivity : 0 < 2*C)).mp hh]
  obtain ⟨u,hu'⟩ := hu δ hd L hl
  obtain ⟨v,hv'⟩ := hv δ hd L hl
  refine ⟨u + (a : M → ℝ) * (v-u), ?_⟩
  rintro x ((⟨hx,hy⟩|⟨hx,hy⟩)|⟨hx,hy⟩)
  · exact (hu' x hx).blend (hv' x hy) (a.contMDiff x) (hc x) (hD x) hd' hle
  · apply (hu' x hx).transfer _ hd' hk.le
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with y he
    change a y = 0 at he
    simp [he]
  · apply (hv' x hx).transfer _ hd' hk.le
    filter_upwards [mem_interior_iff_mem_nhds.mp hy] with y he
    change a y = 1 at he
    simp [he]

theorem globalize [CompactSpace M]
    (h : ∀ x : M, ∃ U ∈ 𝓝 x, ApproxOn g f U) : ApproxOn g f univ := by
  have hh : Near g f univ := by
    refine isCompact_univ.induction_on (p := Near g f) ?_ ?_ ?_ ?_
    · exact ⟨∅,isOpen_empty,by simp, fun _ _ _ _ => ⟨0,fun _ h => h.elim⟩⟩
    · rintro s t hst ⟨U,hU,ht,happ⟩
      exact ⟨U,hU,(closure_mono hst).trans ht,happ⟩
    · exact fun _ _ => Near.union
    · intro x _
      obtain ⟨U,hU,ha⟩ := h x
      obtain ⟨s,hs,hsc,hsub⟩ := exists_mem_nhds_isClosed_subset (mem_interior_iff_mem_nhds.mp
        (show x ∈ interior (interior U) by rw [interior_interior]; exact mem_interior_iff_mem_nhds.mpr hU))
      refine ⟨s,mem_nhdsWithin_of_mem_nhds hs,interior U,isOpen_interior,
        by rwa [hsc.closure_eq],?_⟩
      intro ε he K hk
      obtain ⟨u,hu⟩ := ha ε he K hk
      exact ⟨u,fun y hy => hu y (interior_subset hy)⟩
  obtain ⟨U,_,hs,ha⟩ := hh
  rwa [show U = univ from univ_subset_iff.mp (subset_closure.trans hs)] at ha

theorem of_local (h : ∀ (M : Manifold), Closed M → ∀ (g : RiemannianMetric M)
    (f : M → ℝ), Continuous f → (∀ y z, ENNReal.ofReal |f y - f z| ≤ distance g y z) →
    ∀ x : M, ∃ U ∈ 𝓝 x, ApproxOn g f U) : SmoothApproximation := by
  intro M hm g f hf hl ε he
  let := hm.1
  obtain ⟨u,hu⟩ := globalize (h M hm g f hf hl) ε he 3 (by norm_num)
  refine ⟨u,fun x hx => (hu x hx).smooth.contMDiffWithinAt,
    fun y => (hu y (mem_univ _)).close,?_⟩
  intro y
  have hd := (hu y (mem_univ _)).deriv (gradient g u y)
  rw [← dual g, speed, abs_of_nonneg (pos g y _)] at hd
  unfold gradSq
  nlinarith [Real.sq_sqrt (pos g y (gradient g u y)),
    sq_nonneg (Real.sqrt (g.g y (gradient g u y) (gradient g u y)) - 3)]

open MeasureTheory Metric
open scoped Convolution
open ContinuousLinearMap (lsmul)
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/- Convolution preserves bounds along each line. Only increments inside the closed ball are needed, since the kernel is supported in a smaller ball. -/
set_option maxHeartbeats 800000 in
theorem mollify {p : E} {R : ℝ} (hR : 0 < R) {F : E → ℝ}
    (hf : ContinuousOn F (closedBall p R)) (hε : 0 < ε) :
    ∃ H : E → ℝ, ContDiff ℝ ∞ H ∧ ∀ z ∈ ball p (R/3),
    |H z - F z| ≤ ε ∧ ∀ (v : E) (D : ℝ), 0 ≤ D →
    (∀ y ∈ closedBall p R, ∀ t : ℝ, y + t • v ∈ closedBall p R →
      |F (y+t • v) - F y| ≤ D * |t|) →
    |fderiv ℝ H z v| ≤ D := by
  obtain ⟨G,hG⟩ := ContinuousMap.exists_restrict_eq isClosed_closedBall
    (⟨_, continuousOn_iff_continuous_domRestrict.mp hf⟩ : C(↥(closedBall p R), ℝ))
  have he (y : E) (hy : y ∈ closedBall p R) : G y = F y :=
    DFunLike.congr_fun hG ⟨y,hy⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall p R).uniformContinuousOn_of_continuous hf) ε hε
  let r := min δ (R/3)
  have hr : 0 < r := by unfold r; positivity
  let b : ContDiffBump (0 : E) := ⟨r/2,r,by positivity,by linarith⟩
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let H := b.normed volume ⋆[L,volume] (G : E → ℝ)
  have hg : LocallyIntegrable G volume := G.continuous.locallyIntegrable
  have hH : ContDiff ℝ ∞ H :=
    b.hasCompactSupport_normed.contDiff_convolution_left L b.contDiff_normed hg
  have hi := (b.hasCompactSupport_normed (μ := volume)).convolutionExists_left L b.continuous_normed hg
  refine ⟨H,hH,?_⟩
  intro z hz
  have hz' := mem_ball.mp hz
  have hzR : z ∈ closedBall p R := mem_closedBall.mpr (by linarith)
  have hys (y : E) (hy : y ∈ ball z b.rOut) : dist y p < R/3 + R/3 := by
    have hyr : dist y z < R/3 := (mem_ball.mp hy).trans_le (min_le_right δ _)
    exact (dist_triangle y z p).trans_lt (add_lt_add hyr hz')
  constructor
  · rw [← he z hzR, ← Real.dist_eq]
    apply ContDiffBump.dist_normed_convolution_le (φ := b) G.continuous.aestronglyMeasurable
    intro y hy
    have hyR : y ∈ closedBall p R := mem_closedBall.mpr (by linarith [hys y hy])
    rw [he y hyR, he z hzR]
    exact (hd y hyR z hzR ((mem_ball.mp hy).trans_le (min_le_left _ _))).le
  intro v D hD h
  have hline : HasDerivAt (fun t : ℝ => H (z+t • v)) (fderiv ℝ H z v) 0 :=
    (hH.differentiable (by simp) z).hasFDerivAt.hasLineDerivAt v
  rw [← Real.norm_eq_abs]
  apply hline.le_of_lip' hD
  have ht : Continuous (fun t : ℝ => t • v) := by fun_prop
  have ht' : ∀ᶠ t : ℝ in 𝓝 0, ‖t • v‖ < R/3 :=
    (ht.norm.continuousAt.eventually (gt_mem_nhds (by simp; positivity)))
  filter_upwards [ht'] with t ht
  simp only [zero_smul, add_zero, sub_zero, Real.norm_eq_abs]
  let J : E → ℝ := fun y => G (y+t • v) - G y
  have hj : Continuous J := by unfold J; fun_prop
  have hsub : H (z+t • v) - H z = (b.normed volume ⋆[L,volume] J) z := by
    unfold H
    rw [convolution_def, convolution_def, convolution_def, ← integral_sub (hi _) (hi _)]
    apply integral_congr_ae
    filter_upwards with y
    rw [show z+t • v-y = z-y+t • v by abel]
    simp only [J, map_sub]
  rw [hsub, ← sub_zero ((b.normed volume ⋆[L, volume] J) z), ← Real.dist_eq]
  apply dist_convolution_le (by positivity) b.support_normed_eq.subset
    b.nonneg_normed b.integral_normed hj.aestronglyMeasurable
  intro y hy
  have hyR : y ∈ closedBall p R := mem_closedBall.mpr (by linarith [hys y hy])
  have hty : y+t • v ∈ closedBall p R := by
    apply mem_closedBall.mpr
    have hh := dist_triangle (y+t • v) y p
    rw [dist_eq_norm (y+t • v) y, add_sub_cancel_left] at hh
    linarith [hys y hy]
  rw [Real.dist_eq, sub_zero]
  unfold J
  rw [he _ hty, he _ hyR]
  exact h y hyR t hty
end

def pull (x y : M) : Model M →L[ℝ] Tangent M y :=
  (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model x) y).inverse

def Q (g : RiemannianMetric M) (x y : M) (v : Model M) :=
  g.g y (pull x y v) (pull x y v)

theorem pull_self (x : M) (v : Model M) : pull x x v = v := by
  apply (isInvertible_mfderiv_extChartAt (I := M.model) (mem_extChartAt_source x)).inverse_apply_eq.mpr
  rw [mfderiv_extChartAt_self]
  rfl

theorem pull_smooth (x : M) (v : Model M) :
    VectorFieldOn M (extChartAt M.model x).source (fun y => pull x y v) := by
  have hh := Transport.Native.extend_smooth x v
  unfold Geometry.extend components at hh
  rw [mfderiv_extChartAt_self] at hh
  exact hh

set_option maxHeartbeats 800000 in
theorem Q_cont (g : RiemannianMetric M) (x : M) (v : Model M) :
    ContinuousAt (fun p : M × Model M => Q g x p.1 p.2) (x,v) := by
  let b := Pi.basisFun ℝ (Fin M.dim)
  have hc (i j : Fin M.dim) :
      ContinuousAt (fun y => g.g y (pull x y (b i)) (pull x y (b j))) x :=
    (g.smooth _ (isOpen_extChartAt_source x) _ _ (pull_smooth x (b i))
      (pull_smooth x (b j))).continuousOn.continuousAt (extChartAt_source_mem_nhds x)
  have eq : (fun p : M × Model M => Q g x p.1 p.2) =
      fun p => ∑ i, ∑ j, p.2 i * (p.2 j * g.g p.1 (pull x p.1 (b i)) (pull x p.1 (b j))) := by
    funext p
    unfold Q
    have he : pull x p.1 p.2 = ∑ i, p.2 i • pull x p.1 (b i) := by
      simpa [b, map_sum] using congrArg (pull x p.1) (b.sum_repr p.2).symm
    rw [he]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [g.symm]
  rw [eq]
  unfold ContinuousAt
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((continuous_apply i).comp continuous_snd).continuousAt.mul
    (((continuous_apply j).comp continuous_snd).continuousAt.mul
      ((hc i j).comp (f := Prod.fst) (x := (x,v)) continuousAt_fst))

/- Compare the same coordinate direction at all pairs of nearby points by compactness of the unit sphere. -/
theorem comparable (g : RiemannianMetric M) (x : M) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, ∀ v, Q g x y v ≤ 4 * Q g x z v := by
  let S := sphere (0 : Model M) 1
  let A := {p : (M × M) × Model M | Q g x p.1.1 p.2 < 4 * Q g x p.1.2 p.2}
  have h : A ∈ 𝓝 (x,x) ×ˢ 𝓝ˢ S := by
    apply (isCompact_sphere (0 : Model M) 1).mem_prod_nhdsSet_of_forall
    intro v hv
    rw [← nhds_prod_eq]
    have hp : 0 < Q g x x v := by
      unfold Q
      rw [pull_self]
      apply g.positive
      have hv' := mem_sphere_zero_iff_norm.mp hv
      change v ≠ 0
      intro he
      simp [he] at hv'
    have h1 : ContinuousAt (fun p : (M × M) × Model M => Q g x p.1.1 p.2) ((x,x),v) :=
      (Q_cont g x v).comp (x := ((x,x),v)) (f := fun p : (M × M) × Model M => (p.1.1,p.2)) (by fun_prop)
    have h2 : ContinuousAt (fun p : (M × M) × Model M => Q g x p.1.2 p.2) ((x,x),v) :=
      (Q_cont g x v).comp (x := ((x,x),v)) (f := fun p : (M × M) × Model M => (p.1.2,p.2)) (by fun_prop)
    exact h1.eventually_lt (continuousAt_const.mul h2) (by dsimp; linarith)
  obtain ⟨W,hW,T,hT,hw⟩ := mem_prod_iff.mp h
  rw [nhds_prod_eq] at hW
  obtain ⟨U,hU,V,hV,hu⟩ := mem_prod_iff.mp hW
  refine ⟨U ∩ V,inter_mem hU hV,?_⟩
  intro y hy z hz v
  by_cases h0 : v = 0
  · simp [Q,h0]
  have hv : ‖v‖⁻¹ • v ∈ S := mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)])
  have hh : Q g x y (‖v‖⁻¹ • v) < 4 * Q g x z (‖v‖⁻¹ • v) :=
    hw (show ((y,z),‖v‖⁻¹ • v) ∈ W ×ˢ T from
      ⟨hu ⟨hy.1,hz.2⟩,subset_of_mem_nhdsSet hT hv⟩)
  simp only [Q, map_smul, LinearMap.smul_apply, smul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ (show 0 < ‖v‖⁻¹ ^ 2 by positivity)
  unfold Q
  linarith

theorem inv_deriv (x : M) (z : Model M) (hz : (extChartAt M.model x).target ∈ 𝓝 z)
    (v : Model M) :
    mfderiv 𝓘(ℝ,Model M) M.model (extChartAt M.model x).symm z v =
      pull x ((extChartAt M.model x).symm z) v := by
  have hy := mem_of_mem_nhds hz
  have he := mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm (I := M.model) hy
  rw [mfderivWithin_of_mem_nhds (mem_of_superset hz (extChartAt_target_subset_range x))] at he
  apply Eq.symm
  apply (isInvertible_mfderiv_extChartAt ((extChartAt M.model x).map_target hy)).inverse_apply_eq.mpr
  exact (DFunLike.congr_fun he v).symm


/- Use a chart segment as a competitor in the native infimum over continuously differentiable paths. -/
set_option maxHeartbeats 900000 in
theorem segment_bound (g : RiemannianMetric M) (x : M)
    {p y w : Model M} {R D : ℝ}
    (ht : ∀ z ∈ closedBall p R, (extChartAt M.model x).target ∈ 𝓝 z)
    (hy : y ∈ closedBall p R) (hw : y+w ∈ closedBall p R)
    (hb : ∀ z ∈ closedBall p R,
      Real.sqrt (Q g x ((extChartAt M.model x).symm z) w) ≤ D) :
    distance g ((extChartAt M.model x).symm y) ((extChartAt M.model x).symm (y+w)) ≤
      ENNReal.ofReal D := by
  let c := extChartAt M.model x
  let l : ℝ → Model M := fun t => y + t • w
  let γ := c.symm ∘ l
  have hl (t : ℝ) (ht' : t ∈ Geometry.unitInterval) : l t ∈ closedBall p R := by
    have he := convex_closedBall p R hy hw (sub_nonneg.mpr ht'.2) ht'.1
      (sub_add_cancel 1 t)
    convert he using 1
    unfold l
    module
  have hls : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Model M) ∞ l := by
    apply contMDiff_iff_contDiff.mpr
    unfold l
    fun_prop
  have hc (t : ℝ) (h : t ∈ Geometry.unitInterval) :
      ContMDiffAt 𝓘(ℝ,Model M) M.model ∞ c.symm (l t) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (ht _ (hl t h))
  have hγ (t : ℝ) (h : t ∈ Geometry.unitInterval) :
      ContMDiffAt 𝓘(ℝ,ℝ) M.model ∞ γ t := (hc t h).comp t (hls t)
  have hγ' : ContMDiffOn 𝓘(ℝ,ℝ) M.model 1 γ Geometry.unitInterval :=
    fun t h => ((hγ t h).of_le (by simp)).contMDiffWithinAt
  have hvel (t : ℝ) (h : t ∈ Geometry.unitInterval) :
      velocity γ Geometry.unitInterval t = pull x (γ t) w := by
    have hd : HasDerivAt l w t := by
      simpa [l] using (((hasDerivAt_id' t).smul_const w).const_add y)
    have hu : UniqueMDiffWithinAt 𝓘(ℝ,ℝ) Geometry.unitInterval t :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one _ h)
    unfold velocity
    rw [mfderivWithin_eq_mfderiv hu ((hγ t h).mdifferentiableAt (by simp))]
    unfold γ
    rw [mfderiv_comp t ((hc t h).mdifferentiableAt (by simp))
      ((hls t).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (congrArg (fun v : Model M => mfderiv 𝓘(ℝ,Model M) M.model c.symm (l t) v)
      hd.deriv).trans (inv_deriv x _ (ht _ (hl t h)) w)
  unfold distance
  apply iInf_le_of_le γ
  apply iInf_le_of_le hγ'
  apply iInf_le_of_le (show γ 0 = c.symm y by simp [γ,l])
  apply iInf_le_of_le (show γ 1 = c.symm (y+w) by simp [γ,l])
  unfold length
  apply le_trans (b := ∫⁻ _ : ℝ in Geometry.unitInterval, ENNReal.ofReal D)
  · apply setLIntegral_mono' measurableSet_Icc
    intro t h
    rw [hvel t h]
    exact ENNReal.ofReal_le_ofReal (hb _ (hl t h))
  simp [lintegral_const, Geometry.unitInterval, Real.volume_Icc]

theorem local_increment (g : RiemannianMetric M) (x a : M) (v : Tangent M a)
    (ha : a ∈ (extChartAt M.model x).source)
    {p y : Model M} {R : ℝ}
    (ht : ∀ z ∈ closedBall p R, (extChartAt M.model x).target ∈ 𝓝 z)
    (hq : ∀ z ∈ closedBall p R, ∀ w, Q g x ((extChartAt M.model x).symm z) w ≤ 4 * Q g x a w)
    (hf : ∀ y z, ENNReal.ofReal |f y - f z| ≤ distance g y z)
    (hy : y ∈ closedBall p R) (t : ℝ) (hw : y+t • components x a v ∈ closedBall p R) :
    |f ((extChartAt M.model x).symm (y+t • components x a v)) -
      f ((extChartAt M.model x).symm y)| ≤ 2 * speed g a v * |t| := by
  rw [abs_sub_comm]
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ 2 * speed g a v * |t| by
    unfold speed; positivity)).mp
  apply (hf _ _).trans
  apply segment_bound g x ht hy hw
  intro z hz
  have he : pull x a (components x a v) = v :=
    (isInvertible_mfderiv_extChartAt ha).inverse_apply_eq.mpr rfl
  apply Real.sqrt_le_iff.mpr
  refine ⟨by unfold speed; positivity,?_⟩
  apply (hq z hz _).trans
  unfold Q speed
  simp only [map_smul, he, LinearMap.smul_apply, smul_eq_mul, mul_pow, sq_abs,
    Real.sq_sqrt (pos g a v)]
  exact le_of_eq (by ring)

set_option maxHeartbeats 850000 in
theorem local_approximation (M : Manifold) (hm : Closed M) (g : RiemannianMetric M)
    (f : M → ℝ) (hf : Continuous f)
    (hl : ∀ y z, ENNReal.ofReal |f y - f z| ≤ distance g y z)
    (x : M) : ∃ U ∈ 𝓝 x, ApproxOn g f U := by
  let c := extChartAt M.model x
  have hx : x ∈ c.source := mem_extChartAt_source x
  have hint : M.model.IsInteriorPoint x := by
    change x ∈ M.model.interior M
    rw [← M.model.compl_boundary, hm.2]
    simp
  have ht : c.target ∈ 𝓝 (c x) :=
    mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp hint)
  have hi : ContinuousAt c.symm (c x) :=
    (continuousOn_extChartAt_symm x _ (c.map_source hx)).continuousAt ht
  obtain ⟨V,hV,hq⟩ := comparable g x
  have hV' : V ∈ 𝓝 (c.symm (c x)) := by rwa [c.left_inv hx]
  obtain ⟨R,hR,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (interior_mem_nhds.mpr ht) (hi.preimage_mem_nhds hV'))
  have htarget (z : Model M) (hz : z ∈ closedBall (c x) R) : c.target ∈ 𝓝 z :=
    mem_interior_iff_mem_nhds.mp (hr hz).1
  have hc : ContinuousAt c x := continuousAt_extChartAt x
  refine ⟨c.source ∩ V ∩ c ⁻¹' ball (c x) (R/3),
    inter_mem (inter_mem (extChartAt_source_mem_nhds x) hV)
      (hc.preimage_mem_nhds (ball_mem_nhds _ (by positivity))),?_⟩
  intro ε hε K hK
  have hF : ContinuousOn (f ∘ c.symm) (closedBall (c x) R) :=
    hf.comp_continuousOn ((continuousOn_extChartAt_symm x).mono
      (fun z hz => mem_of_mem_nhds (htarget z hz)))
  obtain ⟨H,hH,happ⟩ := mollify hR hF hε
  refine ⟨H ∘ c,?_⟩
  rintro a ⟨⟨ha,hav⟩,haR⟩
  have hca : ContMDiffAt M.model 𝓘(ℝ,Model M) ∞ c a :=
    contMDiffAt_extChartAt' (by simpa [c] using ha)
  have hHa : ContMDiffAt 𝓘(ℝ,Model M) 𝓘(ℝ,ℝ) ∞ H (c a) :=
    (contMDiff_iff_contDiff.mpr hH) _
  obtain ⟨he,hd⟩ := happ (c a) haR
  refine ⟨hHa.comp a hca, ?_, ?_⟩
  · simpa only [Function.comp_apply, c.left_inv ha] using he
  intro v
  have heq : d (H ∘ c) a v = fderiv ℝ H (c a) (components x a v) := by
    unfold d
    rw [mfderiv_comp a (hHa.mdifferentiableAt (by simp))
      (hca.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    rfl
  rw [heq]
  apply le_trans _ (mul_le_mul_of_nonneg_right hK.le (show 0 ≤ speed g a v from Real.sqrt_nonneg _))
  apply hd _ _ (by unfold speed; positivity)
  exact fun _ hy t hw => local_increment g x a v ha htarget
    (fun z hz => hq _ (hr hz).2 a hav) hl hy t hw

end Smoothing

/- Uniform smooth cutoffs for the half ball, including the zero-dimensional case. -/
theorem ballBumpsOfDistance : Specs.IndexGeometry.GEO12.VolumeLower.ballBumpsOfDistance :=
  bumps_of_approximation (Smoothing.of_local Smoothing.local_approximation)

end IndexGeometry.GEO12.VolumeLower
