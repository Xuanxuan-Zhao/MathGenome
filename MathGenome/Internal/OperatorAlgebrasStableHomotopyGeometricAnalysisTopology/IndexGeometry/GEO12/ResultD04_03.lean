import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_03
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.ResultD04_A02
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.OpenPos

noncomputable section
open scoped Manifold ContDiff Kronecker Matrix
open MeasureTheory
namespace IndexGeometry.GEO12.EntropyProof
open Geometry RicciFlow MetricVariation Transport.Native
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold}
set_option maxHeartbeats 1200000

/-- The contraction is the quadratic form of two copies of the inverse Gram matrix. -/
theorem pairPositive (g : RiemannianMetric M) (x : M) (S : Two M)
    (B : Tangent M x →ₗ[ℝ] Cotangent M x) (h : ∀ u v, S x u v = B u v) :
    0 ≤ pair g S S x ∧ (pair g S S x = 0 → ∀ u v, S x u v = 0) := by
  let A := (gram g x (basis x))⁻¹
  let w : Fin M.dim × Fin M.dim → ℝ := fun p => S x (basis x p.1) (basis x p.2)
  have e : pair g S S x = star w ⬝ᵥ ((A ⊗ₖ A) *ᵥ w) := by
    simp only [pair, traceMetric, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum, w, A]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  have ha : A.PosDef := (gramPositive g x (basis x)).inv
  by_cases hw : w = 0
  · rw [hw, star_zero, zero_dotProduct]
    refine ⟨le_rfl, fun _ u v => ?_⟩
    have H (i j : Fin M.dim) : B (basis x i) (basis x j) = 0 :=
      (h _ _).symm.trans (congrFun hw (i,j))
    have hb : B = 0 := (basis x).ext fun i => (basis x).ext fun j => H i j
    rw [h, hb]
    rfl
  · have hp := (ha.kronecker ha).dotProduct_mulVec_pos hw
    exact ⟨hp.le, fun he => (hp.ne' he).elim⟩

theorem rigid (g : RiemannianMetric M) (V : Volume g) [CompactSpace M]
    [IsFiniteMeasure V.measure.μ] [Measure.IsOpenPosMeasure V.measure.μ]
    (S : Two M) (hB : ∀ x, ∃ B : Tangent M x →ₗ[ℝ] Cotangent M x, ∀ u v, S x u v = B u v)
    (u : M → ℝ) (hu : ∀ x, 0 < u x)
    (hc : Continuous (fun x => pair g S S x * u x))
    (hz : (∫ x, pair g S S x * u x ∂V.measure.μ) = 0) :
    ∀ x a b, S x a b = 0 := by
  have hp (x : M) := pairPositive g x S _ (hB x).choose_spec
  have he := (integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (hp x).1 (hu x).le)
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hz
  have h := Measure.eq_of_ae_eq he hc continuous_const
  intro x
  exact (hp x).2 ((mul_eq_zero.mp (congrFun h x)).resolve_right (hu x).ne')

theorem integrateCorrection (g : RiemannianMetric M) (V : Volume g)
    [CompactSpace M] [IsFiniteMeasure V.measure.μ]
    (a b : M → ℝ) (c : ℝ) (ha : Continuous a) (hb : Continuous b)
    (hz : (∫ x, b x ∂V.measure.μ) = 0) :
    (∫ x, a x + c * b x ∂V.measure.μ) = ∫ x, a x ∂V.measure.μ := by
  rw [integral_add (ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((show Continuous (fun x => c * b x) from continuous_const.mul hb).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_const_mul, hz, mul_zero, add_zero]

/-- Integrate the local defect equation, using the volume rate to cancel the scalar term. -/
theorem integratedRate {g : ℝ → RiemannianMetric M} {I : Set ℝ}
    (V : ∀ s, Volume (g s)) [CompactSpace M] {t : ℝ} (ht : t ∈ I)
    [IsFiniteMeasure (V t).measure.μ] (D : ℝ → M → ℝ) (W : ℝ → ℝ)
    (hW : ∀ s ∈ I, W s = ∫ x, D s x ∂(V s).measure.μ)
    (q : M → ℝ) (hq : Continuous q) (c : ℝ)
    (hD : ∀ x, HasDerivWithinAt (fun s => D s x)
      (-laplacian (g t) (D t) x + scalar (g t) x * D t x + c * q x) I t)
    (hl : Continuous (laplacian (g t) (D t)))
    (hz : (∫ x, laplacian (g t) (D t) x ∂(V t).measure.μ) = 0)
    (hd : ∀ d : M → ℝ, (∀ x, HasDerivWithinAt (fun s => D s x) (d x) I t) →
      HasDerivWithinAt (fun s => ∫ x, D s x ∂(V s).measure.μ)
        (∫ x, d x - scalar (g t) x * D t x ∂(V t).measure.μ) I t) :
    HasDerivWithinAt W (c * ∫ x, q x ∂(V t).measure.μ) I t := by
  have h := hd _ hD
  apply (h.congr_of_mem hW ht).congr_deriv
  rw [← integral_const_mul, ← integrateCorrection _ (V t) (fun x => c * q x)
    _ (-1) (continuous_const.mul hq) hl hz]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp
  ring

theorem zeroRate {I : Set ℝ} {t r : ℝ} {W : ℝ → ℝ}
    (hi : Convex ℝ I) (ht : t ∈ I) (hd : HasDerivWithinAt W r I t)
    (hz : r = 0 ∨ I.Nontrivial ∧ HasDerivWithinAt W 0 I t) : r = 0 := by
  rcases hz with h | ⟨hn,h⟩
  · exact h
  have hu := uniqueDiffOn_convex hi (hi.nontrivial_iff_nonempty_interior.mp hn) t ht
  exact (hd.derivWithin hu).symm.trans (h.derivWithin hu)

/-- The correction to the defect is a pure Laplacian of the density. -/
theorem entropy_eq (g : RiemannianMetric M) (V : Volume g)
    [CompactSpace M] [IsFiniteMeasure V.measure.μ] (r : ℝ) (f : M → ℝ)
    (hc : Continuous (defect g r f))
    (hl : Continuous (laplacian g (density r f)))
    (hden : ∀ x, laplacian g (density r f) x =
      density r f x * (gradSq g f x - laplacian g f x))
    (hz : (∫ x, laplacian g (density r f) x ∂V.measure.μ) = 0) :
    entropy g V r f = ∫ x, defect g r f x ∂V.measure.μ := by
  rw [← integrateCorrection g V _ _ (2 * r) hc hl hz]
  unfold entropy
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [defect]
  rw [hden]
  ring

/-- The full derivative follows by integrating the local identity. The only
time-dependent integration hypothesis here concerns the ordinary volume law. -/
theorem derive {g : ℝ → RiemannianMetric M} {I : Set ℝ}
    (hi : Convex ℝ I) (hg : IsFlow g I)
    (V : ∀ s, Volume (g s)) [CompactSpace M] {t : ℝ} (ht : t ∈ I)
    [IsFiniteMeasure (V t).measure.μ] (τ : ℝ → ℝ) (f : ℝ → M → ℝ)
    (hp : ∀ s ∈ I, 0 < τ s) (hτ : ∀ s ∈ I, HasDerivWithinAt τ (-1) I s)
    (hu : ConjugateHeat g I (fun s => density (τ s) (f s)))
    (localIdentity : Specs.IndexGeometry.GEO12.localConjugateHeat) :
    let D := fun s => defect (g s) (τ s) (f s)
    let S : Two M := fun x u v => ricci (g t) x u v + hess (g t) (f t) x u v -
      (g t).g x u v / (2 * τ t)
    let q := fun x => pair (g t) S S x * density (τ t) (f t) x
    let W := fun s => entropy (g s) (V s) (τ s) (f s)
    (∀ s ∈ I, W s = ∫ x, D s x ∂(V s).measure.μ) →
    Continuous q → Continuous (laplacian (g t) (D t)) →
    (∫ x, laplacian (g t) (D t) x ∂(V t).measure.μ) = 0 →
    (∀ d : M → ℝ, (∀ x, HasDerivWithinAt (fun s => D s x) (d x) I t) →
      HasDerivWithinAt (fun s => ∫ x, D s x ∂(V s).measure.μ)
        (∫ x, d x - scalar (g t) x * D t x ∂(V t).measure.μ) I t) →
    HasDerivWithinAt W (2 * τ t * ∫ x, q x ∂(V t).measure.μ) I t := by
  intro D S q W hW hq hl hz hd
  refine integratedRate V ht D W hW q hq _ ?_ hl hz hd
  intro x
  have h := localIdentity M g I hi hg τ f hp hτ hu t ht x
  dsimp only at h
  rw [mul_assoc (2 * τ t)] at h
  exact h

open Filter Set Topology
/-- Differentiation on a compact slice with a fixed finite reference measure.
The mean-value estimate works on the intersection with the time interval. -/
theorem fixedIntegral [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]
    {I : Set ℝ} (hi : Convex ℝ I) {t : ℝ} (ht : t ∈ I)
    (F d : ℝ → M → ℝ) (hf : ∀ s ∈ I, Continuous (F s))
    (hc : ContinuousOn (fun p : ℝ × M => d p.1 p.2) (I ×ˢ univ))
    (hd : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun r => F r x) (d s x) I s) :
    HasDerivWithinAt (fun s => ∫ x, F s x ∂μ) (∫ x, d t x ∂μ) I t := by
  have hct : Continuous (d t) :=
    hc.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨ht, mem_univ x⟩
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hct.continuousOn
  have hu : ∀ᶠ s in 𝓝 t, ∀ x : M, x ∈ univ → s ∈ I → ‖d s x‖ < C + 1 := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x hx
    have hb := (hc (t,x) ⟨ht,hx⟩).norm.eventually
      (gt_mem_nhds (lt_add_of_le_of_pos (hC x hx) zero_lt_one))
    filter_upwards [eventually_nhdsWithin_iff.mp hb] with p hp hs
    exact hp ⟨hs,mem_univ _⟩
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hu
  let J := I ∩ Metric.ball t ε
  have hj : Convex ℝ J := hi.inter (convex_ball t ε)
  have he : ∀ᶠ s in 𝓝[I \ {t}] t, s ∈ J ∧ s ≠ t := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds t hε)]
      with s hs hb
    exact ⟨⟨hs.1,hb⟩,hs.2⟩
  have hfi (s) (hs : s ∈ I) : Integrable (F s) μ :=
    (hf s hs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hasDerivWithinAt_iff_tendsto_slope]
  let Q := fun s (x : M) => slope (fun r => F r x) t s
  have hh : Tendsto (fun s => ∫ x, Q s x ∂μ) (𝓝[I \ {t}] t) (𝓝 (∫ x, d t x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => C + 1)
    · filter_upwards [he] with s hs
      simp only [Q, slope_def_field]
      exact (((hfi s hs.1.1).sub (hfi t ht)).div_const _).aestronglyMeasurable
    · filter_upwards [he] with s hs
      apply Eventually.of_forall
      intro x
      simp only [Q, slope_def_field, norm_div]
      apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs.2))).mpr
      exact hj.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun r => F r x) (f' := fun r => d r x)
        (fun r hr => (hd r hr.1 x).mono inter_subset_left)
        (fun r hr => (hsub hr.2 x (mem_univ _) hr.1).le)
        ⟨ht,Metric.mem_ball_self hε⟩ hs.1
    · exact integrable_const _
    · exact Eventually.of_forall fun x => hasDerivWithinAt_iff_tendsto_slope.mp (hd t ht x)
  apply hh.congr'
  filter_upwards [he] with s hs
  simp only [Q, slope_def_field, integral_div, integral_sub (hfi s hs.1.1) (hfi t ht)]

def ratio (g h : RiemannianMetric M) (x : M) :=
  volumeDensity g x (basis x) / volumeDensity h x (basis x)

lemma volPos (g : RiemannianMetric M) (x : M) : 0 < volumeDensity g x (basis x) :=
  Real.sqrt_pos.mpr (gramPositive g x (basis x)).det_pos

theorem movingIntegral [CompactSpace M] {g : ℝ → RiemannianMetric M}
    (V : ∀ s, Volume (g s)) {I : Set ℝ} (hi : Convex ℝ I) {t : ℝ} (ht : t ∈ I)
    [IsFiniteMeasure (V t).measure.μ]
    (hr : ContinuousOn (fun p : ℝ × M => ratio (g p.1) (g t) p.2) (I ×ˢ univ))
    (hm : ∀ s ∈ I, (V s).measure.μ = (V t).measure.μ.withDensity
      (fun x => ENNReal.ofReal (ratio (g s) (g t) x)))
    (hv : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun r => volumeDensity (g r) x (basis x))
      (-scalar (g s) x * volumeDensity (g s) x (basis x)) I s)
    (F d : ℝ → M → ℝ) (hf : ∀ s ∈ I, Continuous (F s))
    (hc : ContinuousOn (fun p : ℝ × M => d p.1 p.2 - scalar (g p.1) p.2 * F p.1 p.2)
      (I ×ˢ univ))
    (hd : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun r => F r x) (d s x) I s) :
    HasDerivWithinAt (fun s => ∫ x, F s x ∂(V s).measure.μ)
      (∫ x, d t x - scalar (g t) x * F t x ∂(V t).measure.μ) I t := by
  let R := fun s => ratio (g s) (g t)
  have hs (s) (h : s ∈ I) : Continuous (R s) :=
    hr.comp_continuous (continuous_const.prodMk continuous_id) fun x => ⟨h,mem_univ x⟩
  have h := fixedIntegral (V t).measure.μ hi ht (fun s x => R s x * F s x)
    (fun s x => R s x * (d s x - scalar (g s) x * F s x))
    (fun s h => (hs s h).mul (hf s h)) (hr.mul hc) (by
      intro s h x
      apply (((hv s h x).div_const (volumeDensity (g t) x (basis x))).mul
        (hd s h x)).congr_deriv
      unfold R ratio
      ring)
  apply HasDerivWithinAt.congr_deriv (h.congr_of_mem _ ht)
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [R, ratio, div_self (volPos (g t) x).ne', one_mul]
  · intro s h
    rw [hm s h, integral_withDensity_eq_integral_toReal_smul
      (hs s h).measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [R, ratio]
    rw [ENNReal.toReal_ofReal (div_pos (volPos (g s) x) (volPos (g t) x)).le]
    rfl

open TensorCalculus hiding pull

theorem pairSmooth (g : RiemannianMetric M) (B : BilinearField M)
    (h : bilinearOn univ B) :
    ScalarOn M univ (fun x => pair g (fun y u v => B y u v) (fun y u v => B y u v) x) := by
  let A : BilinearField M := fun x => ((B x).flip.comp (raiseEnd g B x)).flip
  have hA : bilinearOn univ A := by
    intro V hv hs Y Z hy hz
    have hb : bilinearOn V B := fun W hw hwv => h W hw (hwv.trans hs)
    exact h V hv hs Y _ hy (raise_smooth g B hv hb hz)
  apply (contraction_smooth g A isOpen_univ hA).congr
  intro x _
  unfold pair contraction
  congr 1
  funext u v
  change traceMetric g x (fun a b => B x u a * B x v b) = B x u (sharp g x (B x v))
  exact HeatIdentity.rank g x (B x u) (B x v)

open HeatIdentity Bochner

def shrink (g : RiemannianMetric M) (r : ℝ) (f : M → ℝ) : Two M :=
  fun x u v => ricci g x u v + hess g f x u v - g.g x u v / (2 * r)

lemma spatial (g : RiemannianMetric M) (r : ℝ) (f : M → ℝ) (hf : Sm f) :
    let S := shrink g r f
    Sm (pair g S S) ∧ ∀ x, ∃ B : Tangent M x →ₗ[ℝ] Cotangent M x, ∀ u v, S x u v = B u v := by
  let B : BilinearField M := ricciForm g + firstLinear g (gradSm g hf) - (2 * r)⁻¹ • g.g
  have h : bilinearOn univ B := by
    intro V hv hs Y Z hy hz
    have hh := g.smooth V hv _ _ (nabla_smooth g hv hy ((gradSm g hf).mono hs)) hz
    exact ((ricciForm_smooth g V hv hs Y Z hy hz).add hh).sub
      ((contMDiffOn_const (c := (2 * r)⁻¹)).mul (g.smooth V hv Y Z hy hz))
  have he : shrink g r f = (fun x u v => B x u v) := by
    funext x u v
    unfold shrink
    rw [div_eq_inv_mul]
    rfl
  dsimp only
  rw [he]
  exact ⟨pairSmooth g B h, fun x => ⟨B x, fun _ _ => rfl⟩⟩

lemma smoothF (r : ℝ) (f : M → ℝ) (hr : 0 < r) (hu : Sm (density r f)) : Sm f := by
  have hl : Sm (fun x => Real.log (density r f x)) := by
    intro x hx
    exact (contMDiffAt_iff_contDiffAt.mpr (Real.contDiffAt_log.mpr
      (pos x f hr).ne')).comp_contMDiffWithinAt x (hu x hx)
  exact (hl.neg.sub (smC ((M.dim : ℝ) / 2 * Real.log (4 * Real.pi * r)))).congr
    (fun x _ => (recover x f hr).symm)

lemma cont {f : M → ℝ} (hf : Sm f) : Continuous f := (contMDiffOn_univ.mp hf).continuous

open private detSmooth from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative
open ConnectionTimeDerivative

def weight (g : RiemannianMetric M) (a y : M) :=
  Real.sqrt (Matrix.of fun i j => g.g y (coordField a i y) (coordField a j y)).det

theorem inFrame (a y : M) (hy : y ∈ (extChartAt M.model a).source) :
    ∃ b : Frame M y, ∀ i, b i = coordField a i y := by
  have hi := isInvertible_mfderiv_extChartAt hy
  obtain ⟨e,he⟩ := hi
  refine ⟨(Pi.basisFun ℝ (Fin M.dim)).map e.symm.toLinearEquiv, fun i => ?_⟩
  change e.symm _ = _
  apply e.injective
  refine (e.apply_symm_apply ((Pi.basisFun ℝ (Fin M.dim)) i)).trans ?_
  change _ = e.toContinuousLinearMap _
  rw [he]
  symm
  refine ((isInvertible_mfderiv_extChartAt hy).inverse_apply_eq.mp rfl).symm.trans ?_
  exact coord_basis i

theorem ratioCont (N : Manifold) (g : ℝ → RiemannianMetric N) (I : Set ℝ)
    (hg : SmoothMetrics g I) (t : ℝ) (ht : t ∈ I) :
    ContinuousOn (fun p : ℝ × N => ratio (g p.1) (g t) p.2) (I ×ˢ univ) := by
  rintro ⟨s,a⟩ ⟨hs,_⟩
  let U := (extChartAt N.model a).source
  have ho : IsOpen U := isOpen_extChartAt_source a
  have hc : ContinuousOn (fun p : ℝ × N => weight (g p.1) a p.2) (I ×ˢ U) :=
    (detSmooth (S := I ×ˢ U)
      (fun p => Matrix.of fun i j => (g p.1).g p.2 (coordField a i p.2) (coordField a j p.2))
      (fun i j => hg U ho _ _ (extend_smooth a (basis a i)) (extend_smooth a (basis a j)))).continuousOn.sqrt
  have hd : ContinuousOn (fun p : ℝ × N => weight (g t) a p.2) (I ×ˢ U) :=
    hc.comp (continuous_const.prodMk continuous_snd).continuousOn fun _ h => ⟨ht,h.2⟩
  have hw (y) (hy : y ∈ U) : ∃ c : ℝ, c ≠ 0 ∧ ∀ h : RiemannianMetric N,
      weight h a y = c * volumeDensity h y (basis y) := by
    obtain ⟨b,hb⟩ := inFrame a y hy
    refine ⟨|((basis y).toMatrix b).det|, abs_ne_zero.mpr ?_, fun h => ?_⟩
    · exact ((basis y).isUnit_det b).ne_zero
    · rw [← volumeDensity_change]
      simp only [volumeDensity, gram, weight, hb]
  have hq : ContinuousOn (fun p : ℝ × N => ratio (g p.1) (g t) p.2) (I ×ˢ U) := by
    apply (hc.div hd ?_).congr
    · intro p h
      obtain ⟨c,hc',e⟩ := hw p.2 h.2
      dsimp only [ratio, Pi.div_apply]
      rw [e, e, mul_div_mul_left _ _ hc']
    · intro p h
      obtain ⟨c,hc',e⟩ := hw p.2 h.2
      rw [e]
      exact mul_ne_zero hc' (volPos _ _).ne'
  have ha : a ∈ U := mem_extChartAt_source a
  apply (hq (s,a) ⟨hs,ha⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds ha))] with p h h'
  exact ⟨h.1,h'⟩

/-- Integrate the local identity and deduce rigidity, separating out the slice and regularity lemmas. -/
theorem assemble
    (measureFacts : ∀ (N : Manifold), Closed N → ∀ (g : RiemannianMetric N) (V : Volume g),
      IsFiniteMeasure V.measure.μ ∧ Measure.IsOpenPosMeasure V.measure.μ ∧
      ∀ (h : RiemannianMetric N) (U : Volume h),
      U.measure.μ = V.measure.μ.withDensity (fun x => ENNReal.ofReal (ratio h g x)))
    (green : ∀ (N : Manifold), Closed N → ∀ (g : RiemannianMetric N) (V : Volume g)
      (f : N → ℝ), Sm f → (∫ x, laplacian g f x ∂V.measure.μ) = 0)
    (jointCont : ∀ (N : Manifold) (g : ℝ → RiemannianMetric N) (I : Set ℝ),
      Convex ℝ I → I.Nontrivial → IsFlow g I → ∀ (τ : ℝ → ℝ) (f : ℝ → N → ℝ),
      (∀ t ∈ I, 0 < τ t) → (∀ t ∈ I, HasDerivWithinAt τ (-1) I t) →
      ConjugateHeat g I (fun t => density (τ t) (f t)) →
      let D := fun s => defect (g s) (τ s) (f s)
      let S := fun s => shrink (g s) (τ s) (f s)
      ContinuousOn (fun p : ℝ × N => -laplacian (g p.1) (D p.1) p.2 +
        2 * τ p.1 * pair (g p.1) (S p.1) (S p.1) p.2 * density (τ p.1) (f p.1) p.2)
        (I ×ˢ univ)) :
    Specs.IndexGeometry.GEO12.perelmanEntropy := by
  intro N hn g I hi hg V τ f hp hτ hu hnorm t ht
  let : CompactSpace N := hn.1
  have facts (s) := measureFacts N hn (g s) (V s)
  let : IsFiniteMeasure (V t).measure.μ := (facts t).1
  let : Measure.IsOpenPosMeasure (V t).measure.μ := (facts t).2.1
  let D := fun s => defect (g s) (τ s) (f s)
  let S := fun s => shrink (g s) (τ s) (f s)
  let U := fun s => density (τ s) (f s)
  let W := fun s => entropy (g s) (V s) (τ s) (f s)
  let q := fun x => pair (g t) (S t) (S t) x * U t x
  have su (s) (hs : s ∈ I) : Sm (U s) := (hnorm s hs).1
  have sf (s) (hs : s ∈ I) := smoothF (τ s) (f s) (hp s hs) (su s hs)
  have sd (s) (hs : s ∈ I) : Sm (D s) := (smB (g s) (sf s hs) (τ s)).mul (su s hs)
  have sq := spatial (g t) (τ t) (f t) (sf t ht)
  have cq : Continuous q := cont (sq.1.mul (su t ht))
  have hW (s) (hs : s ∈ I) : W s = ∫ x, D s x ∂(V s).measure.μ := by
    let : IsFiniteMeasure (V s).measure.μ := (facts s).1
    exact entropy_eq (g s) (V s) _ _ (cont (sd s hs)) (cont (lapSm (g s) (su s hs)))
      (fun x => lapDen (g s) x (sf s hs) _ (su s hs)) (green N hn _ _ _ (su s hs))
  have hd : HasDerivWithinAt W (2 * τ t * ∫ x, q x ∂(V t).measure.μ) I t := by
    by_cases hnt : I.Nontrivial
    swap
    · rw [hasDerivWithinAt_iff_tendsto_slope, (Set.not_nontrivial_iff.mp hnt).eq_singleton_of_mem ht]
      simp
    refine derive hi hg V ht τ f hp hτ hu localConjugateHeat hW cq
      (cont (lapSm (g t) (sd t ht))) (green N hn _ _ _ (sd t ht)) ?_
    intro d hd
    let a := fun s x => -laplacian (g s) (D s) x + scalar (g s) x * D s x +
      2 * τ s * pair (g s) (S s) (S s) x * U s x
    have ha (s) (hs : s ∈ I) (x : N) :
        HasDerivWithinAt (fun r => D r x) (a s x) I s :=
      localConjugateHeat N g I hi hg τ f hp hτ hu s hs x
    have uniq := uniqueDiffOn_convex hi (hi.nontrivial_iff_nonempty_interior.mp hnt) t ht
    have eq : d = a t := funext fun x =>
      ((hd x).derivWithin uniq).symm.trans ((ha t ht x).derivWithin uniq)
    rw [eq]
    refine movingIntegral V hi ht (ratioCont N g I hg.1 t ht)
      (fun s _ => (facts t).2.2 _ (V s))
      (fun s hs x => volumeFlow x hg hs (basis x)) D a (fun s hs => cont (sd s hs)) ?_ ha
    apply (jointCont N g I hi hnt hg τ f hp hτ hu).congr
    intro p _
    dsimp only [a, D, S, U]
    ring
  refine ⟨hd, fun hz => ?_⟩
  have he := zeroRate hi ht hd hz
  have hzero := (mul_eq_zero.mp he).resolve_left (mul_pos zero_lt_two (hp t ht)).ne'
  intro x u v
  exact sub_eq_zero.mp (rigid (g t) (V t) (S t) sq.2 (U t) (hnorm t ht).2.1 cq hzero x u v)

open scoped CompactlySupported
theorem laplacianZero
    (bridge : ∀ (N : Manifold), Closed N → ∀ (g : RiemannianMetric N) (V : Volume g)
      (F : C_c(N, ℝ)), (∫ x, F x ∂V.measure.μ) = P202.VolumeData.integral (Transport.metric g) F)
    (N : Manifold) (hn : Closed N) (g : RiemannianMetric N) (V : Volume g)
    (f : N → ℝ) (hf : Sm f) : (∫ x, laplacian g f x ∂V.measure.μ) = 0 := by
  let : CompactSpace N := hn.1
  have hy := gradSm g hf
  have h := (Transport.smooth_genome isOpen_univ _).mp hy
  let X : P202.ConnectionData.Field N.presentation :=
    ⟨Transport.field (gradient g f), fun x => h x (mem_univ _)⟩
  have hb := (Support.Integration.boundary_eq N).trans hn.2
  obtain ⟨F,hF,he⟩ := P202.Geometry.DivergenceGreen.divergence_boundaryless
    (Transport.metric g) (Transport.connection g) (Transport.isLeviCivita g) hb X
    isClosed_closure.isCompact
  have e (x : N) : F x = laplacian g f x :=
    (hF x).trans (Support.Integration.divergenceComparison N g _ (Transport.pairing_eq g)
      (Transport.connection g) X (gradient g f)
      (fun y v => Transport.pointDerivative_eq g isOpen_univ hy (mem_univ y) v) x)
  simp_rw [← e]
  exact (bridge N hn g V F).trans he

section VolumeComparison
open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight measure_chart_local chartEmbedding_measurableEmbedding
  chartWeight_continuous from MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume
open Atlas RicciFlow
lemma mapDensity {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {e : X → Y}
    (he : MeasurableEmbedding e) (μ : Measure X) (w : Y → ENNReal) :
    Measure.map e (μ.withDensity (fun x => w (e x))) = (μ.map e).withDensity w := by
  ext s hs
  rw [Measure.map_apply he.measurable hs, withDensity_apply _ (he.measurable hs),
    withDensity_apply _ hs, he.restrict_map, he.lintegral_map]

/-- The chart pushforward formula on the subtype of the chart source. -/
lemma chartComap {g : RiemannianMetric M} (V : Volume g) (a : M) :
    let c := chart M a
    V.measure.μ.comap (Subtype.val : c.source → M) =
      (MeasureTheory.volume.comap (chartEmbedding c)).withDensity
        (fun p => ENNReal.ofReal (Sobolev.rho V.density a p.val)) := by
  intro c
  let e := extChartAt M.model a
  have emb := chartEmbedding_measurableEmbedding c
  have he (p : c.source) : chartEmbedding c p = e p.val :=
    (Support.AtlasComparison.extValue M a p.val).symm
  have hs : e.source = c.source := extChartAt_source _ _
  have hr : range (chartEmbedding c) = e.target := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩
      rw [he]
      exact e.map_source (hs.symm ▸ p.property)
    · intro hz
      exact ⟨⟨e.symm z, hs ▸ e.map_target hz⟩, (he _).trans (e.right_inv hz)⟩
  let w := fun z => ENNReal.ofReal (Sobolev.rho V.density a (e.symm z))
  have hw : (fun p : c.source => ENNReal.ofReal (Sobolev.rho V.density a p.val)) =
      fun p => w (chartEmbedding c p) := by
    funext p
    rw [he]
    unfold w
    rw [e.left_inv (show p.val ∈ e.source by rw [hs]; exact p.property)]
  apply emb.map_injective
  rw [hw, mapDensity emb, emb.map_comap, hr]
  have hφ : AEMeasurable e (V.measure.μ.restrict c.source) := by
    rw [← hs]
    exact (continuousOn_extChartAt a).aemeasurable (isOpen_extChartAt_source a).measurableSet
  have hm := V.measure.formula a
  change Measure.map e (V.measure.μ.restrict e.source) = _ at hm
  rw [hs, ← map_comap_subtype_coe c.open_source.measurableSet] at hm
  rw [← map_comap_subtype_coe c.open_source.measurableSet] at hφ
  rw [AEMeasurable.map_map_of_aemeasurable hφ measurable_subtype_coe.aemeasurable] at hm
  rw [show chartEmbedding c = e ∘ Subtype.val from funext he]
  exact hm

/-- The Jacobian in the Sobolev density is the change from the centered basis. -/
lemma rhoFrame {g : RiemannianMetric M} (V : Volume g) {a x : M}
    (hx : x ∈ (extChartAt M.model a).source) :
    Sobolev.rho V.density a x =
      Real.sqrt (Matrix.of fun i j => g.g x (coordField a i x) (coordField a j x)).det := by
  have hi := isInvertible_mfderiv_extChartAt hx
  obtain ⟨e,he⟩ := hi
  let b : Frame M x := (Pi.basisFun ℝ (Fin M.dim)).map e.symm.toLinearEquiv
  have hb (i) : b i = coordField a i x := by
    apply e.injective
    refine (e.apply_symm_apply ((Pi.basisFun ℝ (Fin M.dim)) i)).trans ?_
    change _ = e.toContinuousLinearMap _
    rw [he]
    symm
    refine ((isInvertible_mfderiv_extChartAt hx).inverse_apply_eq.mp rfl).symm.trans ?_
    unfold components
    rw [mfderiv_extChartAt_self]
    rfl
  let T := (tangentCoordChange M.model x a x).toLinearMap
  have hT : b.toMatrix (basis x) = LinearMap.toMatrix' T := by
    ext i j
    rw [Module.Basis.toMatrix_apply, LinearMap.toMatrix'_apply]
    change (Pi.basisFun ℝ (Fin M.dim)).repr (e.toContinuousLinearMap (basis x j)) i = _
    rw [he, mfderiv, ite_eq_left (mdifferentiableAt_extChartAt (I := M.model) (x := a) (y := x) (by simpa using hx))]
    change T (Pi.basisFun ℝ (Fin M.dim) j) i = _
    rw [Pi.basisFun_apply]
  have hdet : (b.toMatrix (basis x)).det = T.det :=
    (congrArg Matrix.det hT).trans (LinearMap.det_toMatrix' T)
  have nz : (b.toMatrix (basis x)).det ≠ 0 := (b.isUnit_det (basis x)).ne_zero
  change V.density.value x (basis x) / |T.det| = _
  rw [V.density.change x b (basis x), ← hdet, mul_div_cancel_left₀ _ (abs_ne_zero.mpr nz),
    V.metric]
  simp only [volumeDensity, gram, hb]

lemma chartExt [CompactSpace M] {μ ν : Measure M}
    (h : ∀ a : M, μ.restrict (chart M a).source = ν.restrict (chart M a).source) :
    μ = ν := by
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun a : M => (chart M a).source)
    (fun a => (chart M a).open_source) (fun x _ => mem_iUnion.mpr ⟨x,mem_chart_source _ _⟩)
  exact Measure.ext_of_biUnion_eq_univ s.countable_toSet (eq_univ_of_univ_subset hs) (fun a _ => h a)

private abbrev K0 (N : Manifold) := (P202.MetricData.tangentStructure N.presentation).fiberCoordinates

lemma rhoP {g : RiemannianMetric M} (V : Volume g)
    (G : P202.MetricData.RiemannianMetric M.presentation) (hg : Integration.SameMetric g G)
    (a : M) (p : (chart M a).source) :
    Sobolev.rho V.density a p.val =
      chartWeight G (K0 M) (chart M a) (M.compatible (chart_mem_atlas _ a)) p := by
  have hx : p.val ∈ (extChartAt M.model a).source := by rw [extChartAt_source]; exact p.property
  rw [rhoFrame V hx, chartWeight, (density_coordinates G (K0 M) (chart M a)
    (M.compatible (chart_mem_atlas _ a)) p).1]
  unfold P202.VolumeData.gramMatrix Integration.SameMetric at *
  simp only [Support.Integration.frameCoords, hg]
  rfl

lemma representation [CompactSpace M] {g : RiemannianMetric M} (V : Volume g)
    (G : P202.MetricData.RiemannianMetric M.presentation) (hg : Integration.SameMetric g G) :
    IsFiniteMeasure V.measure.μ ∧ ∀ F : C_c(M, ℝ), (∫ x, F x ∂V.measure.μ) =
      P202.VolumeData.integral G F := by
  obtain ⟨μ, hr, hfin, he, _⟩ := measure_chart_exists G
  let : μ.Regular := hr
  have eq : V.measure.μ = μ := by
    apply chartExt
    intro a
    have hs := (chart M a).open_source.measurableSet
    rw [← map_comap_subtype_coe hs, ← map_comap_subtype_coe hs μ, chartComap V a,
      measure_chart_local G μ he (K0 M) (chart M a) (M.compatible (chart_mem_atlas _ a))]
    simp_rw [rhoP V G hg]
  rw [eq]
  exact ⟨⟨hfin univ isCompact_univ⟩,he⟩

lemma rhoCont {g : RiemannianMetric M} (V : Volume g) (a : M) :
    Continuous fun p : (chart M a).source => Sobolev.rho V.density a p.val := by
  simp_rw [rhoP V (Transport.metric g) (Transport.pairing_eq g)]
  exact chartWeight_continuous _ _ _ _

lemma rhoPos {g : RiemannianMetric M} (V : Volume g) (a : M) (p : (chart M a).source) :
    0 < Sobolev.rho V.density a p.val := by
  have hx : p.val ∈ (extChartAt M.model a).source := by rw [extChartAt_source]; exact p.property
  rw [rhoFrame V hx]
  obtain ⟨b,hb⟩ := inFrame a p.val hx
  have h := V.density.positive p.val b
  rw [V.metric] at h
  simpa only [volumeDensity, gram, hb] using h

lemma fullSupport (hn : Closed M) {g : RiemannianMetric M} (V : Volume g) :
    Measure.IsOpenPosMeasure V.measure.μ := by
  let : BoundarylessManifold M.model M := ModelWithCorners.Boundaryless.of_boundary_eq_empty hn.2
  constructor
  rintro U ho ⟨a,ha⟩ hz
  let c := chart M a
  let e := extChartAt M.model a
  let A : Set c.source := Subtype.val ⁻¹' U
  have h : (V.measure.μ.comap (Subtype.val : c.source → M)) A = 0 := by
    rw [(MeasurableEmbedding.subtype_coe c.open_source.measurableSet).comap_apply]
    exact measure_mono_null (image_preimage_subset _ _) hz
  rw [chartComap V a] at h
  have z := withDensity_absolutelyContinuous'
    (μ := MeasureTheory.volume.comap (chartEmbedding c)) (rhoCont V a).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun p => (ENNReal.ofReal_pos.mpr (rhoPos V a p)).ne') h
  rw [(chartEmbedding_measurableEmbedding c).comap_apply] at z
  refine (MeasureTheory.volume.measure_pos_of_mem_nhds (x := e a) ?_).ne' z
  have hU : e.symm (e a) ∈ U := by rwa [e.left_inv (mem_extChartAt_source a)]
  have hT : e.target ∈ 𝓝 (e a) := mem_interior_iff_mem_nhds.mp
    (ModelWithCorners.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  filter_upwards [hT, (continuousAt_extChartAt_symm a).preimage_mem_nhds
    (ho.mem_nhds hU)] with z hz hu
  have hx : e.symm z ∈ c.source := by
    rw [show c.source = e.source from (extChartAt_source _ _).symm]
    exact e.map_target hz
  exact ⟨⟨e.symm z,hx⟩,hu,(Support.AtlasComparison.extValue M a _).symm.trans (e.right_inv hz)⟩

lemma rhoScale {g h : RiemannianMetric M} (V : Volume g) (U : Volume h)
    (a x : M) : Sobolev.rho U.density a x =
      Sobolev.rho V.density a x * ratio h g x := by
  unfold Sobolev.rho ratio
  rw [U.metric, V.metric]
  change volumeDensity h x (basis x) / _ = volumeDensity g x (basis x) / _ * _
  have h0 := (volPos g x).ne'
  rw [div_mul_div_comm, mul_comm (volumeDensity g x _), mul_div_mul_right _ _ h0]

theorem measureFacts (N : Manifold) (hn : Closed N) (g : RiemannianMetric N) (V : Volume g) :
    IsFiniteMeasure V.measure.μ ∧ Measure.IsOpenPosMeasure V.measure.μ ∧
      ∀ (h : RiemannianMetric N) (U : Volume h),
      U.measure.μ = V.measure.μ.withDensity (fun x => ENNReal.ofReal (ratio h g x)) := by
  let : CompactSpace N := hn.1
  refine ⟨(representation V _ (Transport.pairing_eq g)).1, fullSupport hn V, ?_⟩
  intro h U
  apply chartExt
  intro a
  let c := chart N a
  have hs := c.open_source.measurableSet
  have hm : Continuous fun p : c.source => ratio h g p.val := by
    apply ((rhoCont U a).div (rhoCont V a) (fun p => (rhoPos V a p).ne')).congr
    intro p
    dsimp only [Pi.div_apply]
    rw [rhoScale V U, mul_div_cancel_left₀ _ (rhoPos V a p).ne']
  rw [restrict_withDensity hs, ← map_comap_subtype_coe hs, ← map_comap_subtype_coe hs V.measure.μ,
    ← mapDensity (MeasurableEmbedding.subtype_coe hs), chartComap V a, chartComap U a,
    ← withDensity_mul _ (rhoCont V a).measurable.ennreal_ofReal hm.measurable.ennreal_ofReal]
  apply congrArg (Measure.map Subtype.val)
  apply withDensity_congr_ae
  apply Eventually.of_forall
  intro p
  simp only [Pi.mul_apply, rhoScale V U a p.val, ENNReal.ofReal_mul (rhoPos V a p).le]

theorem bridge (N : Manifold) (hn : Closed N) (g : RiemannianMetric N) (V : Volume g)
    (F : C_c(N, ℝ)) : (∫ x, F x ∂V.measure.μ) = P202.VolumeData.integral (Transport.metric g) F := by
  let : CompactSpace N := hn.1
  exact (representation V _ (Transport.pairing_eq g)).2 F

end VolumeComparison

section Time
open Support.SpatialTimeDerivative
open private pull domain chartSmooth timeRate uniqueDomain from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative

variable {I : Set ℝ} {F H : ℝ → M → ℝ}

/-- Smooth dependence of a specified time derivative, also at interval endpoints. -/
lemma timeJoint (hi : Convex ℝ I) (hn : I.Nontrivial) (hf : Joint I F)
    (hd : ∀ s ∈ I, ∀ x, HasDerivWithinAt (fun t => F t x) (H s x) I s) : Joint I H := by
  rintro ⟨s,a⟩ ⟨hs,_⟩
  let e := extChartAt M.model a
  let U := I ×ˢ (univ : Set M)
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ e a :=
    contMDiffAt_extChartAt' (mem_chart_source _ _)
  have hq : ContMDiffAt (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ × Model M) ∞
      (fun p : ℝ × M => (p.1,e p.2)) (s,a) :=
    contMDiffAt_fst.prodMk_space (he.comp (s,a) contMDiffAt_snd)
  have hh := (chartSmooth (F := F) isOpen_univ hf hs (mem_univ a)
    (mem_extChartAt_source a)).fderivWithin_right (m := ∞) (uniqueDomain M hi hn)
    (by simp) ⟨hs,mem_range_self _⟩
  have hc := hh.contMDiffWithinAt.comp (s,a) (hq.contMDiffWithinAt (s := U))
    (by intro p hp; exact ⟨hp.1,mem_range_self _⟩)
  have heq (r : ℝ) (hr : r ∈ I) (x : M) (hx : x ∈ e.source) :
      H r x = fderivWithin ℝ (pull F a) (domain M I) (r,e x) (1,0) := by
    have h := timeRate (S := range M.model) (z := extChartAt M.model a x) (mem_range_self _)
      ((chartSmooth (F := F) isOpen_univ hf hr (mem_univ x) hx).differentiableWithinAt
        (by simp)).hasFDerivWithinAt
    have hu := uniqueDiffOn_convex hi (hi.nontrivial_iff_nonempty_interior.mp hn) r hr
    rw [← h.derivWithin hu, ← (hd r hr x).derivWithin hu]
    simp only [pull, (extChartAt M.model a).left_inv hx]
  apply (hc.clm_apply (contMDiffWithinAt_const (c := ((1 : ℝ), (0 : Model M))))).congr_of_eventuallyEq
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := M.model) a).mem_nhds (mem_extChartAt_source a)))] with p hp he'
    exact heq p.1 hp.1 p.2 he'
  · exact heq s hs a (mem_extChartAt_source a)
end Time

section Regularity
variable {I : Set ℝ} {F : ℝ → M → ℝ} {g : ℝ → RiemannianMetric M}

lemma tauJoint (hi : Convex ℝ I) (hn : I.Nontrivial) {τ : ℝ → ℝ}
    (hd : ∀ s ∈ I, HasDerivWithinAt τ (-1) I s) :
    Joint I (fun s (_ : M) => τ s) := by
  have hu := uniqueDiffOn_convex hi (hi.nontrivial_iff_nonempty_interior.mp hn)
  have h : ContDiffOn ℝ ∞ τ I :=
    (contDiffOn_infty_iff_derivWithin hu).mpr
      ⟨fun s hs => (hd s hs).differentiableWithinAt,
       (contDiffOn_const (c := (-1 : ℝ))).congr fun s hs => (hd s hs).derivWithin (hu s hs)⟩
  exact (contMDiffOn_iff_contDiffOn.mpr h).comp contMDiffOn_fst (fun _ hp => hp.1)

open Support.SpatialTimeDerivative
open private solutionSmooth chartDet from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ConnectionTimeDerivative

private abbrev OnPatch (I : Set ℝ) (a : M) (f : ℝ × M → ℝ) :=
  ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞ f
    (I ×ˢ (extChartAt M.model a).source)

/-- Differentiate df on fixed coordinate vector fields, then subtract the connection term. -/
lemma hessJoint (hi : Convex ℝ I) (hg : SmoothMetrics g I) (hf : Joint I F)
    (a : M) (i j : Fin M.dim) :
    OnPatch I a (fun p => hess (g p.1) (F p.1) p.2 (coordField a i p.2) (coordField a j p.2)) := by
  let U := (extChartAt M.model a).source
  let X := coordField a
  have ho : IsOpen U := isOpen_extChartAt_source a
  have hx (k) : VectorFieldOn M U (X k) := extend_smooth a _
  have h' (k) : OnPatch I a (fun p => d (F p.1) p.2 (X k p.2)) :=
    spatialSmooth (F := F) ho hi (hf.mono (prod_mono Subset.rfl (subset_univ U))) (hx k)
  have h'' := spatialSmooth (F := fun s y => d (F s) y (X j y)) ho hi (h' j) (hx i)
  let W := fun (p : ℝ × M) => nabla (g p.1) (X i) (X j) p.2
  have hw : OnPatch I a (fun p => d (F p.1) p.2 (W p)) := by
    have hh : OnPatch I a (fun p => ∑ k, coframe a k p.2 (W p) * d (F p.1) p.2 (X k p.2)) :=
      fun p hp => ContMDiffWithinAt.sum fun k _ =>
        ((connectionSmooth hi hg ho (hx i) (hx j) a k p ⟨hp.1,hp.2,hp.2⟩).mono
          (fun _ h => ⟨h.1,h.2,h.2⟩)).mul (h' k p hp)
    apply hh.congr
    intro p hp
    exact (congrArg (mfderiv M.model 𝓘(ℝ, ℝ) (F p.1) p.2)
      (coframe_span hp.2 (W p))).symm.trans (by simp only [map_sum, map_smul]; rfl)
  apply (h''.sub hw).congr
  rintro ⟨s,y⟩ ⟨hs,hy⟩
  have hpair (z : M) (v : Tangent M z) :
      (g s).g z (gradient (g s) (F s) z) v = d (F s) z v :=
    ((g s).symm z _ _).trans (dual _ _ _ _)
  have hc := TensorCalculus.compatible M (g s) U ho _ _ _ (hx i)
    ((gradSm (g s) (slice hf hs)).mono (subset_univ U)) (hx j) y hy
  simp only [hpair] at hc
  exact eq_sub_of_add_eq hc.symm

lemma raisedHessJoint (hi : Convex ℝ I) (hg : SmoothMetrics g I) (hf : Joint I F)
    (a : M) (i : Fin M.dim) :
    OnPatch I a (fun p => coframe a i p.2
      (nabla (g p.1) (coordField a i) (gradient (g p.1) (F p.1)) p.2)) := by
  let U := (extChartAt M.model a).source
  let X := coordField a
  have ho : IsOpen U := isOpen_extChartAt_source a
  have hx (k) : VectorFieldOn M U (X k) := extend_smooth a _
  let W := fun (p : ℝ × M) => nabla (g p.1) (X i) (gradient (g p.1) (F p.1)) p.2
  let A := fun p : ℝ × M => Matrix.of fun j k => (g p.1).g p.2 (X j p.2) (X k p.2)
  let b := fun (p : ℝ × M) j => (g p.1).g p.2 (W p) (X j p.2)
  let v := fun (p : ℝ × M) j => coframe a j p.2 (W p)
  refine solutionSmooth (S := I ×ˢ U) A b v (fun j k => hg _ ho _ _ (hx j) (hx k))
    (fun j => hessJoint hi hg hf a i j) (fun p hp => chartDet _ _ _ hp.2) ?_ i
  intro p hp
  funext j
  change _ = (g p.1).g p.2 (W p) (X j p.2)
  rw [(g p.1).symm p.2 (W p)]
  conv_rhs => rw [← coframe_span hp.2 (W p)]
  simp [A, v, X, Matrix.mulVec, dotProduct, mul_comm]

lemma lapJoint (hi : Convex ℝ I) (hg : SmoothMetrics g I) (hf : Joint I F) :
    Joint I (fun s => laplacian (g s) (F s)) := by
  rintro ⟨s,a⟩ ⟨hs,_⟩
  let U := (extChartAt M.model a).source
  have hh : OnPatch I a (fun p => ∑ i, coframe a i p.2
      (nabla (g p.1) (coordField a i) (gradient (g p.1) (F p.1)) p.2)) :=
    fun p hp => ContMDiffWithinAt.sum fun i _ => raisedHessJoint hi hg hf a i p hp
  have he : OnPatch I a (fun p => laplacian (g p.1) (F p.1) p.2) := by
    apply hh.congr
    rintro ⟨r,y⟩ ⟨hr,hy⟩
    let B := firstLinear (g r) (gradSm (g r) (slice hf hr))
    refine (contraction_chart (g r) B hy).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    exact congrArg (coframe a i y) (lower (g r) y
      (nabla (g r) (coordField a i) (gradient (g r) (F r)) y))
  apply (he (s,a) ⟨hs,mem_extChartAt_source a⟩).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (continuous_snd.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := M.model) a).mem_nhds (mem_extChartAt_source a)))] with p h h'
  exact ⟨h.1,h'⟩

/-- The scalar curvature can be recovered from the strictly positive heat
density. In the defect, the equation for f removes both the scalar curvature
and the gradient square. Thus only the scalar Laplacian needs spatial estimates. -/
theorem jointCont (N : Manifold) (G : ℝ → RiemannianMetric N) (J : Set ℝ)
    (hi : Convex ℝ J) (hn : J.Nontrivial) (hg : IsFlow G J)
    (τ : ℝ → ℝ) (f : ℝ → N → ℝ)
    (hp : ∀ t ∈ J, 0 < τ t) (hd : ∀ t ∈ J, HasDerivWithinAt τ (-1) J t)
    (hu : ConjugateHeat G J (fun t => density (τ t) (f t))) :
    let D := fun s => defect (G s) (τ s) (f s)
    let S := fun s => shrink (G s) (τ s) (f s)
    ContinuousOn (fun p : ℝ × N => -laplacian (G p.1) (D p.1) p.2 +
      2 * τ p.1 * pair (G p.1) (S p.1) (S p.1) p.2 * density (τ p.1) (f p.1) p.2)
      (J ×ˢ univ) := by
  intro D S
  let u := fun t => density (τ t) (f t)
  have hU : Joint J u := hu.1
  have hτ := tauJoint (M := N) hi hn hd
  obtain ⟨t,ht⟩ := hn.nonempty
  have hf := jointF (F := f) hi hn ht hp hd hu.1
  have htF : Joint J (fun s => HeatIdentity.rate (G s) (τ s) (f s)) :=
    timeJoint hi hn hf fun s hs x => fRate x hs hp (hd s hs) hu (slice hf hs)
  have htU := timeJoint (H := fun s x => -laplacian (G s) (u s) x + scalar (G s) x * u s x)
    hi hn hU hu.2
  have hR : Joint J (fun s => scalar (G s)) := by
    apply ((htU.add (lapJoint hi hg.1 hU)).div₀ hU
      (fun p h => (pos p.2 (f p.1) (hp p.1 h.1)).ne')).congr
    rintro ⟨s,x⟩ ⟨hs,_⟩
    change scalar (G s) x = (-laplacian (G s) (u s) x + scalar (G s) x * u s x +
      laplacian (G s) (u s) x) / u s x
    rw [eq_div_iff (show u s x ≠ 0 from (pos x _ (hp s hs)).ne')]
    ring
  have hD : Joint J D := by
    apply ((((hτ.mul ((lapJoint hi hg.1 hf).sub htF)).add hf).sub
      (contMDiffOn_const (c := (N.dim : ℝ) / 2))).mul hU).congr
    rintro ⟨s,x⟩ ⟨hs,_⟩
    change defect (G s) (τ s) (f s) x = (τ s * (laplacian (G s) (f s) x -
      HeatIdentity.rate (G s) (τ s) (f s) x) + f s x - (N.dim : ℝ) / 2) * u s x
    unfold defect HeatIdentity.rate u
    have := hp s hs
    congr 1
    field_simp
    ring
  let dD := fun s x => -laplacian (G s) (D s) x + scalar (G s) x * D s x +
    2 * τ s * pair (G s) (S s) (S s) x * u s x
  have htD : Joint J dD := timeJoint hi hn hD
    (fun s hs x => localConjugateHeat N G J hi hg τ f hp hd hu s hs x)
  apply (htD.sub (hR.mul hD)).continuousOn.congr
  intro p _
  dsimp only [Pi.sub_apply, Pi.mul_apply, dD, u]
  ring

end Regularity
end IndexGeometry.GEO12.EntropyProof

namespace IndexGeometry.GEO12
open EntropyProof
theorem perelmanEntropy : Specs.IndexGeometry.GEO12.perelmanEntropy :=
  assemble measureFacts (laplacianZero bridge) jointCont
end IndexGeometry.GEO12
