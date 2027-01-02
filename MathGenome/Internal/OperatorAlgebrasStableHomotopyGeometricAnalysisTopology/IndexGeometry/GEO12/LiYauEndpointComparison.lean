import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Geometry.Manifold.WhitneyEmbedding
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Integration
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.InnerProductSpace.Positive
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.LiYauEndpointComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Bochner
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Endpoint comparison for the compact scalar heat equation

The first part localizes the parent Li–Yau calculation to a smooth open strip.
At its left endpoint, traceEstimate uses shiftedHarnack on shrinking neighborhoods
of closed sets with pointwise bounds. The estimate only needs signed mass control
against smooth cutoffs. tubeOfGreen and positivePart supply the two integral
inequalities. The last part constructs the cutoffs by Euclidean convolution
and bounds their Laplacians using touching quadratics. -/

open Set Filter Topology Real
noncomputable section
namespace IndexGeometry.GEO12.LiYau.Endpoint
variable {B : ℝ}

/-- The reaction inequality is needed only at spatial maxima of q. -/
theorem maximum {X : Type} [TopologicalSpace X] [CompactSpace X]
    {n : ℝ} (hn : 0 < n) (q : ℝ → X → ℝ)
    (hc : ContinuousOn (Function.uncurry q) (Ioo 0 B ×ˢ univ))
    (hp : ∀ r ∈ Ioo 0 B, ∀ x, (∀ y, q r y ≤ q r x) →
      ∃ d, HasDerivAt (fun z => q z x) d r ∧ n*d ≤ -2*(q r x)^2)
    (t : ℝ) (ht : t ∈ Ioo 0 B) (x : X) : q t x ≤ n / (2*t) := by
  suffices t * q t x ≤ n/2 by
    apply (le_div_iff₀ (by have := ht.1; positivity : 0 < 2*t)).2
    linarith
  have lim : Tendsto (fun a : ℝ => (t-a)*q t x) (𝓝[>] 0) (𝓝 (t*q t x)) := by
    simpa using ((tendsto_const_nhds (x := t)).sub
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0))).mul_const (q t x)
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht.1)]
    with a (ha : 0 < a) (hat : a < t)
  let F := fun p : ℝ × X => (p.1-a)*q p.1 p.2
  have hF : ContinuousOn F (Icc a t ×ˢ univ) :=
    (continuous_fst.sub continuous_const).continuousOn.mul
      (hc.mono fun _ h => ⟨⟨ha.trans_le h.1.1,h.1.2.trans_lt ht.2⟩,trivial⟩)
  obtain ⟨⟨r,y⟩,⟨hr,_⟩,hm⟩ := (isCompact_Icc.prod isCompact_univ).exists_isMaxOn
    ⟨(t,x),right_mem_Icc.mpr hat.le,trivial⟩ hF
  have H (s : ℝ) (hs : s ∈ Icc a t) (z : X) :
      (s-a)*q s z ≤ (r-a)*q r y := hm (a := (s,z)) ⟨hs,trivial⟩
  apply (H t (right_mem_Icc.mpr hat.le) x).trans
  by_contra! h
  have har : a < r := hr.1.lt_of_ne (by rintro rfl; simp at h; linarith)
  obtain ⟨d,hd,hdq⟩ := hp r ⟨ha.trans har,hr.2.trans_lt ht.2⟩ y fun z =>
    le_of_mul_le_mul_left (H r hr z) (sub_pos.mpr har)
  have ds := (hasDerivWithinAt_iff_tendsto_slope' (show r ∉ Iio r by simp)).mp
    (((hasDerivAt_id' r).sub_const a |>.mul hd).hasDerivWithinAt)
  have hs : 0 ≤ 1*q r y + (r-a)*d := by
    apply ge_of_tendsto ds
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds har)]
      with s (hs : s < r) (ha' : a < s)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr
      (H s ⟨ha'.le,hs.le.trans hr.2⟩ y)) (sub_nonpos.mpr hs.le)
  have hy := pos_of_mul_pos_right (show 0 < (r-a)*q r y by linarith) (sub_pos.mpr har).le
  linarith [mul_le_mul_of_nonneg_left hdq (sub_pos.mpr har).le,
    mul_nonneg hn.le hs, mul_lt_mul_of_pos_right h hy]

open Geometry
variable {M : Manifold} (g : RiemannianMetric M)

def energy (f : M → ℝ) (x : M) :=
  g.g x (gradient g f x) (gradient g f x)

theorem reaction (hn : 1 ≤ M.dim) (hric : ∀ x v, 0 ≤ ricci g x v v)
    (f : M → ℝ) (hf : ScalarOn M univ f) (x : M)
    (hgrad : gradient g (laplacian g f) x = 0)
    (hmin : 0 ≤ laplacian g (laplacian g f) x)
    (htrace : (laplacian g f x)^2 ≤ (M.dim : ℝ)*Bochner.hessianSq g f x)
    {d : ℝ} (he : d = -laplacian g (laplacian g f) x - laplacian g (energy g f) x) :
    (M.dim : ℝ)*d ≤ -2*(-laplacian g f x)^2 := by
  have b := Bochner.scalarBochner M g f hf x
  dsimp only at b
  rw [hgrad, map_zero] at b
  have h : d ≤ -2 * Bochner.hessianSq g f x := by
    unfold energy at he
    linarith [hric x (gradient g f x)]
  have hn' : (0:ℝ) < M.dim := by exact_mod_cast Nat.lt_of_succ_le hn
  linarith [mul_le_mul_of_nonneg_left h hn'.le]

theorem square (x : M) (v w : Tangent M x) :
    -(g.g x w w)/4 ≤ g.g x v v + g.g x v w := by
  have h : 0 ≤ g.g x (v+v+w) (v+v+w) := by
    by_cases he : v+v+w = 0
    · simp [he]
    exact (g.positive _ _ he).le
  simp only [map_add, LinearMap.add_apply, g.symm x w v] at h
  linarith

open Transport.Native

lemma tracePositive (x : M) (A : Tangent M x → Tangent M x) :
    0 ≤ traceMetric g x (fun u v => g.g x (A u) (A v)) := by
  let B := basis x
  obtain ⟨m,V,h⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp
    (gramPositive g x B).inv.posSemidef
  have he (i j) : (gram g x (basis x))⁻¹ i j = ∑ k, V k i * V k j := by
    change (gram g x B)⁻¹ i j = _
    rw [h]
    simp [Matrix.sum_apply, Matrix.vecMulVec]
  unfold traceMetric
  simp_rw [he, Finset.sum_mul]
  let q := fun k i j => V k i * V k j * g.g x (A (basis x i)) (A (basis x j))
  change 0 ≤ ∑ i, ∑ j, ∑ k, q k i j
  have eq (i) : (∑ j, ∑ k, q k i j) = ∑ k, ∑ j, q k i j := Finset.sum_comm
  simp_rw [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  let v := ∑ i, V k i • A (basis x i)
  have hv : 0 ≤ g.g x v v := by
    by_cases hz : v = 0
    · simp [hz]
    exact (g.positive x v hz).le
  simpa only [v,q,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc,g.symm] using hv

lemma traceId (x : M) : traceMetric g x (fun u v => g.g x u v) = M.dim := by
  have h := Matrix.nonsing_inv_mul (gram g x (basis x))
    (isUnit_iff_ne_zero.mpr (gramPositive g x (basis x)).det_pos.ne')
  have e (i : Fin M.dim) := congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i i) h
  have he (i : Fin M.dim) :
      (∑ j, (gram g x (basis x))⁻¹ i j * g.g x (basis x i) (basis x j)) = 1 := by
    simpa only [Matrix.mul_apply,Matrix.one_apply_eq,show ∀ j, gram g x (basis x) j i =
      g.g x (basis x i) (basis x j) from fun j => g.symm x _ _] using e i
  simp [traceMetric,he]

theorem hessianTrace (hn : 1 ≤ M.dim) (f : M → ℝ) (x : M) :
    (laplacian g f x)^2 ≤ (M.dim : ℝ)*Bochner.hessianSq g f x := by
  let A := leviCivita g (gradient g f) x
  let n := (M.dim : ℝ)
  let l := laplacian g f x
  have hp := tracePositive g x (fun u => n • A u - l • u)
  have eq (u v : Tangent M x) :
      g.g x (n • A u - l • u) (n • A v - l • v) =
      n^2*g.g x (A u) (A v) - n*l*g.g x (A u) v -
      n*l*g.g x (A v) u + l^2*g.g x u v := by
    simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
      g.symm x u (A v)]
    ring
  simp_rw [eq] at hp
  have add (P Q : Tangent M x → Tangent M x → ℝ) :
      traceMetric g x (fun u v => P u v + Q u v) = traceMetric g x P + traceMetric g x Q := by
    simp only [traceMetric,mul_add,Finset.sum_add_distrib]
  have mul (c : ℝ) (P : Tangent M x → Tangent M x → ℝ) :
      traceMetric g x (fun u v => c * P u v) = c * traceMetric g x P := by
    simp only [traceMetric,Finset.mul_sum,mul_left_comm c]
  rw [add,TensorCalculus.trace_sub,TensorCalculus.trace_sub,mul,mul,mul,mul,
    traceId,TensorCalculus.trace_swap g (x := x) (fun u v => g.g x (A u) v)] at hp
  change 0 ≤ n^2*Bochner.hessianSq g f x - n*l*l - n*l*l + l^2*n at hp
  change l^2 ≤ n * Bochner.hessianSq g f x
  have hn' : 0 < n := by unfold n; exact_mod_cast Nat.lt_of_succ_le hn
  apply le_of_mul_le_mul_left _ hn'
  linarith


open TensorCalculus
open scoped Manifold ContDiff
set_option maxHeartbeats 800000

lemma gradPair (f : M → ℝ) (x : M) (v : Tangent M x) :
    g.g x v (gradient g f x) = d f x v :=
  metricDual M g x (Bochner.df f x) v

lemma gradSmooth {f : M → ℝ} (hf : ScalarOn M univ f) :
    VectorFieldOn M univ (gradient g f) :=
  raised_smooth g isOpen_univ (Bochner.df_smooth hf)

lemma divProduct {f : M → ℝ} (hf : ScalarOn M univ f)
    {Y : TangentField M} (hY : VectorFieldOn M univ Y) (x : M) :
    divergence g (f • Y) x = g.g x (Y x) (gradient g f x) + f x * divergence g Y x := by
  have e (v : Tangent M x) :
      leviCivita g (f • Y) x v = d f x v • Y x + f x • leviCivita g Y x v := by
    have h := nabla_leibniz g (diff_scalar_on isOpen_univ (mem_univ x) hf)
      (diff_extend v) (diff_of_smooth isOpen_univ (mem_univ x) hY)
    simp only [nabla,act,extend_self] at h
    exact h
  have et := trace_swap g (x := x) (fun v w => d f x w * g.g x (Y x) v)
  unfold divergence
  simp only [e,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
  rw [show ∀ A B : Tangent M x → Tangent M x → ℝ,
      traceMetric g x (fun u v => A u v + B u v) = traceMetric g x A + traceMetric g x B by
        intros; simp only [traceMetric,mul_add,Finset.sum_add_distrib], et]
  simp only [traceMetric,Geometry.gradient,sharp,map_sum,map_smul,smul_eq_mul,Finset.mul_sum,
    mul_assoc,mul_left_comm,mul_comm]

lemma logSmooth {f : M → ℝ} (hf : ScalarOn M univ f) (hp : ∀ x, 0 < f x) :
    ScalarOn M univ (log ∘ f) := by
  intro x hx
  exact (((Real.contDiffAt_log (n := ∞)).mpr (hp x).ne').contMDiffAt.comp x
    (hf.contMDiffAt (isOpen_univ.mem_nhds hx))).contMDiffWithinAt

lemma gradLog {f : M → ℝ} (hf : ScalarOn M univ f) (hp : ∀ x, 0 < f x) :
    gradient g f = f • gradient g (log ∘ f) := by
  funext x
  apply metric_ext g
  intro i
  rw [Pi.smul_apply',map_smul,gradPair,gradPair,smul_eq_mul]
  have h := Real.hasDerivAt_log (hp x).ne'
  unfold d
  rw [mfderiv_comp x h.differentiableAt.mdifferentiableAt
    (diff_scalar_on isOpen_univ (mem_univ x) hf), mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  change _ = f x * (d f x (basis x i) * (f x)⁻¹)
  rw [mul_comm (d f x (basis x i)), mul_inv_cancel_left₀ (hp x).ne']
  rfl

lemma logHeat {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x) (t : ℝ) (ht : 0 < t) (x : M) :
    deriv (fun r => log (u r x)) t =
      laplacian g (log ∘ u t) x + energy g (log ∘ u t) x := by
  obtain ⟨hf,hd⟩ := hu t ht
  rw [((hd x).log (hp t ht x).ne').deriv]
  have H := gradLog g hf (hp t ht)
  unfold laplacian
  rw [H, divProduct g hf (gradSmooth g (logSmooth hf (hp t ht))), H,
    Pi.smul_apply', map_smul, smul_eq_mul, div_eq_iff (hp t ht x).ne']
  unfold energy
  ring

lemma lapSmooth {f : M → ℝ} (hf : ScalarOn M univ f) : ScalarOn M univ (laplacian g f) := by
  have h := gradSmooth g hf
  apply contraction_smooth g (Bochner.firstLinear g h) isOpen_univ
  intro V hv hs Y Z hy hz
  exact g.smooth V hv _ _ (nabla_smooth g hv hy (h.mono hs)) hz

set_option backward.isDefEq.respectTransparency false in
lemma curveDeriv {c : ℝ → M} {X : TangentField M} {t : ℝ}
    (hc : IsMIntegralCurveAt c X t) {f : M → ℝ} (hf : DiffScalar (c t) f) :
    HasDerivAt (f ∘ c) (d f (c t) (X (c t))) t := by
  rw [hasDerivAt_iff_hasFDerivAt, ← hasMFDerivAt_iff_hasFDerivAt]
  apply (HasMFDerivAt.comp t hf.hasMFDerivAt hc.hasMFDerivAt).congr_mfderiv
  ext a
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul]
  rfl

lemma minSecond {f : M → ℝ} (hf : ScalarOn M univ f) {x : M}
    (hx : M.model.IsInteriorPoint x) (hm : ∀ y, f x ≤ f y) (v : Tangent M x) :
    d f x v = 0 ∧ 0 ≤ d (fun y => d f y (extend x v y)) x v := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx' := mem_extChartAt_source (I := M.model) x
  have hv := (extend_smooth x v).contMDiffAt (ho.mem_nhds hx')
  obtain ⟨c,hc,h⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (v := extend x v)
    0 (hv.of_le (by simp)) hx
  have hmin : IsLocalMin (f ∘ c) 0 := by
    filter_upwards with t
    simpa [Function.comp,hc] using hm (c t)
  have he : deriv (f ∘ c) =ᶠ[𝓝 0] (fun y => d f y (extend x v y)) ∘ c := by
    filter_upwards [eventually_eventually_nhds.mpr h] with t ht
    exact (curveDeriv (X := extend x v) ht
      (diff_scalar_on isOpen_univ (mem_univ (c t)) hf)).deriv
  constructor
  · have he0 := he.self_of_nhds.symm.trans hmin.deriv_eq_zero
    change d f (c 0) (extend x v (c 0)) = 0 at he0
    rwa [hc,extend_self] at he0
  have hf' := directional_smooth ho (hf.mono (subset_univ _)) (extend_smooth x v)
  have hh := (curveDeriv h (diff_scalar_on ho (by rw [hc]; exact hx') hf')).deriv
  have hh' := he.deriv_eq.trans hh
  rw [hc,extend_self] at hh'
  rw [← hh']
  by_contra! hn
  have hmax := isLocalMax_of_deriv_deriv_neg hn hmin.deriv_eq_zero
    (curveDeriv h (diff_scalar_on isOpen_univ (mem_univ _) hf)).continuousAt
  have ec : f ∘ c =ᶠ[𝓝 0] fun _ => (f ∘ c) 0 :=
    (hmin.and hmax).mono fun _ hz => le_antisymm hz.2 hz.1
  rw [ec.deriv.deriv_eq] at hn
  simp at hn

lemma traceNonneg (x : M) (A : Tangent M x →ₗ[ℝ] Tangent M x →ₗ[ℝ] ℝ)
    (hp : ∀ v, 0 ≤ A v v) :
    0 ≤ traceMetric g x (fun u v => A u v) := by
  let B := basis x
  obtain ⟨m,V,h⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp
    (gramPositive g x B).inv.posSemidef
  have he (i j) : (gram g x (basis x))⁻¹ i j = ∑ k, V k i * V k j := by
    change (gram g x B)⁻¹ i j = _
    rw [h]
    simp [Matrix.sum_apply, Matrix.vecMulVec]
  unfold traceMetric
  simp_rw [he, Finset.sum_mul]
  let q := fun k i j => V k i * V k j * A (basis x i) (basis x j)
  change 0 ≤ ∑ i, ∑ j, ∑ k, q k i j
  have eq (i) : (∑ j, ∑ k, q k i j) = ∑ k, ∑ j, q k i j := Finset.sum_comm
  simp_rw [eq]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro k _
  have hv := hp (∑ i, V k i • basis x i)
  rw [Finset.sum_comm]
  simpa only [q,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm] using hv

lemma minTest (hc : Closed M) {f : M → ℝ} (hf : ScalarOn M univ f) {x : M}
    (hm : ∀ y, f x ≤ f y) : gradient g f x = 0 ∧ 0 ≤ laplacian g f x := by
  letI : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.mp hc.2
  have ht := minSecond hf BoundarylessManifold.isInteriorPoint hm
  constructor
  · apply metric_ext g
    intro i
    rw [gradPair,map_zero]
    exact (ht _).1
  apply traceNonneg g x (Bochner.firstLinear g (gradSmooth g hf) x)
  intro v
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have e := covectorD_eval g ho hx (α := Bochner.df f)
    (fun B hb _ => Bochner.df_smooth hf B hb (subset_univ _))
    (extend_smooth x v) (extend_smooth x v)
  simp only [covectorD,dualD,nabla,extend_self] at e
  change 0 ≤ g.g x (leviCivita g (raised g (Bochner.df f)) x v) v
  rw [e]
  change 0 ≤ d (fun y => d f y (extend x v y)) x v - d f x _
  rw [(ht _).1, sub_zero]
  exact (ht v).2

/-- Reduction to joint continuity and time differentiation of the log Laplacian.
All spatial regularity here follows from the scalar heat predicate. -/
theorem differentialEstimate (hM : Closed M) (hn : 1 ≤ M.dim)
    (hric : ∀ x v, 0 ≤ ricci g x v v)
    {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    (hc : ContinuousOn (fun p : ℝ × M => laplacian g (log ∘ u p.1) p.2)
      (Ioo 0 B ×ˢ univ))
    (hd : ∀ t ∈ Ioo 0 B, ∀ x, HasDerivAt (fun r => laplacian g (log ∘ u r) x)
      (laplacian g (laplacian g (log ∘ u t)) x + laplacian g (energy g (log ∘ u t)) x) t)
    (t : ℝ) (ht : t ∈ Ioo 0 B) (x : M) :
    energy g (log ∘ u t) x - deriv (fun r => log (u r x)) t ≤ (M.dim : ℝ)/(2*t) := by
  letI : CompactSpace M := hM.1
  rw [logHeat g hu hp t ht.1 x, show ∀ a b : ℝ, a - (b+a) = -b by intros; ring]
  refine maximum (n := M.dim) (by exact_mod_cast Nat.lt_of_succ_le hn)
    (fun r y => -laplacian g (log ∘ u r) y) hc.neg ?_ t ht x
  intro r hr y hm
  have hf := logSmooth (hu r hr.1).1 (hp r hr.1)
  obtain ⟨hg,hl⟩ := minTest g hM (lapSmooth g hf) (x := y)
    fun z => neg_le_neg_iff.mp (hm z)
  exact ⟨_, (hd r hr y).neg, reaction g hn hric _ hf y hg hl
    (hessianTrace g hn _ y) (by ring)⟩

open MeasureTheory (integral_eq_lintegral_of_nonneg_ae setLIntegral_congr_fun setIntegral_congr_set Ioc_ae_eq_Icc)

def speed (c : ℝ → M) (r : ℝ) :=
  sqrt (g.g (c r) (velocity c Geometry.unitInterval r) (velocity c Geometry.unitInterval r))

lemma speedSq (c : ℝ → M) (r : ℝ) :
    speed g c r ^ 2 = g.g (c r) (velocity c Geometry.unitInterval r) (velocity c Geometry.unitInterval r) := by
  apply Real.sq_sqrt
  by_cases h : velocity c Geometry.unitInterval r = 0
  · simp [h]
  exact (g.positive _ _ h).le

set_option backward.isDefEq.respectTransparency false in
lemma pathClock {c : ℝ → M} (h : ContinuousOn (speed g c) Geometry.unitInterval)
    {s t : ℝ} (hs : s < t) {D : ℝ} (hd : (length g c Geometry.unitInterval).toReal < D) :
    ∃ τ : ℝ → ℝ, τ 0 = s ∧ τ 1 = t ∧ Continuous τ ∧
      MapsTo τ Geometry.unitInterval (Icc s t) ∧
      ∀ r ∈ Ioo (0:ℝ) 1, ∃ a, HasDerivAt τ a r ∧ 0 < a ∧
        speed g c r ≤ a * (D/(t-s)) := by
  let v := fun r => speed g c (projIcc (0:ℝ) 1 zero_le_one r)
  have hv : Continuous v := h.domRestrict.comp continuous_projIcc
  have e (r : ℝ) (hr : r ∈ Geometry.unitInterval) : v r = speed g c r := by
    simp [v,projIcc_of_mem _ hr]
  let L := (length g c Geometry.unitInterval).toReal
  have hl : (∫ r in (0:ℝ)..1, v r) = L := by
    rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_set Ioc_ae_eq_Icc,
      integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall (fun r => show 0 ≤ v r from Real.sqrt_nonneg _))
        hv.aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    apply setLIntegral_congr_fun measurableSet_Icc
    intro r hr
    exact congrArg ENNReal.ofReal (e r hr)
  let b := (t-s)/D
  have hD : 0 < D := ENNReal.toReal_nonneg.trans_lt hd
  have hb : 0 < b := div_pos (sub_pos.mpr hs) hD
  let τ := fun r => s + b * ((∫ z in (0:ℝ)..r, v z) + (D-L)*r)
  have derivτ (r : ℝ) : HasDerivAt τ (b*(v r + (D-L))) r := by
    have hv' := intervalIntegral.integral_hasDerivAt_right (hv.intervalIntegrable 0 r)
      hv.aestronglyMeasurable.stronglyMeasurableAtFilter hv.continuousAt
    simpa only [mul_one,Pi.add_apply,τ] using
      (((hv'.add ((hasDerivAt_id' r).const_mul (D-L))).const_mul b).const_add s)
  have pos (r : ℝ) : 0 < b*(v r + (D-L)) :=
    mul_pos hb (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (sub_pos.mpr hd))
  have hm := monotone_of_deriv_nonneg (fun r => (derivτ r).differentiableAt)
    (fun r => (derivτ r).deriv.symm ▸ (pos r).le)
  have h0 : τ 0 = s := by simp [τ]
  have h1 : τ 1 = t := by
    simp only [τ,hl,mul_one,add_sub_cancel]
    unfold b
    field_simp
    <;> ring
  refine ⟨τ,h0,h1,continuous_iff_continuousAt.mpr (fun r => (derivτ r).continuousAt),
    fun r hr => ⟨h0 ▸ hm hr.1,h1 ▸ hm hr.2⟩,?_⟩
  intro r hr
  refine ⟨_,derivτ r,pos r,?_⟩
  rw [← e r ⟨hr.1.le,hr.2.le⟩, mul_comm b,mul_assoc,
    show b * (D/(t-s)) = 1 by unfold b; have := sub_pos.mpr hs; field_simp, mul_one]
  exact le_add_of_nonneg_right (sub_nonneg.mpr hd.le)

lemma movingBound (x : M) (X V : Tangent M x) {b a K N : ℝ}
    (ha : 0 < a) (hv : g.g x V V ≤ (a*K)^2) (hy : g.g x X X - b ≤ N) :
    0 ≤ b*a + g.g x X V + (K^2/4)*a + N*a := by
  have h := square g x (a • X) V
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  apply nonneg_of_mul_nonneg_left _ ha
  linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg a)]

set_option backward.isDefEq.respectTransparency false in
lemma pathChain {f : ℝ → M → ℝ} {τ : ℝ → ℝ} {c : ℝ → M} {r a : ℝ}
    (hf : MDifferentiableAt ((modelWithCornersSelf ℝ ℝ).prod M.model) (modelWithCornersSelf ℝ ℝ)
      (Function.uncurry f) (τ r,c r))
    (ht : HasDerivAt τ a r) (hc : MDifferentiableAt (modelWithCornersSelf ℝ ℝ) M.model c r) :
    HasDerivAt (fun z => f (τ z) (c z))
      (deriv (fun z => f z (c r)) (τ r)*a +
       d (f (τ r)) (c r) (mfderiv (modelWithCornersSelf ℝ ℝ) M.model c r (1:ℝ))) r := by
  have hp := ht.differentiableAt.mdifferentiableAt.prodMk hc
  have hh := hf.comp r hp
  have h := hh.differentiableAt.hasDerivAt
  apply h.congr_deriv
  refine Eq.trans (b := mfderiv (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) (Function.uncurry f ∘ fun z => (τ z,c z)) r (1:ℝ)) ?_ ?_
  · rw [mfderiv_eq_fderiv]; rfl
  rw [mfderiv_comp r hf hp, mfderiv_prod_eq_add_comp hf,
    mfderiv_prodMk ht.differentiableAt.mdifferentiableAt hc]
  change @id ℝ (mfderiv (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) (fun z => f z (c r)) (τ r) (mfderiv (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) τ r (1:ℝ)) ) + d (f (τ r)) (c r) (mfderiv (modelWithCornersSelf ℝ ℝ) M.model c r (1:ℝ)) = _
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv]
  change fderiv ℝ (fun z => f z (c r)) (τ r) (fderiv ℝ τ r 1) + _ = _
  rw [fderiv_apply_one_eq_deriv, ht.deriv, fderiv_eq_deriv_mul]

theorem harnackLength {u : ℝ → M → ℝ} (hu : ∀ r, 0 < r → ∀ z, 0 < u r z)
    (hy : ∀ r ∈ Ioo 0 B, ∀ z, energy g (log ∘ u r) z -
      deriv (fun a => log (u a z)) r ≤ (M.dim : ℝ)/(2*r))
    (hj : ∀ r ∈ Ioo 0 B, ∀ z, MDifferentiableAt ((modelWithCornersSelf ℝ ℝ).prod M.model) (modelWithCornersSelf ℝ ℝ)
      (Function.uncurry (fun a => log ∘ u a)) (r,z))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htB : t < B)
    (c : ℝ → M) (hc : ContMDiffOn (modelWithCornersSelf ℝ ℝ) M.model 1 c Geometry.unitInterval)
    (hv : ContinuousOn (speed g c) Geometry.unitInterval)
    {D : ℝ} (hd : (length g c Geometry.unitInterval).toReal < D) :
    u s (c 0) ≤ u t (c 1) * (t/s)^((M.dim : ℝ)/2) * exp (D^2/(4*(t-s))) := by
  obtain ⟨τ,h0,h1,hτ,hmap,hder⟩ := pathClock g hv hst hd
  let k := (D/(t-s))^2/4
  let n := (M.dim : ℝ)
  let F := fun r => log (u (τ r) (c r)) + k*τ r + n/2 * log (τ r)
  have pos (r) (hr : r ∈ Geometry.unitInterval) := hs.trans_le (hmap hr).1
  have hcont : ContinuousOn F (Icc 0 1) := by
    intro r hr
    have h := (hj _ ⟨pos r hr,(hmap hr).2.trans_lt htB⟩ (c r)).continuousAt.comp_continuousWithinAt_of_eq
      (hτ.continuousWithinAt.prodMk (hc.continuousOn r hr)) rfl
    exact (h.add (continuousWithinAt_const.mul hτ.continuousWithinAt)).add
      (continuousWithinAt_const.mul (hτ.continuousWithinAt.log (pos r hr).ne'))
  have diff (r : ℝ) (hr : r ∈ interior (Icc (0:ℝ) 1)) :
      ∃ d, HasDerivAt F d r ∧ 0 ≤ d := by
    have hmem : Geometry.unitInterval ∈ 𝓝 r := mem_interior_iff_mem_nhds.mp hr
    have hp := pos r (mem_of_mem_nhds hmem)
    rw [interior_Icc] at hr
    obtain ⟨a,ha,ha',hb⟩ := hder r hr
    have h := pathChain (hj _ ⟨hp,(hmap (mem_of_mem_nhds hmem)).2.trans_lt htB⟩ _) ha
      ((hc.contMDiffAt hmem).mdifferentiableAt (by simp))
    refine ⟨_,(h.add (ha.const_mul k)).add ((ha.log hp.ne').const_mul (n/2)),?_⟩
    have H := movingBound g (c r) (gradient g (log ∘ u (τ r)) (c r))
      (velocity c Geometry.unitInterval r) ha'
      ((speedSq g c r).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2))
      (hy _ ⟨hp,(hmap (mem_of_mem_nhds hmem)).2.trans_lt htB⟩ (c r))
    rw [g.symm _ (gradient g _ _),gradPair] at H
    unfold velocity at H
    rw [mfderivWithin_of_mem_nhds hmem] at H
    rw [show n/2*(a/τ r) = n/(2*τ r)*a by ring]
    exact H
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
    (fun r hr => (diff r hr).choose_spec.1.differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [(diff r hr).choose_spec.1.deriv]; exact (diff r hr).choose_spec.2)
  have H := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [F,h0,h1,n] at H
  have ht := hs.trans hst
  have hut := hu t ht (c 1)
  apply (Real.log_le_log_iff (hu s hs _) (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_exp, log_mul hut.ne' (by positivity),
    log_rpow (by positivity), log_div ht.ne' hs.ne']
  have hk : D^2/(4*(t-s)) = k*(t-s) := by
    have := sub_pos.mpr hst
    unfold k
    field_simp
  rw [hk]
  linarith

theorem harnackDistance {u : ℝ → M → ℝ} (hu : ∀ r, 0 < r → ∀ z, 0 < u r z)
    (hy : ∀ r ∈ Ioo 0 B, ∀ z, energy g (log ∘ u r) z -
      deriv (fun a => log (u a z)) r ≤ (M.dim : ℝ)/(2*r))
    (hj : ∀ r ∈ Ioo 0 B, ∀ z, MDifferentiableAt ((modelWithCornersSelf ℝ ℝ).prod M.model) (modelWithCornersSelf ℝ ℝ)
      (Function.uncurry (fun a => log ∘ u a)) (r,z))
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (htB : t < B)
    (x y : M) (hfin : distance g x y ≠ ⊤)
    (hv : ∀ c : ℝ → M, ContMDiffOn (modelWithCornersSelf ℝ ℝ) M.model 1 c
      Geometry.unitInterval → ContinuousOn (speed g c) Geometry.unitInterval) :
    u s x ≤ u t y * (t/s)^((M.dim : ℝ)/2) *
      exp ((distance g x y).toReal^2/(4*(t-s))) := by
  let F := fun D : ℝ => u t y * (t/s)^((M.dim : ℝ)/2) * exp (D^2/(4*(t-s)))
  have hF : Continuous F := by unfold F; fun_prop
  apply ge_of_tendsto (hF.continuousWithinAt (s := Ioi (distance g x y).toReal)
    (x := (distance g x y).toReal))
  filter_upwards [self_mem_nhdsWithin] with D (hD : (distance g x y).toReal < D)
  have hh := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hD
  rw [ENNReal.ofReal_toReal hfin] at hh
  unfold distance at hh
  simp only [iInf_lt_iff] at hh
  obtain ⟨c,hc,hx,hy',hl⟩ := hh
  simpa only [F,hx,hy'] using harnackLength g hu hy hj hs hst htB c hc (hv c hc)
    (ENNReal.toReal_lt_of_lt_ofReal hl)

open scoped Manifold
local notation "RModel" => modelWithCornersSelf ℝ ℝ

lemma velocityContinuous {c : ℝ → M}
    (hc : ContMDiffOn RModel M.model 1 c Geometry.unitInterval) :
    ContinuousOn (fun r => (⟨c r, velocity c Geometry.unitInterval r⟩ :
      TangentBundle M.model M)) Geometry.unitInterval := by
  let one := fun r : ℝ => (⟨r, (1:ℝ)⟩ : TangentBundle RModel ℝ)
  have h : ContMDiff RModel ((RModel).prod RModel) ∞ one := by
    intro r
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    exact contDiffAt_const
  exact (hc.continuousOn_tangentMapWithin le_rfl
    (uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn).comp h.continuous.continuousOn (fun _ hr => hr)

lemma speedContinuous (c : ℝ → M)
    (hc : ContMDiffOn RModel M.model 1 c Geometry.unitInterval) :
    ContinuousOn (speed g c) Geometry.unitInterval := by
  intro r hr
  let x := c r
  let V := velocity c Geometry.unitInterval
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hco (i : Fin M.dim) :
      ContinuousWithinAt (fun t => coframe x i (c t) (V t)) Geometry.unitInterval r := by
    have he : ContMDiffAt M.model (modelWithCornersSelf ℝ (Model M)) ∞
        (extChartAt M.model x) x := contMDiffAt_extChartAt' (by simpa using hx)
    have ht := he.contMDiffAt_tangentMap (X := (⟨x,V r⟩ : TangentBundle M.model M))
      (m := ∞) (by simp)
    have hs := (contMDiff_snd_tangentBundle_modelSpace (Model M)
      (modelWithCornersSelf ℝ (Model M)) (n := ∞)).contMDiffAt.comp _ ht
    have hp := ((ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).contMDiff.contMDiffAt.comp _ hs)
    exact hp.continuousAt.comp_continuousWithinAt_of_eq (velocityContinuous hc r hr) rfl
  have hmetric (i j : Fin M.dim) :
      ContinuousWithinAt (fun t => g.g (c t) (coordField x i (c t)) (coordField x j (c t)))
        Geometry.unitInterval r := by
    have h := g.smooth _ ho _ _ (extend_smooth x (basis x i)) (extend_smooth x (basis x j))
    exact (h.continuousOn.continuousAt (ho.mem_nhds hx)).comp_continuousWithinAt_of_eq
      (hc.continuousOn r hr) rfl
  apply ContinuousWithinAt.sqrt
  let W := fun t => ∑ i, coframe x i (c t) (V t) • coordField x i (c t)
  have he : (fun t => g.g (c t) (V t) (V t)) =ᶠ[𝓝[Geometry.unitInterval] r]
      (fun t => g.g (c t) (W t) (W t)) := by
    filter_upwards [(hc.continuousOn r hr).eventually (ho.eventually_mem hx)] with t ht
    have e : W t = V t := coframe_span ht _
    rw [e]
  apply ContinuousWithinAt.congr_of_eventuallyEq _ he (he.eq_of_nhdsWithin hr)
  simp only [W,map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  unfold ContinuousWithinAt
  refine tendsto_finsetSum _ fun i _ => ?_
  apply Tendsto.mul (hco i)
  exact tendsto_finsetSum _ fun j _ => (hco j).mul (hmetric j i)

def Reach (x y : M) := ∃ γ : ℝ → M, ContMDiffOn RModel M.model 1 γ Geometry.unitInterval ∧
  γ 0 = x ∧ γ 1 = y

lemma reachNear (x : M) : ∀ᶠ y in 𝓝 x, Reach x y := by
  obtain ⟨r,hr,h⟩ := Metric.mem_nhdsWithin_iff.mp (extChartAt_target_mem_nhdsWithin (I := M.model) x)
  have A : (extChartAt M.model x) ⁻¹' (Metric.ball (extChartAt M.model x x) r ∩
      range M.model) ∈ 𝓝 x := by
    apply extChartAt_preimage_mem_nhds_of_mem_nhdsWithin (by simp)
    rw [inter_comm]
    exact inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ hr)
  filter_upwards [A,extChartAt_source_mem_nhds (I := M.model) x] with y hy hy'
  let η := ContinuousAffineMap.lineMap (R := ℝ) (extChartAt M.model x x) (extChartAt M.model x y)
  have he : Icc 0 1 ⊆ η ⁻¹' (extChartAt M.model x).target := by
    simp only [← image_subset_iff, ContinuousAffineMap.coe_lineMap_eq,
      ← segment_eq_image_lineMap,η]
    exact (((convex_ball _ _).inter M.model.convex_range).segment_subset (by simp [hr]) hy).trans h
  have hs : ContMDiffOn RModel (modelWithCornersSelf ℝ (Model M)) 1 η (Icc 0 1) :=
    (ContinuousAffineMap.contDiff _).contMDiff.contMDiffOn
  refine ⟨(extChartAt M.model x).symm ∘ η,
    (contMDiffOn_extChartAt_symm x).comp hs he,?_,?_⟩
  · simp [η,ContinuousAffineMap.coe_lineMap_eq]
  · simpa [η,ContinuousAffineMap.coe_lineMap_eq] using (extChartAt M.model x).left_inv hy'

lemma Reach.symm {x y : M} (h : Reach x y) : Reach y x := by
  obtain ⟨c,hc,hx,hy⟩ := h
  have hd : ContMDiff RModel RModel 1 (fun r : ℝ => 1-r) := by
    rw [contMDiff_iff_contDiff]; fun_prop
  refine ⟨c ∘ fun r : ℝ => 1-r,hc.comp hd.contMDiffOn ?_,by simp [hy],by simp [hx]⟩
  intro t ht
  exact ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩

lemma Reach.trans {x y z : M} (h : Reach x y) (k : Reach y z) : Reach x z := by
  obtain ⟨c,hc,hx,hy⟩ := h
  obtain ⟨d,hd,hy',hz⟩ := k
  let η := fun a t : ℝ => Real.smoothTransition (4*t-a)
  have sm (a : ℝ) : ContMDiff RModel RModel 1 (η a) := by
    rw [contMDiff_iff_contDiff]; unfold η; fun_prop
  have img (a : ℝ) : MapsTo (η a) univ Geometry.unitInterval :=
    fun _ _ => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have ha := contMDiffOn_univ.mp (hc.comp (sm 0).contMDiffOn (img 0))
  have hb := contMDiffOn_univ.mp (hd.comp (sm 3).contMDiffOn (img 3))
  have he : c ∘ η 0 =ᶠ[𝓝 (1/2 : ℝ)] d ∘ η 3 := by
    filter_upwards [Ioo_mem_nhds (show (1:ℝ)/4 < 1/2 by norm_num)
      (show (1:ℝ)/2 < 3/4 by norm_num)] with t ht
    have h1 : η 0 t = 1 := Real.smoothTransition.eq_one_iff_one_le.mpr (by linarith [ht.1])
    have h0 : η 3 t = 0 := Real.smoothTransition.zero_iff_nonpos.mpr (by linarith [ht.2])
    simp [h1,h0,hy,hy']
  refine ⟨_,(ha.piecewise_Iic hb he).contMDiffOn,?_,?_⟩
  · norm_num [piecewise,η,hx]
  · norm_num [piecewise,η,hz]

lemma reach [ConnectedSpace M] (x y : M) : Reach x y := by
  have h : IsClopen {z | Reach x z} := by
    constructor
    · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [reachNear z] with w hw
      exact fun h => hz (Reach.trans h hw.symm)
    · rw [isOpen_iff_mem_nhds]
      intro z hz
      filter_upwards [reachNear z] with w hw
      exact Reach.trans hz hw
  change y ∈ {z | Reach x z}
  rw [h.eq_univ ⟨x,(reachNear x).self_of_nhds⟩]; trivial

lemma distanceFinite [ConnectedSpace M] (x y : M) : distance g x y ≠ ⊤ := by
  obtain ⟨c,hc,hx,hy⟩ := reach x y
  have hi : MeasureTheory.IntegrableOn (speed g c) Geometry.unitInterval MeasureTheory.volume := (speedContinuous g c hc).integrableOn_Icc
  have hl : length g c Geometry.unitInterval < ⊤ :=
    (MeasureTheory.hasFiniteIntegral_iff_ofReal
      (f := speed g c) (Eventually.of_forall fun _ => Real.sqrt_nonneg _)).mp hi.2
  exact ne_of_lt (lt_of_le_of_lt (iInf_le_of_le c (iInf_le_of_le hc
    (iInf_le_of_le hx (iInf_le _ hy)))) hl)

/-- Both estimates, reduced to three regularity statements on the open strip. -/
theorem estimates (hM : Closed M) (hn : 1 ≤ M.dim) [ConnectedSpace M]
    (hric : ∀ x v, 0 ≤ ricci g x v v)
    {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    (hc : ContinuousOn (fun p : ℝ × M => laplacian g (log ∘ u p.1) p.2)
      (Ioo 0 B ×ˢ univ))
    (hd : ∀ t ∈ Ioo 0 B, ∀ x, HasDerivAt (fun r => laplacian g (log ∘ u r) x)
      (laplacian g (laplacian g (log ∘ u t)) x + laplacian g (energy g (log ∘ u t)) x) t)
    (hj : ∀ r ∈ Ioo 0 B, ∀ z, MDifferentiableAt ((RModel).prod M.model) RModel
      (Function.uncurry (fun a => log ∘ u a)) (r,z)) :
    (∀ t ∈ Ioo 0 B, ∀ x, energy g (log ∘ u t) x -
      deriv (fun r => log (u r x)) t ≤ (M.dim : ℝ) / (2*t)) ∧
    (∀ s t : ℝ, 0 < s → s < t → t < B → ∀ x y,
      u s x ≤ u t y * (t/s)^((M.dim : ℝ)/2) *
        exp ((distance g x y).toReal ^ 2 / (4*(t-s)))) := by
  have hy := differentialEstimate g hM hn hric hu hp hc hd
  exact ⟨hy,fun _ _ hs hst htB x y =>
    harnackDistance g hp hy hj hs hst htB x y (distanceFinite g x y) (speedContinuous g)⟩


section Mixed
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : ℝ × E → ℝ} {t : ℝ} {z : E}

lemma mixedPartial (h : ContDiffAt ℝ ∞ F (t,z)) (w : E) :
    HasDerivAt (fun r => fderiv ℝ (fun y => F (r,y)) z w)
      (fderiv ℝ (fun y => deriv (fun r => F (r,y)) t) z w) t := by
  have hh := (h.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  have hs := h.isSymmSndFDerivAt (by simp)
  have he : ∀ᶠ p in 𝓝 (t,z), DifferentiableAt ℝ F p :=
    (h.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp) |>.mono
      fun _ hp => hp.differentiableAt one_ne_zero
  have ht : (fun r => fderiv ℝ (fun y => F (r,y)) z w) =ᶠ[𝓝 t]
      fun r => fderiv ℝ F (r,z) (0,w) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually he] with r hr
    exact congrArg (fun L : E →L[ℝ] ℝ => L w) (hr.hasFDerivAt.comp z (hasFDerivAt_prodMk_right r z)).fderiv
  have hz : (fun y => deriv (fun r => F (r,y)) t) =ᶠ[𝓝 z]
      fun y => fderiv ℝ F (t,y) (1,0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually he] with y hy
    have h1 := hasFDerivAt_prodMk_left (𝕜 := ℝ) t y
    exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (hy.hasFDerivAt.comp (f := fun a => (a,y)) t h1).fderiv
  rw [hz.fderiv_eq]
  have hd (v : ℝ × E) := hh.hasFDerivAt.clm_apply (hasFDerivAt_const v (t,z))
  apply HasDerivAt.congr_of_eventuallyEq _ ht
  erw [((hd (1,0)).comp z (hasFDerivAt_prodMk_right t z)).fderiv]
  apply ((hd (0,w)).comp t (hasFDerivAt_prodMk_left t z)).hasDerivAt.congr_deriv
  simpa using hs (1,0) (0,w)
end Mixed


lemma chartD {x : M} (f : M → ℝ)
    (hf : DifferentiableAt ℝ (f ∘ (extChartAt M.model x).symm) (extChartAt M.model x x))
    (v : Tangent M x) :
    d f x v = fderiv ℝ (f ∘ (extChartAt M.model x).symm)
      (extChartAt M.model x x) (components x x v) := by
  let e := extChartAt M.model x
  have he : f =ᶠ[𝓝 x] (f ∘ e.symm) ∘ e := by
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy
    exact congrArg f (e.left_inv hy).symm
  have hm : ContMDiffAt M.model (modelWithCornersSelf ℝ (Model M)) ∞ e x :=
    contMDiffAt_extChartAt' (by simp [e])
  unfold d
  rw [he.mfderiv_eq, mfderiv_comp x hf.mdifferentiableAt (hm.mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv]
  rfl

section Parameters
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
local notation "PModel" => modelWithCornersSelf ℝ P
def JointAt (f : P → M → ℝ) (t : P) (x : M) :=
  ContMDiffAt ((PModel).prod M.model) RModel ∞ (Function.uncurry f) (t,x)

lemma jointChart (hM : Closed M) {f : ℝ → M → ℝ} {t : ℝ} {x : M}
    (h : JointAt f t x) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Model M => f p.1 ((extChartAt M.model x).symm p.2))
      (t,extChartAt M.model x x) := by
  letI : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.mp hM.2
  let e := extChartAt M.model x
  have ht : e.target ∈ 𝓝 (e x) := mem_interior_iff_mem_nhds.mp
    (M.model.isInteriorPoint_iff.mp BoundarylessManifold.isInteriorPoint)
  have he : ContMDiffAt (modelWithCornersSelf ℝ (Model M)) M.model ∞ e.symm (e x) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt ht
  have hp : ContMDiffAt (modelWithCornersSelf ℝ (ℝ × Model M)) ((RModel).prod M.model) ∞
      (fun p => (p.1,e.symm p.2)) (t,e x) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk (he.comp_of_eq contDiff_snd.contMDiff.contMDiffAt rfl)
  exact (ContMDiffAt.comp_of_eq h hp (by simp [e])).contDiffAt

lemma timeD (hM : Closed M) {f : ℝ → M → ℝ} {t : ℝ} {x : M}
    (h : JointAt f t x) (v : Tangent M x) :
    HasDerivAt (fun r => d (f r) x v)
      (d (fun y => deriv (fun r => f r y) t) x v) t := by
  let e := extChartAt M.model x
  let F := fun p : ℝ × Model M => f p.1 (e.symm p.2)
  have hh : ContDiffAt ℝ ∞ F (t,e x) := jointChart hM h
  have he : ∀ᶠ p in 𝓝 (t,e x), DifferentiableAt ℝ F p :=
    (hh.of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp) |>.mono
      fun _ hp => hp.differentiableAt one_ne_zero
  have ht : DifferentiableAt ℝ (fun y => deriv (fun r => F (r,y)) t) (e x) := by
    have hz : (fun y => deriv (fun r => F (r,y)) t) =ᶠ[𝓝 (e x)]
        fun y => fderiv ℝ F (t,y) (1,0) := by
      filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually he] with y hy
      have h1 := hasFDerivAt_prodMk_left (𝕜 := ℝ) t y
      exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
        (hy.hasFDerivAt.comp (f := fun a => (a,y)) t h1).fderiv
    exact (((hh.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero).comp
      (e x) (hasFDerivAt_prodMk_right t (e x)).differentiableAt
      |>.clm_apply (differentiableAt_const (c := ((1,0) : ℝ × Model M)))).congr_of_eventuallyEq hz
  rw [chartD _ ht]
  apply (mixedPartial hh (components x x v)).congr_of_eventuallyEq
  filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually he] with r hr
  exact chartD (f r) (hr.comp (e x) (hasFDerivAt_prodMk_right r (e x)).differentiableAt) v


lemma jointDirection {f : P → M → ℝ} {t : P} {x : M}
    (hf : ∀ᶠ p : P × M in 𝓝 (t,x), JointAt f p.1 p.2)
    (a : P) {X : TangentField M} {U : Set M}
    (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X) :
    JointAt (fun r y => @id ℝ (mfderiv ((PModel).prod M.model) RModel
      (Function.uncurry f) (r,y) (a,X y))) t x := by
  let A := fun s : P => (⟨s,a⟩ : TangentBundle PModel P)
  have hA : ContMDiff PModel ((PModel).prod PModel) ∞ A := by
    intro s
    apply contMDiffAt_vectorSpace_iff_contDiffAt.mpr
    exact contDiffAt_const
  have hB := hX.contMDiffAt (ho.mem_nhds hx)
  have PP : ContMDiffAt ((PModel).prod M.model)
      (((PModel).prod PModel).prod (M.model.prod (modelWithCornersSelf ℝ (Model M)))) ∞
      (fun p : P × M => (A p.1,(⟨p.2,X p.2⟩ : TangentBundle M.model M))) (t,x) :=
    (hA.comp contMDiff_fst).contMDiffAt.prodMk (hB.comp_of_eq contMDiffAt_snd rfl)
  have Q := (contMDiff_equivTangentBundleProd_symm (I := PModel) (M := P)
    (I' := M.model) (M' := M) (n := ∞)).contMDiffAt.comp (t,x) PP
  have h := hf.self_of_nhds
  unfold JointAt at h
  have hT := h.contMDiffAt_tangentMap
    (X := (⟨(t,x),(a,X x)⟩ : TangentBundle ((PModel).prod M.model) (P × M)))
    (m := ∞) (by simp)
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ RModel (n := ∞)).contMDiffAt.comp _
    (hT.comp_of_eq Q rfl)

lemma jointD {f : P → M → ℝ} {t : P} {x : M}
    (hf : ∀ᶠ p : P × M in 𝓝 (t,x), JointAt f p.1 p.2)
    {X : TangentField M} {U : Set M}
    (ho : IsOpen U) (hx : x ∈ U) (hX : VectorFieldOn M U X) :
    JointAt (fun r y => d (f r) y (X y)) t x := by
  apply ContMDiffAt.congr_of_eventuallyEq (jointDirection hf 0 ho hx hX)
  filter_upwards [hf] with p hp
  have h : MDifferentiableAt ((PModel).prod M.model) RModel (Function.uncurry f) p :=
    ContMDiffAt.mdifferentiableAt hp (by simp)
  have H := mfderiv_comp_of_eq h
    ((mdifferentiableAt_const (c := p.1)).prodMk (mdifferentiableAt_id (I := M.model)
      (x := p.2))) rfl
  erw [mfderiv_prod_right] at H
  exact congrArg (fun L : Tangent M p.2 →L[ℝ] TangentSpace RModel (f p.1 p.2) => @id ℝ (L (X p.2))) H

lemma hessEval {f : M → ℝ} (hf : ScalarOn M univ f) {U : Set M}
    (ho : IsOpen U) {x : M} (hx : x ∈ U) {X : TangentField M} (hX : VectorFieldOn M U X)
    (v : Tangent M x) :
    g.g x (leviCivita g (gradient g f) x v) (X x) =
      d (fun y => d f y (X y)) x v - d f x (leviCivita g X x v) := by
  have ho' := isOpen_extChartAt_source (I := M.model) x
  have hx' := mem_extChartAt_source (I := M.model) x
  have e := covectorD_eval g (ho.inter ho') (show x ∈ U ∩ _ from ⟨hx,hx'⟩)
    (α := Bochner.df f) (fun B hb _ => Bochner.df_smooth hf B hb (subset_univ _))
    ((extend_smooth x v).mono inter_subset_right) (hX.mono inter_subset_left)
  simp only [covectorD,dualD,nabla,extend_self] at e
  exact e

lemma lapChart {f : M → ℝ} (hf : ScalarOn M univ f) {a x : M}
    (hx : x ∈ (extChartAt M.model a).source) :
    laplacian g f x = ∑ i, (d (fun y => d f y (raised g (coframe a i) y)) x (coordField a i x)
      - d f x (nabla g (coordField a i) (raised g (coframe a i)) x)) := by
  let B := Bochner.firstLinear g (gradSmooth g hf)
  change contraction g B x = _
  rw [contraction_chart g B hx]
  apply Finset.sum_congr rfl
  intro i _
  have ho := isOpen_extChartAt_source (I := M.model) a
  rw [← metricDual M g x (coframe a i x), show sharp g x (coframe a i x) =
    raised g (coframe a i) x by rfl, raise_pair]
  exact hessEval g hf ho hx (raised_smooth g ho (coframe_smooth i)) _

lemma paramLap {U : Set P} (hu : IsOpen U) {f : P → M → ℝ}
    (hf : ∀ r, r ∈ U → ScalarOn M univ (f r))
    (hj : ∀ r ∈ U, ∀ x, JointAt f r x) :
    ContinuousOn (fun p : P × M => laplacian g (f p.1) p.2) (U ×ˢ univ) := by
  rintro ⟨t,x⟩ ⟨ht,_⟩
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have he {p : P × M} (hp : p.1 ∈ U) : ∀ᶠ q : P × M in 𝓝 p, JointAt f q.1 q.2 :=
    (continuousAt_fst.eventually (hu.mem_nhds hp)).mono fun _ h => hj _ h _
  have hh : ∀ᶠ p : P × M in 𝓝 (t,x), p.1 ∈ U ∧ p.2 ∈ (extChartAt M.model x).source :=
    (continuousAt_fst.eventually (hu.mem_nhds ht)).and (continuousAt_snd.eventually (ho.eventually_mem hx))
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.congr_of_eventuallyEq _ (hh.mono fun p h => lapChart g (hf _ h.1) h.2)
  unfold ContinuousAt
  refine tendsto_finsetSum _ ?_
  intro i _
  have hX := raised_smooth g ho (coframe_smooth (x := x) i)
  have hY : VectorFieldOn M _ (coordField x i) := extend_smooth x _
  have hj' := jointD (f := fun r y => d (f r) y (raised g (coframe x i) y))
    (t := t) (hh.mono fun p h => jointD (he (p := p) h.1) ho h.2 hX) ho hx hY
  have hk := jointD (he (p := (t,x)) ht) ho hx (nabla_smooth g ho hY hX)
  exact (ContMDiffAt.continuousAt hj').sub (ContMDiffAt.continuousAt hk)

end Parameters

lemma jointLap {A : ℝ} {f : ℝ → M → ℝ}
    (hf : ∀ r, r ∈ Ioo A B → ScalarOn M univ (f r))
    (hj : ∀ r ∈ Ioo A B, ∀ x, JointAt f r x) :
    ContinuousOn (fun p : ℝ × M => laplacian g (f p.1) p.2) (Ioo A B ×ˢ univ) := by

  exact paramLap g isOpen_Ioo hf hj

lemma timeLap (hM : Closed M) {f : ℝ → M → ℝ}
    (hf : ∀ r, 0 < r → ScalarOn M univ (f r))
    (hj : ∀ r ∈ Ioo 0 B, ∀ x, JointAt f r x)
    {t : ℝ} (ht : t ∈ Ioo 0 B) (x : M) {b k : M → ℝ}
    (hb : ScalarOn M univ b) (hk : ScalarOn M univ k)
    (h : ∀ y, deriv (fun r => f r y) t = b y + k y) :
    HasDerivAt (fun r => laplacian g (f r) x) (laplacian g b x + laplacian g k x) t := by
  have ho := isOpen_extChartAt_source (I := M.model) x
  have hx := mem_extChartAt_source (I := M.model) x
  have hh (y : M) (v : Tangent M y) :
      HasDerivAt (fun r => d (f r) y v) (d b y v + d k y v) t := by
    have H := timeD hM (hj t ht y) v
    rw [funext h, d_add (diff_scalar_on isOpen_univ (mem_univ y) hb)
      (diff_scalar_on isOpen_univ (mem_univ y) hk)] at H
    exact H
  have he : ∀ᶠ p : ℝ × M in 𝓝 (t,x), JointAt f p.1 p.2 :=
    (continuousAt_fst.eventually (isOpen_Ioo.mem_nhds ht)).mono fun _ h => hj _ h _
  apply HasDerivAt.congr_of_eventuallyEq _ (show (fun r => laplacian g (f r) x) =ᶠ[𝓝 t] _
    from (isOpen_Ioo.eventually_mem ht).mono fun r hr => lapChart g (hf r hr.1) hx)
  rw [lapChart g hb hx,lapChart g hk hx,← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  let X := raised g (coframe x i)
  have hX : VectorFieldOn M _ X := raised_smooth g ho (coframe_smooth i)
  have h1 := timeD hM (jointD he ho hx hX) (coordField x i x)
  have eq : (fun y => deriv (fun r => d (f r) y (X y)) t) =
      (fun y => d b y (X y) + d k y (X y)) := funext fun y => (hh y (X y)).deriv
  rw [eq, d_add (diff_scalar_on ho hx (directional_smooth ho (hb.mono (subset_univ _)) hX))
    (diff_scalar_on ho hx (directional_smooth ho (hk.mono (subset_univ _)) hX))] at h1
  apply (h1.sub (hh x (nabla g (coordField x i) X x))).congr_deriv
  dsimp [X]
  ring

set_option maxHeartbeats 300000
lemma jointLog {u : ℝ → M → ℝ} {t : ℝ} {x : M} (hu : JointAt u t x)
    (hp : 0 < u t x) : JointAt (fun r => log ∘ u r) t x := by
  unfold JointAt at *
  have h : ContMDiffAt RModel RModel ∞ log (Function.uncurry u (t,x)) :=
    ((Real.contDiffAt_log (n := ∞)).mpr hp.ne').contMDiffAt
  exact h.comp (t,x) hu

lemma lapLogDeriv (hM : Closed M) {u : ℝ → M → ℝ}
    (hu : Heat.ScalarSolves g u) (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    (hF : ∀ r ∈ Ioo 0 B, ∀ x, JointAt (fun a => log ∘ u a) r x)
    (t : ℝ) (ht : t ∈ Ioo 0 B) (x : M) :
    HasDerivAt (fun r => laplacian g (log ∘ u r) x)
      (laplacian g (laplacian g (log ∘ u t)) x + laplacian g (energy g (log ∘ u t)) x) t := by
  have hf : ∀ t, 0 < t → ScalarOn M univ (log ∘ u t) :=
    fun t ht => logSmooth (hu t ht).1 (hp t ht)
  have hG := gradSmooth g (hf t ht.1)
  have he : ScalarOn M univ (energy g (log ∘ u t)) := g.smooth _ isOpen_univ _ _ hG hG
  exact timeLap g hM (f := fun a => log ∘ u a) hf hF ht x
    (lapSmooth g (hf t ht.1)) he (logHeat g hu hp t ht.1)


lemma smoothEstimates (hM : Closed M) (hn : 1 ≤ M.dim) [ConnectedSpace M]
    (hric : ∀ x v, 0 ≤ ricci g x v v)
    {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    (hj : ∀ r ∈ Ioo 0 B, ∀ x, JointAt u r x) :
    (∀ t ∈ Ioo 0 B, ∀ x, energy g (log ∘ u t) x -
      deriv (fun r => log (u r x)) t ≤ (M.dim : ℝ) / (2*t)) ∧
    (∀ s t : ℝ, 0 < s → s < t → t < B → ∀ x y,
      u s x ≤ u t y * (t/s)^((M.dim : ℝ)/2) *
        exp ((distance g x y).toReal ^ 2 / (4*(t-s)))) := by
  have hf : ∀ t, 0 < t → ScalarOn M univ (log ∘ u t) :=
    fun t ht => logSmooth (hu t ht).1 (hp t ht)
  have hF : ∀ t ∈ Ioo 0 B, ∀ x, JointAt (fun r => log ∘ u r) t x :=
    fun t ht x => jointLog (hj t ht x) (hp t ht.1 x)
  exact estimates g hM hn hric hu hp
    (jointLap g (f := fun a => log ∘ u a) (fun r hr => hf r hr.1) hF)
    (lapLogDeriv g hM hu hp hF)
    (fun t ht x => ContMDiffAt.mdifferentiableAt (hF t ht x) (by simp))



/-- Translate only the time coordinate. The solution remains defined for all
positive times but the regularity used in the estimate stops at b. -/
theorem shiftedHarnack (hM : Closed M) (hn : 1 ≤ M.dim) [ConnectedSpace M]
    (hric : ∀ x v, 0 ≤ ricci g x v v)
    {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {a b : ℝ} (ha : 0 < a) (hj : ∀ r ∈ Ioo a b, ∀ x, JointAt u r x)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) (ht : t < b-a) (x y : M) :
    u (a+s) x ≤ u (a+t) y * (t/s)^((M.dim : ℝ)/2) *
        exp ((distance g x y).toReal ^ 2 / (4*(t-s))) := by
  let v := fun r => u (a+r)
  have hv : Heat.ScalarSolves g v := by
    intro r hr
    obtain ⟨hf,hd⟩ := hu _ (add_pos ha hr)
    refine ⟨hf,fun z => ?_⟩
    simpa [v, Function.comp_def] using (hd z).comp r ((hasDerivAt_id' r).const_add a)
  have he : ∀ r ∈ Ioo 0 (b-a), ∀ x, JointAt v r x := by
    intro r hr z
    have h : ContMDiffAt ((RModel).prod M.model) ((RModel).prod M.model) ∞
        (fun p : ℝ × M => (a+p.1,p.2)) (r,z) :=
      (contMDiffAt_const.add contMDiffAt_fst).prodMk contMDiffAt_snd
    exact (hj (a+r) ⟨by linarith [hr.1],by linarith [hr.2]⟩ z).comp_of_eq h rfl
  exact (smoothEstimates g hM hn hric hv (fun r hr => hp _ (add_pos ha hr)) he).2
    s t hs hst ht x y

theorem rightEndpoint {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    {a b N : ℝ} (ha : 0 < a) (hab : a < b)
    (h : ∀ t ∈ Ioo a b, ∀ x, u t x ≤ N) (x : M) : u b x ≤ N := by
  apply le_of_tendsto (((hu b (ha.trans hab)).2 x).continuousAt.continuousWithinAt
    (s := Iio b))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hab)]
    with t ht hat using h t ⟨hat,ht⟩ x

open MeasureTheory
local instance measurable (M : Manifold) : MeasurableSpace M := borel M
local instance borelSpace (M : Manifold) : BorelSpace M := ⟨rfl⟩

section Trace
variable [CompactSpace M] (μ : Measure M) [IsFiniteMeasure μ]

/-- A localized estimate on signed mass. The tube radius is a fixed
multiple of the square root of the elapsed time. -/
def TubeControl (a b : ℝ) (u : ℝ → M → ℝ) : Prop :=
  ∀ K : Set M, IsClosed K → ∀ ε : ℝ, 0 < ε → ∃ L : ℝ,
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ w : M → ℝ, Continuous w ∧
      (∀ x, w x ∈ Icc (0:ℝ) 1) ∧ K ⊆ interior {x | w x = 1} ∧
      (∀ x, w x ≠ 0 → ∃ y ∈ K, (distance g x y).toReal ^ 2 ≤ L*t) ∧
      ∀ s ∈ Ioo 0 t, a+t < b →
        (∫ x, w x * (u (a+s) x - u (a+t) x) ∂μ) ≤ ε

lemma smallTruncation {a : ℝ} {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (ha : 0 < a) (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (∫ x, min |u (a+t) x - u a x| |C| ∂μ) < ε := by
  have h : Tendsto (fun t => ∫ x, min |u (a+t) x - u a x| |C| ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ _ : M, (0:ℝ) ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => |C|)
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      have h1 := continuousOn_univ.mp (hu _ (add_pos ha ht)).1.continuousOn
      have h2 := continuousOn_univ.mp (hu a ha).1.continuousOn
      exact (((h1.sub h2).abs.min continuous_const)).aestronglyMeasurable
    · exact Eventually.of_forall fun t => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min (abs_nonneg _) (abs_nonneg _))]
        exact min_le_right _ _
    · exact integrable_const _
    · refine Eventually.of_forall fun x => ?_
      have hc : ContinuousAt (fun t => min |u (a+t) x - u a x| |C|) 0 := by
        have h1 : ContinuousAt (fun t => u (a+t) x) 0 :=
          ((hu a ha).2 x).continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero a)
        exact (h1.sub continuousAt_const).abs.min continuousAt_const
      simpa using hc.continuousWithinAt (s := Ioi 0) |>.tendsto
  rw [integral_zero] at h
  exact h.eventually (gt_mem_nhds hε)

lemma compactSum {f : ℝ → M → ℝ} (hc : ∀ t, 0 < t → Continuous (f t))
    (hp : ∀ t, 0 < t → ∀ x, 0 ≤ f t x) (K : ℕ → Set M) (hk : ∀ x, ∃ j, x ∈ K j)
    (hw : ∀ j, ∀ ε : ℝ, 0 < ε → ∃ w : M → ℝ, Continuous w ∧
      (∀ x, 0 ≤ w x) ∧ K j ⊆ interior {x | w x = 1} ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ x, w x * f t x ∂μ) ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ x, f t x ∂μ) ≤ ε := by
  obtain ⟨δ,hd,hs⟩ := (countable_univ (α := ℕ)).exists_pos_forall_sum_le hε
  choose w wc wp wk we using fun j => hw j (δ j) (hd j)
  obtain ⟨J,hJ⟩ := (isCompact_univ (X := M)).elim_finite_subcover
    (fun j => interior {x | w j x = 1}) (fun _ => isOpen_interior)
    (fun x _ => by obtain ⟨j,hj⟩ := hk x; exact mem_iUnion.mpr ⟨j,wk j hj⟩)
  filter_upwards [self_mem_nhdsWithin, (eventually_all_finset J).mpr (fun j _ => we j)]
    with t (ht : 0 < t) he
  have hi (j) (_ : j ∈ J) : Integrable (fun x => w j x * f t x) μ :=
    ((wc j).mul (hc t ht)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply le_trans _ (hs J (subset_univ _))
  apply le_trans _ (Finset.sum_le_sum he)
  rw [← integral_finsetSum J hi]
  apply integral_mono ((hc t ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (integrable_finsetSum _ hi)
  intro x
  obtain ⟨j,hj,hx⟩ := mem_iUnion₂.mp (hJ (mem_univ x))
  have e : w j x = 1 := interior_subset (s := {z | w j z = 1}) hx
  exact le_trans (by rw [e,one_mul]) (Finset.single_le_sum
    (f := fun i => w i x * f t x) (fun i _ => mul_nonneg (wp i x) (hp t ht x)) hj)

lemma traceEstimate (hM : Closed M) (hn : 1 ≤ M.dim) [ConnectedSpace M]
    (hric : ∀ x v, 0 ≤ ricci g x v v)
    {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {a b N : ℝ} (ha : 0 < a) (hab : a < b) (hi : ∀ x, u a x ≤ N)
    (hj : ∀ r ∈ Ioo a b, ∀ x, JointAt u r x)
    (hm : TubeControl g μ a b u) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), (∫ x, max (u (a+t) x - N) 0 ∂μ) ≤ ε := by
  have cu (t) (ht : 0 < t) := continuousOn_univ.mp (hu t ht).1.continuousOn
  let K := fun j : ℕ => {y : M | ∀ r ∈ Icc a b, u r y ≤ j}
  have closedK (j) : IsClosed (K j) := by
    have he : K j = ⋂ r ∈ Icc a b, {y | u r y ≤ j} := by ext; simp [K]
    rw [he]
    exact isClosed_biInter fun r hr => isClosed_le (cu r (ha.trans_le hr.1)) continuous_const
  have cover (x : M) : ∃ j, x ∈ K j := by
    have ct : ContinuousOn (fun r => u r x) (Icc a b) :=
      fun r hr => ((hu r (ha.trans_le hr.1)).2 x).continuousAt.continuousWithinAt
    obtain ⟨r,_,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) ct
    obtain ⟨j,hj⟩ := exists_nat_gt (u r x)
    exact ⟨j,fun s hs => (h hs).trans hj.le⟩
  refine compactSum μ (f := fun t x => max (u (a+t) x - N) 0)
    (fun t ht => ((cu _ (add_pos ha ht)).sub continuous_const).max continuous_const)
    (fun _ _ _ => le_max_right _ _) K cover ?_ hε
  intro j δ hδ
  have hd : 0 < δ/3 := by positivity
  obtain ⟨L,hL⟩ := hm _ (closedK j) _ hd
  let C := (j:ℝ) * (2:ℝ)^((M.dim : ℝ)/2) * exp (L/4)
  have hc := smallTruncation g μ hu ha C _ hd
  obtain ⟨t,hw,htc,ht,htb⟩ := (hL.and (hc.and ((eventually_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < (b-a)/2 by linarith)))))).exists
  change 0 < t at ht
  change t < (b-a)/2 at htb
  obtain ⟨w,cw,bw,kw,tw,mw⟩ := hw
  have bound (x : M) (hx : w x ≠ 0) : u (a+t) x ≤ C := by
    obtain ⟨y,hy,hyx⟩ := tw x hx
    have h := shiftedHarnack g hM hn hric hu hp ha hj ht
      (show t < 2*t by linarith) (by linarith) x y
    rw [mul_div_cancel_right₀ _ ht.ne'] at h
    apply h.trans
    have hy' := hy (a+2*t) ⟨by linarith,by linarith⟩
    have hq : (distance g x y).toReal ^ 2 / (4*(2*t-t)) ≤ L/4 := by
      rw [div_le_iff₀ (by linarith : 0 < 4*(2*t-t))]
      linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_right hy' (by positivity))
      (exp_le_exp.mpr hq) (exp_pos _).le (by positivity)
  refine ⟨w,cw,fun x => (bw x).1,kw,?_⟩
  filter_upwards [smallTruncation g μ hu ha N _ hd,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with s hs (hs0 : 0 < s) (hst : s < t)
  have hab' := mw s ⟨hs0,hst⟩ (by linarith)
  have integ (f : M → ℝ) (h : Continuous f) : Integrable f μ :=
    h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have cs := cu _ (add_pos ha hs0)
  have ct := cu _ (add_pos ha ht)
  have ca := cu a ha
  have i1 := integ _ (cw.mul (cs.sub ct))
  have i2 := integ _ ((ct.sub ca).abs.min (continuous_const (y := |C|)))
  have i3 := integ _ ((cs.sub ca).abs.min (continuous_const (y := |N|)))
  refine le_trans (integral_mono (integ _ (cw.mul ((cs.sub continuous_const).max continuous_const)))
    ((i1.add i2).add i3) ?_) ?_
  · intro x
    simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
    have h1 : w x * (u (a+t) x - u a x) ≤ min |u (a+t) x - u a x| |C| := by
      apply le_min
      · exact (mul_le_mul_of_nonneg_left (le_abs_self _) (bw x).1).trans
          (mul_le_of_le_one_left (abs_nonneg _) (bw x).2)
      · by_cases hx : w x = 0
        · simpa [hx] using abs_nonneg C
        exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hp a ha x).le) (bw x).1).trans
          ((mul_le_of_le_one_left (hp _ (add_pos ha ht) x).le (bw x).2).trans
            ((bound x hx).trans (le_abs_self _)))
    have h2 : w x * (u a x - u (a+s) x) ≤ min |u (a+s) x - u a x| |N| := by
      apply le_min
      · rw [abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left (le_abs_self _) (bw x).1).trans
          (mul_le_of_le_one_left (abs_nonneg _) (bw x).2)
      · exact (mul_le_mul_of_nonneg_left (sub_le_self _ (hp _ (add_pos ha hs0) x).le) (bw x).1).trans
          ((mul_le_of_le_one_left (hp a ha x).le (bw x).2).trans ((hi x).trans (le_abs_self _)))
    rcases max_choice (u (a+s) x - N) 0 with he|he
    · rw [he]
      linarith [mul_le_mul_of_nonneg_left (hi x) (bw x).1,
        le_min (abs_nonneg (u (a+s) x - u a x)) (abs_nonneg N)]
    · rw [he]
      linarith
  · rw [integral_add' (i1.add i2) i3,integral_add' i1 i2]
    simp only [Pi.mul_apply,Pi.sub_apply]
    linarith

theorem comparisonOfMass [Measure.IsOpenPosMeasure μ]
    (hM : Closed M) (hn : 1 ≤ M.dim) [ConnectedSpace M]
    (hric : ∀ x v, 0 ≤ ricci g x v v)
    {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {a b N : ℝ} (ha : 0 < a) (hab : a < b) (hi : ∀ x, u a x ≤ N)
    (hj : ∀ r ∈ Ioo a b, ∀ x, JointAt u r x)
    (hm : TubeControl g μ a b u)
    (hc : AntitoneOn (fun t => ∫ x, max (u t x - N) 0 ∂μ) (Ioo a b)) :
    ∀ x, u b x ≤ N := by
  apply rightEndpoint g hu ha hab
  intro t ht x
  by_contra! h
  have cf : Continuous (fun y => max (u t y - N) 0) :=
    ((continuousOn_univ.mp (hu t (ha.trans ht.1)).1.continuousOn).sub
      continuous_const).max continuous_const
  have hpos := integral_pos_of_integrable_nonneg_nonzero cf
    (cf.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
    (fun y => le_max_right _ _) (x := x) (ne_of_gt ((sub_pos.mpr h).trans_le (le_max_left _ _)))
  obtain ⟨s,hs,hs0,hst⟩ := ((traceEstimate g μ hM hn hric hu hp ha hab hi hj hm
    (half_pos hpos)).and (eventually_mem_nhdsWithin.and
      (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (sub_pos.mpr ht.1))))).exists
  change 0 < s at hs0
  change s < t-a at hst
  have est := hc (show a+s ∈ Ioo a b from ⟨by linarith,by linarith [ht.2]⟩) ht (by linarith)
  exact (half_lt_self hpos).not_ge (est.trans hs)


lemma integrateDerivative {F D : ℝ → M → ℝ} {a b : ℝ}
    (hf : ∀ r ∈ Ioo a b, Continuous (F r))
    (hd : ContinuousOn (Function.uncurry D) (Ioo a b ×ˢ univ))
    (he : ∀ r ∈ Ioo a b, ∀ x, HasDerivAt (fun s => F s x) (D r x) r)
    {r : ℝ} (hr : r ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, F s x ∂μ) (∫ x, D r x ∂μ) r := by
  obtain ⟨l,hal,hl⟩ := exists_between hr.1
  obtain ⟨k,hk,hkb⟩ := exists_between hr.2
  have sub : Icc l k ⊆ Ioo a b := fun _ h => ⟨hal.trans_le h.1,h.2.trans_lt hkb⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn
    (hd.mono (Set.prod_mono sub (Subset.refl _)))
  have cd : Continuous (D r) := continuousOn_univ.mp
    (hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hr,trivial⟩))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (Icc_mem_nhds hl hk) ((isOpen_Ioo.eventually_mem hr).mono fun s hs =>
      (hf s hs).aestronglyMeasurable)
    ((hf r hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    cd.aestronglyMeasurable (Eventually.of_forall fun x t ht => hC (t,x) ⟨ht,trivial⟩)
    (integrable_const C) (Eventually.of_forall fun x t ht => he t (sub ht) x)).2

def Cutoffs : Prop :=
  ∀ K : Set M, IsClosed K → ∀ δ : ℝ, 0 < δ → ∃ L : ℝ,
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ w : M → ℝ, ScalarOn M univ w ∧
      (∀ x, w x ∈ Icc (0:ℝ) 1) ∧ K ⊆ interior {x | w x = 1} ∧
      (∀ x, w x ≠ 0 → ∃ y ∈ K, (distance g x y).toReal ^ 2 ≤ L*t) ∧
      ∀ x, -(δ/t) ≤ laplacian g w x

def SymmetricLap : Prop :=
  ∀ w f : M → ℝ, ScalarOn M univ w → ScalarOn M univ f →
    (∫ x, w x * laplacian g f x ∂μ) = ∫ x, laplacian g w x * f x ∂μ

lemma tubeOfGreen {a b : ℝ} {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x) (ha : 0 < a) (hab : a < b)
    (hj : ∀ r ∈ Ioo a b, ∀ x, JointAt u r x)
    (hc : Cutoffs g) (hg : SymmetricLap g μ)
    (hz : ∀ f : M → ℝ, ScalarOn M univ f → (∫ x, laplacian g f x ∂μ) = 0) :
    TubeControl g μ a b u := by
  have hf (r) (hr : r ∈ Ioo a b) := (hu r (ha.trans hr.1)).1
  have hd := jointLap g hf hj
  have cu (r) (hr : r ∈ Ioo a b) := continuousOn_univ.mp (hf r hr).continuousOn
  have dt (r) (hr : r ∈ Ioo a b) := (hu r (ha.trans hr.1)).2
  let m := fun r => ∫ x, u r x ∂μ
  have dm (r) (hr : r ∈ Ioo a b) : HasDerivAt m 0 r := by
    rw [← hz _ (hf r hr)]
    exact integrateDerivative μ (D := fun r => laplacian g (u r)) cu hd dt hr
  obtain ⟨C,hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := m) (fun r hr => (dm r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (dm r hr).deriv)
  obtain ⟨q,hq⟩ := nonempty_Ioo.mpr hab
  have h0 : 0 ≤ C := (integral_nonneg (μ := μ)
    (fun x => (hp q (ha.trans hq.1) x).le)).trans_eq (hC q hq)
  intro K hK ε he
  let δ := ε/(C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨L,hL⟩ := hc K hK δ hδ
  refine ⟨L,?_⟩
  filter_upwards [hL,self_mem_nhdsWithin] with t wt (ht : 0 < t)
  obtain ⟨w,hw,bw,kw,tw,lw⟩ := wt
  have cw := continuousOn_univ.mp hw.continuousOn
  refine ⟨w,cw,bw,kw,tw,?_⟩
  intro s hs hb
  let F := fun r => ∫ x, w x * u r x ∂μ
  let D := fun r => ∫ x, laplacian g w x * u r x ∂μ
  have dF (r) (hr : r ∈ Ioo a b) : HasDerivAt F (D r) r := by
    unfold D
    rw [← hg _ _ hw (hf r hr)]
    exact integrateDerivative μ (F := fun z x => w x * u z x)
      (D := fun z x => w x * laplacian g (u z) x)
      (fun z hz => cw.mul (cu _ hz)) ((cw.comp continuous_snd).continuousOn.mul hd)
      (fun z hz x => (dt z hz x).const_mul _) hr
  have hsub : Icc (a+s) (a+t) ⊆ Ioo a b :=
    fun r hr => ⟨(lt_add_of_pos_right a hs.1).trans_le hr.1,hr.2.trans_lt hb⟩
  have hst := add_lt_add_right hs.2 a
  obtain ⟨r,hr,eq⟩ := exists_hasDerivAt_eq_slope F D hst
    (fun z hz => (dF z (hsub hz)).continuousAt.continuousWithinAt)
    (fun z hz => dF z (hsub (Ioo_subset_Icc_self hz)))
  have hr' := hsub (Ioo_subset_Icc_self hr)
  have hi {f : M → ℝ} (cf : Continuous f) : Integrable f μ :=
    cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have low : -(δ/t)*C ≤ D r := by
    rw [← hC r hr']
    unfold m D
    rw [← integral_const_mul]
    exact integral_mono (hi (continuous_const.mul (cu _ hr')))
      (hi ((continuousOn_univ.mp (lapSmooth g hw).continuousOn).mul (cu _ hr')))
      (fun x => mul_le_mul_of_nonneg_right (lw x) (hp r (ha.trans hr'.1) x).le)
  simp_rw [mul_sub]
  rw [integral_sub (f := fun x => w x * u (a+s) x) (g := fun x => w x * u (a+t) x) (hi (cw.mul (cu _ (hsub (left_mem_Icc.mpr hst.le)))))
    (hi (cw.mul (cu _ (hsub (right_mem_Icc.mpr hst.le)))))]
  change F (a+s) - F (a+t) ≤ ε
  rw [eq,le_div_iff₀ (sub_pos.mpr hst)] at low
  have hh : δ/t*C*t ≤ ε := by
    rw [mul_right_comm,div_mul_cancel₀ _ ht.ne']
    exact (mul_le_mul_of_nonneg_left (show C ≤ C+1 by linarith) hδ.le).trans_eq
      (div_mul_cancel₀ ε (by positivity : C+1 ≠ 0))
  linarith [mul_nonneg (show 0 ≤ δ/t*C by positivity) hs.1.le]


/-- Smooth monotone approximation to the Heaviside function. -/
def ramp (N δ z : ℝ) := smoothTransition ((z-N)/δ)
def primitive (N δ z : ℝ) := ∫ y in N..z, ramp N δ y

lemma rampSmooth (N δ : ℝ) : ContDiff ℝ ∞ (ramp N δ) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)

lemma primitiveDeriv (N δ z : ℝ) : HasDerivAt (primitive N δ) (ramp N δ z) z := by
  have h := (rampSmooth N δ).continuous
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

lemma primitiveBounds (N z : ℝ) {δ : ℝ} (hd : 0 < δ) :
    primitive N δ z ≤ max (z-N) 0 ∧ max (z-N) 0 ≤ primitive N δ z + δ := by
  have h := (rampSmooth N δ).continuous
  unfold primitive
  by_cases hz : z ≤ N
  · have he : (∫ x in z..N, ramp N δ x) = ∫ _ : ℝ in z..N, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hz]
      exact fun x hx => smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hd.le)
    rw [intervalIntegral.integral_symm,he,intervalIntegral.integral_zero,
      max_eq_right (sub_nonpos.mpr hz)]
    simp [hd.le]
  have hz' := le_of_not_ge hz
  rw [max_eq_left (sub_nonneg.mpr hz')]
  have pos (t : ℝ) (ht : N ≤ t) : 0 ≤ ∫ x in N..t, ramp N δ x :=
    intervalIntegral.integral_nonneg ht fun _ _ => smoothTransition.nonneg _
  constructor
  · have e := intervalIntegral.integral_mono_on (μ := volume) hz' (h.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1:ℝ))) (fun x _ => smoothTransition.le_one ((x-N)/δ))
    simpa using e
  by_cases he : N+δ ≤ z
  · have eq : (∫ x in N+δ..z, ramp N δ x) = ∫ _ : ℝ in N+δ..z, (1:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le he]
      exact fun x hx => smoothTransition.one_of_one_le
        ((le_div_iff₀ hd).mpr (by linarith [hx.1]))
    rw [← intervalIntegral.integral_add_adjacent_intervals (h.intervalIntegrable N (N+δ))
      (h.intervalIntegrable _ z),eq,intervalIntegral.integral_const]
    simp only [smul_eq_mul,mul_one]
    linarith [pos (N+δ) (by linarith)]
  linarith [pos z hz']

def Green : Prop :=
  ∀ w f : M → ℝ, ScalarOn M univ w → ScalarOn M univ f →
    (∫ x, w x * laplacian g f x ∂μ) = -∫ x, d w x (gradient g f x) ∂μ

lemma rampSign {f : M → ℝ} (hf : ScalarOn M univ f) (N : ℝ) {δ : ℝ} (hd : 0 < δ)
    (hg : Green g μ) : (∫ x, ramp N δ (f x) * laplacian g f x ∂μ) ≤ 0 := by
  have hw : ScalarOn M univ (ramp N δ ∘ f) :=
    fun x hx => ((rampSmooth N δ).contMDiff.contMDiffAt.comp x
      (hf.contMDiffAt (isOpen_univ.mem_nhds hx))).contMDiffWithinAt
  refine le_trans (hg _ _ hw hf).le (neg_nonpos.mpr (integral_nonneg ?_))
  intro x
  have hm : Monotone (ramp N δ) := fun _ _ h => smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right h _) hd.le)
  have hd' := ((rampSmooth N δ).differentiable (by simp) (f x))
  have hp : 0 ≤ d f x (gradient g f x) := by
    rw [← gradPair g]
    by_cases he : gradient g f x = 0
    · simp [he]
    exact (g.positive _ _ he).le
  change (0:ℝ) ≤ d (ramp N δ ∘ f) x (gradient g f x)
  unfold d
  rw [mfderiv_comp x hd'.mdifferentiableAt (diff_scalar_on isOpen_univ (mem_univ x) hf),
    mfderiv_eq_fderiv]
  change 0 ≤ fderiv ℝ (ramp N δ) (f x) (d f x (gradient g f x))
  rw [fderiv_eq_deriv_mul]
  exact mul_nonneg hm.deriv_nonneg hp

lemma positivePart {a b : ℝ} {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (ha : 0 < a) (hj : ∀ r ∈ Ioo a b, ∀ x, JointAt u r x) (N : ℝ)
    (hg : Green g μ) :
    AntitoneOn (fun t => ∫ x, max (u t x - N) 0 ∂μ) (Ioo a b) := by
  have hf (r) (hr : r ∈ Ioo a b) := (hu r (ha.trans hr.1)).1
  have cu (r) (hr : r ∈ Ioo a b) := continuousOn_univ.mp (hf r hr).continuousOn
  have cj : ContinuousOn (Function.uncurry u) (Ioo a b ×ˢ univ) :=
    fun p hp => (hj _ hp.1 _).continuousAt.continuousWithinAt
  intro s hs t ht hst
  let J := fun r => ∫ x, max (u r x - N) 0 ∂μ
  have lim : Tendsto (fun δ : ℝ => J s + μ.real univ * δ) (𝓝[>] 0) (𝓝 (J s)) := by
    simpa using (show Continuous (fun δ : ℝ => J s + μ.real univ * δ) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with δ (hd : 0 < δ)
  let F := fun r x => primitive N δ (u r x)
  let D := fun r x => ramp N δ (u r x) * laplacian g (u r) x
  have cf (r) (hr : r ∈ Ioo a b) : Continuous (F r) :=
    (continuous_iff_continuousAt.mpr fun z => (primitiveDeriv N δ z).continuousAt).comp (cu _ hr)
  have cd : ContinuousOn (Function.uncurry D) (Ioo a b ×ˢ univ) :=
    ((rampSmooth N δ).continuous.comp_continuousOn cj).mul (jointLap g hf hj)
  have de (r) (hr : r ∈ Ioo a b) (x : M) : HasDerivAt (fun z => F z x) (D r x) r :=
    (primitiveDeriv N δ _).comp r ((hu _ (ha.trans hr.1)).2 x)
  have der := fun r hr => integrateDerivative μ cf cd de (r := r) hr
  have hanti : AntitoneOn (fun r => ∫ x, F r x ∂μ) (Ioo a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioo a b)
      (fun r hr => (der r hr).continuousAt.continuousWithinAt)
      (fun r hr => (der r (interior_subset hr)).differentiableAt.differentiableWithinAt)
    intro r hr
    rw [(der r (interior_subset hr)).deriv]
    exact rampSign g μ (hf r (interior_subset hr)) N hd hg
  have hi {f : M → ℝ} (cf' : Continuous f) : Integrable f μ :=
    cf'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hJ (r) (hr : r ∈ Ioo a b) : Integrable (fun x => max (u r x - N) 0) μ :=
    hi (((cu _ hr).sub continuous_const).max continuous_const)
  have upper : (∫ x, F s x ∂μ) ≤ J s := integral_mono (hi (cf s hs)) (hJ s hs)
    (fun x => (primitiveBounds N _ hd).1)
  have lower := integral_mono (hJ t ht) ((hi (cf t ht)).add (integrable_const δ))
    (fun x => (primitiveBounds N _ hd).2)
  rw [integral_add' (hi (cf t ht)) (integrable_const δ),integral_const,smul_eq_mul] at lower
  exact lower.trans (add_le_add_left ((hanti hs ht hst).trans upper) _)

theorem comparisonOfGreen [Measure.IsOpenPosMeasure μ]
    (hM : Closed M) (hn : 1 ≤ M.dim) [ConnectedSpace M]
    (hric : ∀ x v, 0 ≤ ricci g x v v)
    {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {a b N : ℝ} (ha : 0 < a) (hab : a < b) (hi : ∀ x, u a x ≤ N)
    (hj : ∀ r ∈ Ioo a b, ∀ x, JointAt u r x)
    (hc : Cutoffs g) (hg : Green g μ) : ∀ x, u b x ≤ N := by
  have sym : SymmetricLap g μ := by
    intro w f hw hf
    rw [hg w f hw hf]
    simp_rw [mul_comm (laplacian g w _)]
    rw [hg f w hf hw]
    congr 1
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by dsimp only; rw [← gradPair g,← gradPair g,g.symm]
  have hz (f : M → ℝ) (hf : ScalarOn M univ f) : (∫ x, laplacian g f x ∂μ) = 0 := by
    have h := hg (fun _ => 1) f contMDiffOn_const hf
    simp only [one_mul] at h
    rw [h,show (fun x => d (fun _ : M => (1:ℝ)) x (gradient g f x)) = (fun _ => (0:ℝ)) by funext x; simp [d]; rfl,integral_zero,neg_zero]
  exact comparisonOfMass g μ hM hn hric hu hp ha hab hi hj
    (tubeOfGreen g μ hu hp ha hab hj hc sym hz) (positivePart g μ hu ha hj N hg)

open Transport
open scoped CompactlySupported
set_option maxHeartbeats 1000000 in
lemma volumeGreen (hM : Closed M)
    (he : ∀ f : C_c(M, ℝ), (∫ x, f x ∂μ) = P202.VolumeData.integral (metric g) f) :
    Green g μ := by
  intro w f hw hf
  let Y := w • gradient g f
  have hy : VectorFieldOn M univ Y := hw.smul_section (gradSmooth g hf)
  let X : P202.ConnectionData.Field M.presentation :=
    ⟨field Y,fun x => (smooth_genome isOpen_univ Y).mp hy x (mem_univ _)⟩
  obtain ⟨F,hF,h0⟩ := P202.Geometry.DivergenceGreen.divergence_boundaryless
    (metric g) (connection g) (isLeviCivita g)
    ((Support.Integration.boundary_eq M).trans hM.2) X isClosed_closure.isCompact
  have eq (x : M) : F x = d w x (gradient g f x) + w x * laplacian g f x := by
    rw [hF,Support.Integration.divergenceComparison M g (metric g) (pairing_eq g)
      (connection g) X Y (fun x v => pointDerivative_eq g isOpen_univ hy (mem_univ x) v)]
    exact (divProduct g hw (gradSmooth g hf) x).trans (by rw [gradPair]; rfl)
  have h1 : Integrable (fun x => w x * laplacian g f x) μ :=
    ((continuousOn_univ.mp hw.continuousOn).mul
      (continuousOn_univ.mp (lapSmooth g hf).continuousOn)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun x => d w x (gradient g f x)) μ := by
    simp_rw [← gradPair g]
    exact (continuousOn_univ.mp (g.smooth univ isOpen_univ _ _ (gradSmooth g hf)
      (gradSmooth g hw)).continuousOn).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← he] at h0
  simp_rw [eq] at h0
  rw [integral_add h2 h1] at h0
  exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])


open P202.Geometry.RiemannianVolume
open private chartEmbedding chartWeight chartEmbedding_measurableEmbedding chartWeight_continuous
  measure_chart_local from MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RiemannianVolume

lemma volumePositive (hM : Closed M) [μ.Regular]
    (he : ∀ f : C_c(M, ℝ), (∫ x, f x ∂μ) = P202.VolumeData.integral (metric g) f) :
    μ.IsOpenPosMeasure := by
  letI : BoundarylessManifold M.model M :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.mp hM.2
  constructor
  rintro U ho ⟨x,hx⟩ hu
  let c := Atlas.chart M x
  have hc := M.compatible (chart_mem_atlas _ x)
  let K := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  let S := (Subtype.val : c.source → M) ⁻¹' U
  have hs : MeasurableSet S := ho.measurableSet.preimage measurable_subtype_coe
  have h0 : μ.comap (Subtype.val : c.source → M) S = 0 :=
    le_antisymm
      ((Measure.comap_apply_le _ _ hs.nullMeasurableSet).trans
        (measure_mono_null (image_preimage_subset _ _) hu).le) zero_le
  rw [measure_chart_local (metric g) μ he K c hc] at h0
  have hw (p : c.source) : 0 < chartWeight (metric g) K c hc p := by
    unfold chartWeight
    rw [(density_coordinates (metric g) K c hc p).1]
    exact (density_coordinates (metric g) K c hc p).2
  have hz := withDensity_absolutelyContinuous'
    (μ := volume.comap (chartEmbedding c))
    (chartWeight_continuous (metric g) K c hc).measurable.ennreal_ofReal.aemeasurable
    (Eventually.of_forall fun p => (ENNReal.ofReal_pos.mpr (hw p)).ne') h0
  have emb := chartEmbedding_measurableEmbedding c
  rw [Measure.comap_apply _ emb.injective (fun _ h => emb.measurableSet_image' h) _ hs] at hz
  apply (Measure.measure_pos_of_mem_nhds (μ := volume) (x := extChartAt M.model x x) ?_).ne' hz
  have hr : range M.model ∈ 𝓝 (extChartAt M.model x x) :=
    mem_interior_iff_mem_nhds.mp BoundarylessManifold.isInteriorPoint
  rw [← nhdsWithin_eq_nhds.mpr hr,← map_extChartAt_nhds]
  apply mem_map.mpr
  filter_upwards [extChartAt_source_mem_nhds (I := M.model) x,ho.mem_nhds hx] with y hy hy'
  rw [extChartAt_source] at hy
  exact ⟨⟨y,hy⟩,hy',(Support.AtlasComparison.extValue M x y).symm⟩

end Trace

theorem comparisonOfCutoffs (hM : Closed M) (hn : 1 ≤ M.dim) [ConnectedSpace M]
    (hric : ∀ x v, 0 ≤ ricci g x v v)
    {u : ℝ → M → ℝ} (hu : Heat.ScalarSolves g u)
    (hp : ∀ t, 0 < t → ∀ x, 0 < u t x)
    {a b N : ℝ} (ha : 0 < a) (hab : a < b) (hi : ∀ x, u a x ≤ N)
    (hj : ∀ r ∈ Ioo a b, ∀ x, JointAt u r x)
    (hc : Cutoffs g) : ∀ x, u b x ≤ N := by
  letI : CompactSpace M := hM.1
  obtain ⟨μ,⟨hr,hfin,he⟩,_⟩ := P202.Geometry.RiemannianVolume.measure_representation_exists (Transport.metric g)
  letI : IsFiniteMeasure μ := ⟨hfin _ isCompact_univ⟩
  letI : μ.Regular := hr
  letI := volumePositive g μ hM he
  exact comparisonOfGreen g μ hM hn hric hu hp ha hab hi hj hc (volumeGreen g μ hM he)


section Mollify
open scoped Convolution
open ContinuousLinearMap
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def convCost {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : ℝ →L[ℝ] V →L[ℝ] W) (k : E → V) :=
  ‖L‖ * ∫ y, ‖k y‖

lemma convolutionBound {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : ℝ →L[ℝ] V →L[ℝ] W)
    {k : E → V} (hk : Integrable k)
    {f : E → ℝ} (h : ∀ x, ‖f x‖ ≤ 1) (x : E) :
    ‖(f ⋆[L,volume] k) x‖ ≤ ‖L‖ * ∫ y, ‖k y‖ := by
  rw [← convolution_flip,convolution_def,← integral_const_mul]
  apply norm_integral_le_of_norm_le (hk.norm.const_mul _)
  refine Eventually.of_forall fun y => ?_
  rw [flip_apply]
  exact (L.le_opNorm₂ _ _).trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg L) (h _)) (norm_nonneg _))

/-- A single mollifier works for sets of arbitrary shape at unit scale. -/
lemma unitCutoff (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C : ℝ, 0 < C ∧ ∀ S : Set E, ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x, F x ∈ Icc (0:ℝ) 1) ∧ S ⊆ interior {x | F x = 1} ∧
      (∀ x, F x ≠ 0 → ∃ y ∈ S, dist x y < 3) ∧
      (∀ x, ‖fderiv ℝ F x‖ ≤ C) ∧ ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C := by
  let p : ContDiffBump (0:E) := ⟨1/2,1,by norm_num,by norm_num⟩
  let k := p.normed volume
  have hk : HasCompactSupport k := p.hasCompactSupport_normed
  have ck : ContDiff ℝ ∞ k := p.contDiff_normed
  have cd : ContDiff ℝ ∞ (fderiv ℝ k) := ck.fderiv_right (by simp)
  have ce : ContDiff ℝ ∞ (fderiv ℝ (fderiv ℝ k)) := cd.fderiv_right (by simp)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := lsmul ℝ ℝ
  let A := convCost (L.precompR E) (fderiv ℝ k)
  let B := convCost (W := E →L[ℝ] E →L[ℝ] ℝ) ((L.precompR E).precompR E) (fderiv ℝ (fderiv ℝ k))
  refine ⟨max 1 (max A B),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro S
  let U := ⋃ y ∈ S, Metric.ball y 2
  let f := U.indicator (fun _ => (1:ℝ))
  have hu : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hf : LocallyIntegrable f volume :=
    (continuous_const.locallyIntegrable).indicator hu.measurableSet
  have hf1 (x) : ‖f x‖ ≤ 1 := by
    by_cases h : x ∈ U <;> simp [f,h]
  have kn (x) : 0 ≤ k x := p.nonneg_normed x
  have ks (x) (h : k x ≠ 0) : ‖x‖ < 1 := by
    change x ∈ Function.support (p.normed volume) at h
    rw [p.support_normed_eq,Metric.mem_ball,dist_zero_right] at h
    exact h
  have ki : ∫ x, k x = 1 := p.integral_normed
  have df : fderiv ℝ (f ⋆[L,volume] k) = f ⋆[L.precompR E,volume] fderiv ℝ k :=
    funext fun x => (hk.hasFDerivAt_convolution_right L hf (ck.of_le (by simp)) x).fderiv
  refine ⟨_,hk.contDiff_convolution_right L hf ck,?_,?_,?_,?_,?_⟩
  · intro x
    rw [← convolution_flip,convolution_def]
    change (∫ y, f (x-y) * k y) ∈ Icc (0:ℝ) 1
    constructor
    · exact integral_nonneg fun y => mul_nonneg (by
        by_cases h : x-y ∈ U <;> simp [f,h]) (kn y)
    · apply le_trans (b := ∫ y, k y) _ ki.le
      apply integral_mono _ p.integrable_normed
      · exact fun y => mul_le_of_le_one_left (kn y) ((le_abs_self _).trans (hf1 _))
      · exact hk.convolutionExists_left L.flip ck.continuous hf x
  · intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with z hz
    change (f ⋆[L,volume] k) z = 1
    rw [← convolution_flip,convolution_def,← ki]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    change f (z-y) * k y = k y
    by_cases hy : k y = 0
    · simp [hy]
    have hu' : z-y ∈ U := mem_iUnion₂.mpr ⟨x,hx,by
      rw [Metric.mem_ball]
      have h1 : dist (z-y) z < 1 := by simpa [dist_eq_norm] using ks y hy
      linarith [dist_triangle (z-y) z x,Metric.mem_ball.mp hz]⟩
    simp [f,hu']
  · intro x hx
    by_contra! h
    apply hx
    rw [← convolution_flip,convolution_def]
    have hz (y) : f (x-y) * k y = 0 := by
      by_cases hy : k y = 0
      · simp [hy]
      have hh : x-y ∉ U := by
        intro he
        obtain ⟨z,hz,hz'⟩ := mem_iUnion₂.mp he
        have h1 : dist x (x-y) < 1 := by simpa [dist_eq_norm] using ks y hy
        linarith [h z hz,dist_triangle x (x-y) z,Metric.mem_ball.mp hz']
      simp [f,hh]
    change (∫ y, f (x-y) * k y) = 0
    simp_rw [hz, integral_zero]
  · intro x
    rw [df]
    exact (convolutionBound _ (cd.continuous.integrable_of_hasCompactSupport (hk.fderiv ℝ))
      hf1 x).trans ((le_max_left A B).trans (le_max_right _ _))
  · intro x
    rw [df,((hk.fderiv ℝ).hasFDerivAt_convolution_right _ hf (cd.of_le (by simp)) x).fderiv]
    exact (convolutionBound _ (ce.continuous.integrable_of_hasCompactSupport
      ((hk.fderiv ℝ).fderiv ℝ)) hf1 x).trans ((le_max_right A B).trans (le_max_right _ _))

end Mollify
lemma lapAddMul {w q : M → ℝ} (hw : ScalarOn M univ w) (hq : ScalarOn M univ q)
    (c : ℝ) (x : M) :
    laplacian g (fun z => c*w z + q z) x = c*laplacian g w x + laplacian g q x := by
  have hs : ScalarOn M univ (fun z => c*w z + q z) :=
    (contMDiffOn_const.mul hw).add hq
  have dlin {y : M} {f h : M → ℝ} (hf : DiffScalar y f) (hh : DiffScalar y h)
      (v : Tangent M y) :
      d (fun z => c*f z + h z) y v = c*d f y v + d h y v := by
    have df : DiffScalar y (fun z => c * f z) := (mdifferentiableAt_const (c := c)).mul hf
    rw [d_add df hh,d_mul (mdifferentiableAt_const (c := c)) hf]
    have he : d (fun _ : M => c) y v = 0 := by simp [d]; rfl
    rw [he,mul_zero,add_zero]
  have he (y : M) (v : Tangent M y) := dlin (diff_scalar_on isOpen_univ (mem_univ y) hw)
    (diff_scalar_on isOpen_univ (mem_univ y) hq) v
  have hx := mem_extChartAt_source (I := M.model) x
  have ho := isOpen_extChartAt_source (I := M.model) x
  rw [lapChart g hs hx, lapChart g hw hx, lapChart g hq hx,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hX := raised_smooth g ho (coframe_smooth (x := x) i)
  have dh {f : M → ℝ} (hf : ScalarOn M univ f) :=
    diff_scalar_on ho hx (directional_smooth ho (hf.mono (subset_univ _)) hX)
  simp_rw [he]
  rw [dlin (dh hw) (dh hq)]
  ring

section Scaling
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "EM" => modelWithCornersSelf ℝ E

lemma taylorLower {F : E → ℝ} (hf : ContDiff ℝ ∞ F) {C : ℝ} (hc : 0 < C)
    (hd : ∀ x, ‖fderiv ℝ (fderiv ℝ F) x‖ ≤ C) (x y : E) :
    fderiv ℝ F x (y-x) ≤ F y - F x + C * ‖y-x‖^2 := by
  have d := (hf.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero
  have h := (convex_closedBall x ‖y-x‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hf.differentiable (by simp) z) (φ := fderiv ℝ F x)
    (C := C*‖y-x‖) (fun z hz => by
      have e := (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
        (fun a _ => d a) (fun a _ => hd a) (mem_univ x) (mem_univ z)
      exact e.trans (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall,dist_eq_norm] using hz) hc.le))
    (Metric.mem_closedBall_self (norm_nonneg _)) (show y ∈ Metric.closedBall x ‖y-x‖ by simp [Metric.mem_closedBall,dist_eq_norm])
  rw [Real.norm_eq_abs] at h
  linarith [(abs_le.mp h).1]
lemma touching (hM : Closed M) {w q : M → ℝ} (hw : ScalarOn M univ w)
    (hq : ScalarOn M univ q) (k A : ℝ) (x : M) (hp : ‖laplacian g q x‖ ≤ A)
    (hm : ∀ y, k*w x + q x ≤ k*w y + q y) : -max 1 A ≤ k*laplacian g w x := by
  have h := (minTest g hM (f := fun z => k*w z + q z)
    ((contMDiffOn_const.mul hw).add hq) hm).2
  rw [lapAddMul g hw hq] at h
  rw [Real.norm_eq_abs] at hp
  linarith only [h,le_abs_self (laplacian g q x),hp,le_max_right (1:ℝ) A]

set_option maxHeartbeats 450000 in
lemma scaledBound (hM : Closed M) {e : M → E} (he : ContMDiff M.model EM ∞ e)
    {C : ℝ} (hc : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ F : E → ℝ, ContDiff ℝ ∞ F →
      (∀ z, ‖fderiv ℝ F z‖ ≤ C) → (∀ z, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ C) →
      ∀ x, -A ≤ r^2 * laplacian g (fun y => F (r⁻¹ • e y)) x := by
  letI : CompactSpace M := hM.1
  let Q := fun (p : E × (E →L[ℝ] ℝ)) (x : M) => C*‖e x-p.1‖^2 - p.2 (e x-p.1)
  let H := fun z : (E × (E →L[ℝ] ℝ)) × E => C*‖z.2-z.1.1‖^2 - z.1.2 (z.2-z.1.1)
  have hh : ContDiff ℝ ∞ H := by
    have d := (contDiff_snd (E := E × (E →L[ℝ] ℝ)) (F := E) (𝕜 := ℝ) (n := ∞)).sub
      (contDiff_fst.comp contDiff_fst)
    exact (contDiff_const.mul (contDiff_norm_sq ℝ |>.comp d)).sub ((contDiff_snd.comp contDiff_fst).clm_apply d)
  have hq (p) : ScalarOn M univ (Q p) :=
    (hh.contMDiff.comp (contMDiff_const.prodMk_space he)).contMDiffOn
  have hj (p) (x) : JointAt Q p x := by
    have hz := hh.contMDiff.comp (contMDiff_fst.prodMk_space (he.comp contMDiff_snd))
    exact hz (p,x)
  have dl := paramLap g isOpen_univ (fun p _ => hq p) (fun p _ => hj p)
  obtain ⟨A,hA⟩ := (((isCompact_range he.continuous).prod
    (isCompact_closedBall (0 : E →L[ℝ] ℝ) C)).prod isCompact_univ).exists_bound_of_continuousOn
    (dl.mono (prod_mono (subset_univ _) (subset_univ _)))
  refine ⟨max 1 A,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro r hr hr1 F hf hd hd' x
  let w := fun y => F (r⁻¹ • e y)
  have sm : ContDiff ℝ ∞ (fun z : E => r⁻¹ • z) := contDiff_const.smul contDiff_id
  have hw : ScalarOn M univ w := ((hf.comp sm).contMDiff.comp he).contMDiffOn
  let p := (e x,r • fderiv ℝ F (r⁻¹ • e x))
  have hp : ‖laplacian g (Q p) x‖ ≤ A := hA (p,x)
    ⟨⟨mem_range_self _,by
      simp only [p,Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans (hd _)⟩,trivial⟩
  have hm (y : M) : r^2*w x + Q p x ≤ r^2*w y + Q p y := by
    have H := taylorLower hf hc hd' (r⁻¹ • e x) (r⁻¹ • e y)
    rw [← smul_sub,map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr)] at H
    simp only [w,Q,p,sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,map_zero,add_zero,ContinuousLinearMap.smul_apply,smul_eq_mul]
    field_simp at H
    simp only [one_div] at H
    linarith
  exact touching g hM hw (hq p) (r^2) A x hp hm
end Scaling

def chartSize (a x : M) :=
  ∑ i, ∑ j, |g.g x (coordField a i x) (coordField a j x)|

lemma metricBound {a x : M} (hx : x ∈ (extChartAt M.model a).source)
    (v : Tangent M x) (D : ℝ) (h : ∀ i, |coframe a i x v| ≤ D) :
    g.g x v v ≤ chartSize g a x * D^2 := by
  have eq := coframe_span hx v
  calc
    _ = g.g x (∑ i, coframe a i x v • coordField a i x)
        (∑ i, coframe a i x v • coordField a i x) := by rw [eq]
    _ ≤ _ := by
      simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
        chartSize,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      apply (le_abs_self _).trans
      simp only [abs_mul]
      have e := mul_le_mul (h i) (h j) (abs_nonneg _) ((abs_nonneg _).trans (h i))
      rw [g.symm x (coordField a j x) (coordField a i x)]
      nlinarith [mul_le_mul_of_nonneg_right e (abs_nonneg
        (g.g x (coordField a i x) (coordField a j x)))]

lemma chartDistance {a x y : M} (hx : x ∈ (extChartAt M.model a).source)
    (hy : y ∈ (extChartAt M.model a).source) {C : ℝ} (hc : 0 < C)
    (h : ∀ z ∈ segment ℝ (extChartAt M.model a x) (extChartAt M.model a y),
      z ∈ (extChartAt M.model a).target ∧ chartSize g a ((extChartAt M.model a).symm z) < C) :
    (distance g x y).toReal ≤ √C * dist (extChartAt M.model a x) (extChartAt M.model a y) := by
  let e := extChartAt M.model a
  let η := ContinuousAffineMap.lineMap (R := ℝ) (e x) (e y)
  let c := e.symm ∘ η
  have hh (r) (hr : r ∈ Geometry.unitInterval) :
      η r ∈ e.target ∧ chartSize g a (c r) < C := by
    apply h
    rw [segment_eq_image_lineMap]
    exact ⟨r,hr,rfl⟩
  have hs : ContMDiffOn RModel (modelWithCornersSelf ℝ (Model M)) 1 η Geometry.unitInterval :=
    (ContinuousAffineMap.contDiff _).contMDiff.contMDiffOn
  have hd : ContMDiffOn RModel M.model 1 c Geometry.unitInterval :=
    (contMDiffOn_extChartAt_symm a).comp hs (fun r hr => (hh r hr).1)
  have h0 : c 0 = x := by simp [c,η,ContinuousAffineMap.coe_lineMap_eq,e.left_inv hx]
  have h1 : c 1 = y := by simp [c,η,ContinuousAffineMap.coe_lineMap_eq,e.left_inv hy]
  let D := dist (e x) (e y)
  have hD : 0 ≤ D := dist_nonneg
  have bound (r) (hr : r ∈ Geometry.unitInterval) : speed g c r ≤ √C * D := by
    have hz : c r ∈ e.source := e.map_target (hh r hr).1
    have ht := mfderiv_comp_mfderivWithin r (mdifferentiableAt_extChartAt
      (I := M.model) (x := a) (by rw [← extChartAt_source (I := M.model)]; exact hz)) ((hd r hr).mdifferentiableWithinAt one_ne_zero)
      ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn r hr)
    have eq : ∀ t ∈ Geometry.unitInterval, (e ∘ c) t = η t :=
      fun t ht => e.right_inv (hh t ht).1
    have he : components a (c r) (velocity c Geometry.unitInterval r) = e y - e x := by
      change ((mfderiv M.model (modelWithCornersSelf ℝ (Model M)) e (c r)).comp
        (mfderivWithin RModel M.model c Geometry.unitInterval r)) 1 = _
      rw [← ht,mfderivWithin_congr_of_mem (I := RModel)
        (I' := modelWithCornersSelf ℝ (Model M)) eq hr]
      change mfderivWithin RModel (modelWithCornersSelf ℝ (Model M)) η Geometry.unitInterval r 1 = _
      have hη : HasDerivAt η (e y - e x) r := AffineMap.hasDerivAt_lineMap
      erw [mfderivWithin_eq_mfderiv ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn r hr)
        hη.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv]
      exact hη.deriv
    have hb (i) : |coframe a i (c r) (velocity c Geometry.unitInterval r)| ≤ D := by
      change |components a (c r) (velocity c Geometry.unitInterval r) i| ≤ D
      rw [he,show D = ‖e y - e x‖ by rw [← dist_eq_norm,dist_comm]]
      exact norm_le_pi_norm (e y - e x) i
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(metricBound g hz _ _ hb).trans ?_⟩
    rw [mul_pow,Real.sq_sqrt hc.le]
    exact mul_le_mul_of_nonneg_right (hh r hr).2.le (sq_nonneg _)
  have he : distance g x y ≤ ENNReal.ofReal (√C*D) := by
    refine le_trans (b := Geometry.length g c Geometry.unitInterval) ?_ ?_
    · exact iInf_le_of_le c (iInf_le_of_le hd (iInf_le_of_le h0 (iInf_le _ h1)))
    apply le_trans (b := ∫⁻ _ in Geometry.unitInterval, ENNReal.ofReal (√C*D))
    · exact setLIntegral_mono' measurableSet_Icc fun r hr => ENNReal.ofReal_le_ofReal (bound r hr)
    simp [Geometry.unitInterval]
  exact (ENNReal.toReal_le_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top he)
    ENNReal.ofReal_ne_top |>.mpr he).trans_eq (ENNReal.toReal_ofReal (by positivity))


lemma localDistance {a x : M} (hx : x ∈ (extChartAt M.model a).source) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : M × M in 𝓝 (x,x),
      (distance g p.1 p.2).toReal ≤ C * dist (extChartAt M.model a p.1) (extChartAt M.model a p.2) := by
  let e := extChartAt M.model a
  have ho := isOpen_extChartAt_source (I := M.model) a
  have hs : ContinuousAt (chartSize g a) x := by
    unfold chartSize
    unfold ContinuousAt
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ((g.smooth _ ho _ _ (extend_smooth a (basis a i))
      (extend_smooth a (basis a j))).continuousOn.continuousAt (ho.mem_nhds hx)).abs
  let C := max 1 (chartSize g a x + 1)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hb : {z | z ∈ e.target ∧ chartSize g a (e.symm z) < C} ∈ 𝓝[range M.model] (e x) := by
    rw [← map_extChartAt_nhds' hx]
    apply mem_map.mpr
    have hlt : chartSize g a x < C := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    filter_upwards [ho.mem_nhds hx,hs.eventually (gt_mem_nhds hlt)] with y hy h
    exact ⟨e.map_source hy,by rwa [e.left_inv hy]⟩
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhdsWithin_iff.mp hb
  have ne : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ Metric.ball (e x) r ∩ range M.model := by
    filter_upwards [ho.mem_nhds hx,(continuousAt_extChartAt' hx).eventually
      (Metric.ball_mem_nhds _ hr)] with y hy h
    exact ⟨hy,h,extChartAt_target_subset_range a (e.map_source hy)⟩
  refine ⟨√C,Real.sqrt_pos.mpr hc,?_⟩
  filter_upwards [continuousAt_fst.eventually ne,continuousAt_snd.eventually ne] with p h1 h2
  exact chartDistance g h1.1 h2.1 hc fun _ hz =>
    hr' (((convex_ball _ _).inter M.model.convex_range).segment_subset h1.2 h2.2 hz)

lemma uniformDistance [CompactSpace M] {E : Type} [NormedAddCommGroup E]
    {e : M → E} (he : Continuous e) (hi : Function.Injective e)
    (hl : ∀ x : M, ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : M × M in 𝓝 (x,x),
      (distance g p.1 p.2).toReal ≤ C * dist (e p.1) (e p.2)) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x y, dist (e x) (e y) < R →
      (distance g x y).toReal ≤ C * dist (e x) (e y) := by
  let P := fun S : Set (M × M) => ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
    ∀ p ∈ S, dist (e p.1) (e p.2) < R → (distance g p.1 p.2).toReal ≤ C * dist (e p.1) (e p.2)
  suffices P univ by
    obtain ⟨R,C,hR,hC,h⟩ := this
    exact ⟨R,C,hR,hC,fun x y => h (x,y) trivial⟩
  apply isCompact_univ.induction_on (p := P) ⟨1,1,zero_lt_one,zero_lt_one,by simp⟩
  · rintro S T h ⟨R,C,hR,hC,H⟩
    exact ⟨R,C,hR,hC,fun p hp => H p (h hp)⟩
  · rintro S T ⟨R,C,hR,hC,H⟩ ⟨r,c,hr,hc,h⟩
    refine ⟨min R r,max C c,lt_min hR hr,hC.trans_le (le_max_left _ _),?_⟩
    rintro p (hp|hp) hd
    · exact (H p hp (lt_min_iff.mp hd).1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
    exact (h p hp (lt_min_iff.mp hd).2).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
  rintro ⟨x,y⟩ _
  rw [nhdsWithin_univ]
  by_cases h : x = y
  · subst y
    obtain ⟨C,hC,H⟩ := hl x
    exact ⟨_,H,1,C,zero_lt_one,hC,fun p hp _ => hp⟩
  have hxy := dist_pos.mpr (hi.ne h)
  have cont : Continuous (fun p : M × M => dist (e p.1) (e p.2)) :=
    (he.comp continuous_fst).dist (he.comp continuous_snd)
  exact ⟨_,cont.continuousAt.eventually (lt_mem_nhds (half_lt_self hxy)),
    _,1,half_pos hxy,zero_lt_one,fun _ hp hd => (lt_asymm hp hd).elim⟩

/-- In the finite bump embedding, a whole chart map can be recovered
by a fixed linear projection near each point. -/
lemma chartEmbeddingBound [CompactSpace M] :
    ∃ (n : ℕ) (e : M → EuclideanSpace ℝ (Fin n)),
      ContMDiff M.model (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ∞ e ∧
      ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x y, dist (e x) (e y) < R →
        (distance g x y).toReal ≤ C * dist (e x) (e y) := by
  obtain ⟨ι,f,_⟩ := SmoothBumpCovering.exists_isSubordinate M.model
    (isClosed_univ (X := M)) (fun _ _ => univ_mem)
  letI := f.fintype
  let V := ι → Model M × ℝ
  let φ : M → V := fun x i => (f i x • extChartAt M.model (f.c i) x,f i x)
  have hφ : ContMDiff M.model (modelWithCornersSelf ℝ V) ∞ φ :=
    contMDiff_pi_module_iff.mpr fun i =>
      ((f i).contMDiff_smul contMDiffOn_extChartAt).prodMk_space (f i).contMDiff
  have inj : Function.Injective φ := by
    intro x y he
    let i := f.ind x trivial
    have hx : f i x = 1 := f.apply_ind x trivial
    have h := congrFun he i
    dsimp only [φ] at h
    obtain ⟨e1,e2⟩ := Prod.mk.inj h
    have hy : f i y = 1 := e2.symm.trans hx
    rw [hx,hy,one_smul,one_smul] at e1
    exact (extChartAt M.model (f.c i)).injOn (f.mem_extChartAt_source_of_eq_one hx)
      (f.mem_extChartAt_source_of_eq_one hy) e1
  let T : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have hT := T.toDiffeomorph.contMDiff.comp hφ
  refine ⟨_,_,hT,uniformDistance g hT.continuous (T.injective.comp inj) ?_⟩
  intro x
  let i := f.ind x trivial
  obtain ⟨C,hc,H⟩ := localDistance g (f.mem_extChartAt_ind_source x trivial)
  have near : ∀ᶠ y in 𝓝 x, (φ y i).1 = extChartAt M.model (f.c i) y := by
    filter_upwards [f.eventuallyEq_one x trivial] with y hy
    change f i y = 1 at hy
    exact congrArg (fun a : ℝ => a • extChartAt M.model (f.c i) y) hy |>.trans (one_smul _ _)
  refine ⟨C*(‖T.symm.toContinuousLinearMap‖+1),by positivity,?_⟩
  filter_upwards [H,continuousAt_fst.eventually near,continuousAt_snd.eventually near] with p h h1 h2
  refine h.trans ?_
  rw [← h1,← h2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc.le
  change dist (φ p.1 i).1 (φ p.2 i).1 ≤ _ * dist (T (φ p.1)) (T (φ p.2))
  have b := T.symm.toContinuousLinearMap.le_opNorm (T (φ p.1) - T (φ p.2))
  simp only [ContinuousLinearEquiv.coe_coe,map_sub,T.symm_apply_apply] at b
  rw [dist_eq_norm,dist_eq_norm]
  apply le_trans (b := ‖φ p.1 - φ p.2‖)
  · exact (norm_fst_le (φ p.1 i - φ p.2 i)).trans (norm_le_pi_norm (φ p.1 - φ p.2) i)
  exact b.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

theorem cutoffs (hM : Closed M) : Cutoffs g := by
  letI : CompactSpace M := hM.1
  obtain ⟨n,e,he,R,D,hR,hD,hd⟩ := chartEmbeddingBound g
  obtain ⟨C,hC,hw⟩ := unitCutoff (EuclideanSpace ℝ (Fin n))
  obtain ⟨A,hA,ha⟩ := scaledBound g hM he hC
  intro K _ δ hδ
  let k := A/δ
  have hk : 0 < k := div_pos hA hδ
  refine ⟨(D*3)^2*k,?_⟩
  have lim : Tendsto (fun t : ℝ => √(k*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => √(k*t)) by fun_prop).continuousWithinAt
      (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin,lim.eventually (gt_mem_nhds zero_lt_one),
    lim.eventually (gt_mem_nhds (show 0 < R/3 by positivity))] with t (ht : 0 < t) h1 h2
  let r := √(k*t)
  have hr : 0 < r := Real.sqrt_pos.mpr (mul_pos hk ht)
  have hr2 : r^2 = k*t := Real.sq_sqrt (mul_pos hk ht).le
  change r < 1 at h1
  change r < R/3 at h2
  let φ := fun x => r⁻¹ • e x
  obtain ⟨F,hF,hb,hi,hs,hf,hf'⟩ := hw (φ '' K)
  have sm : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) => r⁻¹ • z) :=
    (contDiff_const (c := r⁻¹)).smul (contDiff_id (E := EuclideanSpace ℝ (Fin n)))
  have hφ : ContMDiff M.model (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n))) ∞ φ := sm.contMDiff.comp he
  refine ⟨F ∘ φ,(hF.contMDiff.comp hφ).contMDiffOn,fun x => hb _,?_,?_,?_⟩
  · intro x hx
    exact mem_interior_iff_mem_nhds.mpr (hφ.continuous.continuousAt
      (mem_interior_iff_mem_nhds.mp (hi (mem_image_of_mem _ hx))))
  · intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩,hxy⟩ := hs (φ x) hx
    change dist (r⁻¹ • e x) (r⁻¹ • e y) < 3 at hxy
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),
      ← dist_eq_norm,inv_mul_lt_iff₀ hr] at hxy
    have h := (hd x y (by linarith)).trans (mul_le_mul_of_nonneg_left hxy.le hD.le)
    refine ⟨y,hy,?_⟩
    calc
      _ ≤ (D*(r*3))^2 := pow_le_pow_left₀ ENNReal.toReal_nonneg h 2
      _ = (D*3)^2*k*t := by rw [show D*(r*3) = D*3*r by ring,mul_pow (D*3),hr2]; ring
  · intro x
    have h := ha r hr h1.le F hF hf hf' x
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    rw [show r^2 * -(δ/t) = -A by rw [hr2]; unfold k; field_simp]
    exact h

end IndexGeometry.GEO12.LiYau.Endpoint

namespace IndexGeometry.GEO12.LiYau

theorem endpointComparison : Specs.IndexGeometry.GEO12.endpointComparison := by
  intro M g hM hn hconn hric u hu hp n a b ha hab hi hj
  exact Endpoint.comparisonOfCutoffs g hM hn hric hu hp ha hab hi hj (Endpoint.cutoffs g hM)

end IndexGeometry.GEO12.LiYau
