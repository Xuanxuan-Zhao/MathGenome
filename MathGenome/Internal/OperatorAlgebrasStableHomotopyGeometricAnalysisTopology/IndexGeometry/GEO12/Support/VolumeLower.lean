import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.PolarVolumeIntegration
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.GlobalGaussBonnetLocalization
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.RicciScalarBianchi
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.WeakEmbedding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.VolumeComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.VolumeBallBumps
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.VolumeDensitySobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Geodesics
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.Analysis.Matrix.Order
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.CurvatureTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.VolumeLower
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section
open scoped ENNReal Manifold
open MeasureTheory Set
namespace IndexGeometry.GEO12.VolumeLower
open _root_.IndexGeometry.GEO12.Geometry RicciFlow
local instance meas (N : Manifold) : MeasurableSpace N := borel N
local instance borelSpace (N : Manifold) : BorelSpace N := ⟨rfl⟩
variable {M : Manifold} {g h : RiemannianMetric M} {c : ℝ}

theorem distance_scale (hc : 0 < c)
    (H : ∀ x v w, h.g x v w = c^2 * g.g x v w) (x y : M) :
    distance h x y = ENNReal.ofReal c * distance g x y := by
  have hl (γ : ℝ → M) :
      length h γ Geometry.unitInterval = ENNReal.ofReal c * length g γ Geometry.unitInterval := by
    unfold length
    simp_rw [H, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, ENNReal.ofReal_mul hc.le]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  unfold distance
  simp only [hl, ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]

theorem rho_scale (V : Volume g) (U : Volume h) (hc : 0 < c)
    (H : ∀ x v w, h.g x v w = c^2 * g.g x v w) (a x : M) :
    Sobolev.rho U.density a x = c^M.dim * Sobolev.rho V.density a x := by
  have hg (b : Frame M x) : gram h x b = c^2 • gram g x b := by
    ext i j
    exact H x (b i) (b j)
  unfold Sobolev.rho
  rw [U.metric, V.metric]
  have hv (b : Frame M x) : volumeDensity h x b = c^M.dim * volumeDensity g x b := by
    unfold volumeDensity
    rw [hg, Matrix.det_smul,
      Fintype.card_fin, ← pow_mul, mul_comm 2, pow_mul, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (pow_nonneg hc.le _)]
  exact (congrArg (fun t : ℝ => t / |(tangentCoordChange M.model x a x).toLinearMap.det|) (hv (Pi.basisFun ℝ (Fin M.dim)))).trans (mul_div_assoc _ _ _)

open scoped Classical
open Sobolev in
private theorem chart_eval (ν : Measure M) (a : M) (s : Set M) (hs : MeasurableSet s) :
    let inv := (chart a).target.piecewise (chart a).symm (fun _ => a)
    (ν.restrict (chart a).source).map (chart a) (inv ⁻¹' s) =
      ν.restrict (chart a).source s := by
  classical
  intro inv
  have ht : MeasurableSet (chart a).target := by
    unfold chart
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  have hi : Measurable inv :=
    (continuousOn_extChartAt_symm a).measurable_piecewise continuousOn_const ht
  have ho : MeasurableSet (chart a).source := (isOpen_extChartAt_source (I := M.model) a).measurableSet
  rw [Measure.map_apply_of_aemeasurable ((continuousOn_extChartAt a).aemeasurable ho)
    (hi hs), Measure.restrict_apply' ho, Measure.restrict_apply' ho]
  congr 1
  ext x
  by_cases hx : x ∈ (chart a).source
  · have he : inv (chart a x) = x := by
      simp only [inv, piecewise_eq_of_mem _ _ _ ((chart a).map_source hx), (chart a).left_inv hx]
    simp only [mem_inter_iff, mem_preimage, he]
  · simp only [mem_inter_iff, hx, and_false]

open Sobolev in
theorem measure_scale (hm : Closed M) (V : Volume g) (U : Volume h) (hc : 0 < c)
    (H : ∀ x v w, h.g x v w = c^2 * g.g x v w) :
    U.measure.μ = ENNReal.ofReal (c^M.dim) • V.measure.μ := by
  have := hm.1
  let d := ENNReal.ofReal (c^M.dim)
  have hd : d ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun a : M => (chart a).source)
    (fun a => isOpen_extChartAt_source a)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩)
  have he := Set.eq_univ_of_univ_subset ht
  suffices U.measure.μ.restrict (⋃ a ∈ t, (chart a).source) =
      (d • V.measure.μ).restrict (⋃ a ∈ t, (chart a).source) by
    simpa only [he, Measure.restrict_univ] using this
  apply Measure.restrict_biUnion_finset_congr.mpr
  intro a _
  have ho : MeasurableSet (chart a).source := (isOpen_extChartAt_source a).measurableSet
  have hp : Measure.map (chart a) (U.measure.μ.restrict (chart a).source) =
      Measure.map (chart a) ((d • V.measure.μ).restrict (chart a).source) := by
    rw [Measure.restrict_smul, Measure.map_smul d
      ((continuousOn_extChartAt a).aemeasurable ho), U.measure.formula, V.measure.formula,
      ← withDensity_smul' d _ hd]
    congr 1
    funext y
    rw [Pi.smul_apply, smul_eq_mul, rho_scale V U hc H, ENNReal.ofReal_mul (pow_nonneg hc.le _)]
  ext1 s hs
  rw [← chart_eval _ a s hs, ← chart_eval (d • V.measure.μ) a s hs, hp]

theorem scaling : Specs.IndexGeometry.GEO12.VolumeLower.scaling := by
  intro M hm g h V U c hc H x r hr
  have he : {y | distance h x y < ENNReal.ofReal (c*r)} =
      {y | distance g x y < ENNReal.ofReal r} := by
    ext y
    simp only [mem_ofPred_eq, distance_scale hc H, ENNReal.ofReal_mul hc.le,
      ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  unfold ballVol
  rw [he, measure_scale hm V U hc H, Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hc.le _), mul_pow, mul_div_mul_left _ _ (pow_ne_zero _ hc.ne')]

/-- Tangent-line inequality integrated on the support of a probability density. -/
theorem entropy_support {X : Type} [MeasurableSpace X] (ν : Measure X)
    {s : Set X} (hs : MeasurableSet s) (hv : 0 < ν.real s)
    (u : X → ℝ) (hu : ∀ x, 0 ≤ u x) (hsupp : ∀ x ∉ s, u x = 0)
    (hmass : (∫ x, u x ∂ν) = 1)
    (hi : Integrable (fun x => u x * Real.log (u x)) ν) :
    -(∫ x, u x * Real.log (u x) ∂ν) ≤ Real.log (ν.real s) := by
  have hui : Integrable u ν := by
    by_contra hn
    rw [integral_undef hn] at hmass
    exact zero_ne_one hmass
  have ht : ν s ≠ ⊤ := ENNReal.toReal_pos_iff.mp hv |>.2.ne
  let v := ν.real s
  have hp : 0 < v := hv
  have hi' : Integrable (s.indicator (fun _ => (1 : ℝ))) ν :=
    (integrableOn_const ht).integrable_indicator hs
  have hle : ∀ x, -(u x * Real.log (u x)) ≤
      s.indicator (fun _ => (1 : ℝ)) x / v + u x * (Real.log v - 1) := by
    intro x
    by_cases hx : x ∈ s
    · rw [indicator_of_mem hx]
      rcases (hu x).eq_or_lt with hz | hz
      · simp [← hz, hp.le]
      have hlog := Real.log_le_sub_one_of_pos (show 0 < v⁻¹ / u x by positivity)
      rw [Real.log_div (inv_ne_zero hp.ne') hz.ne', Real.log_inv] at hlog
      have he : v⁻¹ / u x * u x = 1 / v := by field_simp
      have hmul := mul_le_mul_of_nonneg_right hlog hz.le
      rw [sub_mul, sub_mul, he] at hmul
      linarith
    · simp [hx, hsupp x hx]
  have h := integral_mono hi.neg ((hi'.div_const v).add
    (hui.mul_const (Real.log v - 1))) hle
  simp only [Pi.neg_apply, Pi.add_apply] at h
  rw [integral_neg, integral_add (hi'.div_const v) (hui.mul_const _),
    integral_div, integral_indicator_const _ hs, smul_eq_mul, mul_one, integral_mul_const, hmass,
    show ν.real s / v = 1 from div_self hp.ne'] at h
  change _ ≤ Real.log v
  linarith

theorem lower_of_estimate (est : Specs.IndexGeometry.GEO12.VolumeLower.estimate) :
    Specs.IndexGeometry.GEO12.VolumeLower.lower := by
  intro n K L
  obtain ⟨C, hC⟩ := est n K
  refine ⟨Real.exp (L-C), Real.exp_pos _, ?_⟩
  intro M hn hm hconn g V r hr hK hL x
  obtain ⟨hv, hu⟩ := hC M hn hm hconn g V r hr hK x
  apply (Real.le_log_iff_exp_le (div_pos hv (pow_pos hr n))).mp
  linarith

open Filter
open scoped Topology

/-- Bound W of a normalized cutoff using an upper scalar bound and a
gradient bound in terms of the volume b of the inner ball. -/
theorem cutoff_integral_bound (V : Volume g) (z E : M → ℝ) (hE : Integrable E V.measure.μ)
    {B : ℝ} (hB : 0 ≤ B) {r b A D : ℝ} (hr : 0 < r)
    (hb : 0 < b) {s : Set M} (hs : MeasurableSet s) (hv : 0 < V.measure.μ.real s)
    (hd : V.measure.μ.real s ≤ D * b)
    (hR : ∀ y, r^2 * scalar g y ≤ A)
    (hsupp : ∀ y ∉ s, z y = 0)
    (hmass : (∫ y, (z y)^2 ∂V.measure.μ) = 1)
    (hgrad : ∀ᵐ y ∂V.measure.μ, 4 * r^2 * E y ≤
      s.indicator (fun _ => 1) y * (B / b))
    (hi : Integrable (fun y => (z y)^2 * Real.log ((z y)^2)) V.measure.μ)
    (hiR : Integrable (fun y => r^2 * scalar g y * (z y)^2) V.measure.μ) :
    (∫ y, 4 * r^2 * E y + r^2 * scalar g y * (z y)^2 -
      (z y)^2 * Real.log ((z y)^2) ∂V.measure.μ) -
      (M.dim : ℝ)/2 * Real.log (4 * Real.pi * r^2) - M.dim ≤
      (B * D + A - M.dim / (2:ℝ) * Real.log (4 * Real.pi) - M.dim) +
        Real.log (V.measure.μ.real s / r^M.dim) := by
  let ν := V.measure.μ
  let u := fun y => (z y)^2
  have hui : Integrable u ν := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hmass)
  have he := entropy_support ν hs hv u (fun y => sq_nonneg _)
    (fun y hy => by simp [u, hsupp y hy]) hmass hi
  have ht : ν s ≠ ⊤ := (ENNReal.toReal_pos_iff.mp hv).2.ne
  have hind : Integrable (s.indicator (fun _ => (1 : ℝ))) ν :=
    (integrableOn_const ht).integrable_indicator hs
  have hg := hE.const_mul (4 * r^2)
  have h1 := integral_mono_ae hg (hind.mul_const (B / b)) hgrad
  rw [integral_mul_const, integral_indicator_const _ hs, smul_eq_mul, mul_one] at h1
  have h2 := integral_mono hiR (hui.const_mul A)
    (fun y => mul_le_mul_of_nonneg_right (hR y) (sq_nonneg (z y)))
  rw [integral_const_mul, show (∫ y, u y ∂ν) = 1 from hmass, mul_one] at h2
  have h3 : ν.real s * (B / b) ≤ B * D := by
    refine (mul_le_mul_of_nonneg_right hd (show 0 ≤ B / b by positivity)).trans_eq ?_
    field_simp
  have hsub := integral_sub (hg.add hiR) hi
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add hg hiR,
    Real.log_mul (by positivity : 4 * Real.pi ≠ 0) (pow_ne_zero 2 hr.ne'),
    Real.log_div hv.ne' (pow_ne_zero _ hr.ne'), Real.log_pow, Real.log_pow]
  unfold u ν at he
  unfold ν at h3
  push_cast
  linarith

theorem cutoff_bound (V : Volume g) (z : H1 V) {r b A D : ℝ} (hr : 0 < r)
    (hb : 0 < b) {s : Set M} (hs : MeasurableSet s) (hv : 0 < V.measure.μ.real s)
    (hd : V.measure.μ.real s ≤ D * b)
    (hR : ∀ y, r^2 * scalar g y ≤ A)
    (hsupp : ∀ y ∉ s, z.z y = 0)
    (hmass : (∫ y, (z.z y)^2 ∂V.measure.μ) = 1)
    (hgrad : ∀ᵐ y ∂V.measure.μ, 4 * r^2 * g.g y (z.grad y) (z.grad y) ≤
      s.indicator (fun _ => 1) y * (16 / b))
    (hi : Integrable (fun y => (z.z y)^2 * Real.log ((z.z y)^2)) V.measure.μ)
    (hiR : Integrable (fun y => r^2 * scalar g y * (z.z y)^2) V.measure.μ) :
    W g V (r^2) z ≤
      (16 * D + A - M.dim / (2:ℝ) * Real.log (4 * Real.pi) - M.dim) +
        Real.log (V.measure.μ.real s / r^M.dim) := by
  exact cutoff_integral_bound V z.z _ z.energy (B := 16) (by norm_num)
    hr hb hs hv hd hR hsupp hmass hgrad hi hiR

theorem mu_le_of_approximation (V : Volume g) (τ w : ℝ)
    (hbounded : BddBelow {t | ∃ u : M → ℝ, Normalized V u ∧
      t = entropy g V τ (potential τ u)})
    (u : ℕ → M → ℝ) (hu : ∀ i, Normalized V (u i))
    (ht : Tendsto (fun i => entropy g V τ (potential τ (u i))) atTop (𝓝 w)) :
    mu g V τ ≤ w := by
  apply ge_of_tendsto ht
  exact Eventually.of_forall fun i => csInf_le hbounded ⟨u i, hu i, rfl⟩

/-- Remaining geometric comparison, including the conversion of the
GEO-07 volume and distance to the GEO-12 chart measure and path infimum. -/
def Comparison : Prop :=
  ∀ (n : ℕ) (K : ℝ), ∃ A D : ℝ, ∀ (M : Manifold), M.dim = n → Closed M →
    ConnectedSpace M → ∀ (g : RiemannianMetric M) (V : Volume g) (r : ℝ), 0 < r →
    (∀ y : M, r^2 * rmNorm g y ≤ K) →
    (∀ y : M, r^2 * scalar g y ≤ A) ∧ ∀ x : M,
      MeasurableSet {y | distance g x y < ENNReal.ofReal r} ∧
      0 < ballVol V x r ∧ 0 < ballVol V x (r/2) ∧ ballVol V x r ≤ D * ballVol V x (r/2)

/-- The normalized half-ball cutoff and smooth positive approximation. -/
def Cutoffs : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M →
    ∀ (g : RiemannianMetric M) (V : Volume g) (r : ℝ), 0 < r → ∀ x : M,
    let s := {y | distance g x y < ENNReal.ofReal r}
    ∃ z : H1 V, (∀ y ∉ s, z.z y = 0) ∧
      (∫ y, (z.z y)^2 ∂V.measure.μ) = 1 ∧
      (∀ᵐ y ∂V.measure.μ, 4 * r^2 * g.g y (z.grad y) (z.grad y) ≤
        s.indicator (fun _ => 1) y * (16 / ballVol V x (r/2))) ∧
      Integrable (fun y => (z.z y)^2 * Real.log ((z.z y)^2)) V.measure.μ ∧
      Integrable (fun y => r^2 * scalar g y * (z.z y)^2) V.measure.μ ∧
      ∃ u : ℕ → M → ℝ, (∀ i, Normalized V (u i)) ∧
        Tendsto (fun i => entropy g V (r^2) (potential (r^2) (u i))) atTop
          (𝓝 (W g V (r^2) z))

def TrialBound : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M →
    ∀ (g : RiemannianMetric M) (V : Volume g) (τ K : ℝ), 0 < τ → (∀ x, τ * rmNorm g x ≤ K) →
      BddBelow {t | ∃ u : M → ℝ, Normalized V u ∧ t = entropy g V τ (potential τ u)}

theorem estimate_of_cutoffs (cmp : Comparison) (cuts : Cutoffs) (bd : TrialBound) :
    Specs.IndexGeometry.GEO12.VolumeLower.estimate := by
  intro n K
  obtain ⟨A,D,hd⟩ := cmp n K
  refine ⟨16 * D + A - n / (2:ℝ) * Real.log (4 * Real.pi) - n, ?_⟩
  intro M hn hm hconn g V r hr hK x
  obtain ⟨hR, hb⟩ := hd M hn hm hconn g V r hr hK
  obtain ⟨hs,hv,hv',hdoubling⟩ := hb x
  obtain ⟨z,hz,h1,hg,hi,hiR,u,hu,ht⟩ := cuts M hm hconn g V r hr x
  refine ⟨hv, (mu_le_of_approximation V _ _ (bd M hm hconn g V _ K (sq_pos_of_pos hr) hK)
    u hu ht).trans ?_⟩
  subst n
  exact cutoff_bound V z hr hv' hs hv hdoubling hR hz h1 hg hi hiR

open scoped Kronecker Matrix
open Matrix
private theorem pair_kron {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I I ℝ) (B : Matrix J J ℝ) (v w : I × J → ℝ) :
    v ⬝ᵥ (A ⊗ₖ B) *ᵥ w =
      ∑ i, ∑ j, A i j * ((fun k => v (i,k)) ⬝ᵥ B *ᵥ (fun k => w (j,k))) := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [mul_assoc, mul_left_comm]
private theorem trace_le_norm {I : Type} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (h : A.PosDef) (v : I × I → ℝ) :
    |v ⬝ᵥ vec A| ≤ Real.sqrt (v ⬝ᵥ (A ⊗ₖ A) *ᵥ v) * Real.sqrt (Fintype.card I : ℝ) := by
  have ht : Aᵀ = A := by simpa using h.isHermitian.eq
  have he : (A ⊗ₖ A) *ᵥ vec A⁻¹ = vec A := by
    rw [kronecker_mulVec_vec, ht, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), Matrix.one_mul]
  have hi : (A⁻¹)ᵀ = A⁻¹ := by rw [Matrix.transpose_nonsing_inv, ht]
  have hh := (h.kronecker h).star_dotProduct_mulVec_mul_le v (vec A⁻¹)
  simp only [star_trivial, he] at hh
  rw [vec_dotProduct_vec, hi, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne'), Matrix.trace_one] at hh
  rw [← Real.sqrt_mul (by simpa using (h.kronecker h).posSemidef.dotProduct_mulVec_nonneg v),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by simpa [sq] using hh)


private theorem pair_four {I : Type} [Fintype I] (A : Matrix I I ℝ)
    (T : I → I → I → I → ℝ) :
    let v := fun p : (I × I) × (I × I) => T p.1.1 p.1.2 p.2.2 p.2.1
    v ⬝ᵥ ((A ⊗ₖ A) ⊗ₖ (A ⊗ₖ A)) *ᵥ v =
    ∑ i, ∑ i', A i i' * ∑ j, ∑ j', A j j' * ∑ k, ∑ k', A k k' *
      ∑ l, ∑ l', A l l' * (T i j k l * T i' j' k' l') := by
  intro v
  rw [pair_kron]
  simp only [Fintype.sum_prod_type, kronecker_apply, Finset.mul_sum, mul_assoc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun j' _ => ?_
  simp only [v, mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_lhs =>
    arg 2
    ext l
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [mul_left_comm, mul_comm]

private theorem trace_four {I : Type} [Fintype I] (A : Matrix I I ℝ) (h : A.PosDef)
    (B : Matrix I I ℝ) (hb : ∀ i j, B j i = B i j) (T : I → I → I → I → ℝ) :
    let v := fun p : (I × I) × (I × I) => T p.1.1 p.1.2 p.2.2 p.2.1
    v ⬝ᵥ vec (A ⊗ₖ B) =
      ∑ j, ∑ k, B j k * ∑ i, ∑ l, A i l * T i j k l := by
  intro v
  have ha (i j : I) : A j i = A i j := by
    simpa using congrArg (fun B : Matrix I I ℝ => B i j) h.isHermitian.eq
  simp only [v, dotProduct, Fintype.sum_prod_type, vec, kronecker_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [ha i l, hb j k]
  ring

theorem scalar_abs_le (g : RiemannianMetric M) (x : M) :
    |scalar g x| ≤ rmNorm g x * M.dim := by
  let A := (gram g x (basis x))⁻¹
  have ha : A.PosDef := (Transport.Native.gramPositive g x (basis x)).inv
  let T := fun i j k l => rm g x (basis x i) (basis x j) (basis x k) (basis x l)
  have hh := trace_le_norm (A ⊗ₖ A) (ha.kronecker ha)
    (fun p => T p.1.1 p.1.2 p.2.2 p.2.1)
  rw [trace_four A ha A (fun i j => by simpa using congrArg (fun B => B i j) ha.isHermitian.eq) T, pair_four A T, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, ← sq, Real.sqrt_sq (Nat.cast_nonneg _)] at hh
  exact hh


private theorem rankOne_bound {I : Type} [Fintype I] [DecidableEq I]
    (G : Matrix I I ℝ) (h : G.PosDef) (u : I → ℝ) (v : (I × I) × (I × I) → ℝ) :
    let A := G⁻¹
    let Q := A ⊗ₖ A
    |v ⬝ᵥ vec (A ⊗ₖ vecMulVec u u)| ≤ Real.sqrt (v ⬝ᵥ (Q ⊗ₖ Q) *ᵥ v) *
      (Real.sqrt (Fintype.card I : ℝ) * (u ⬝ᵥ G *ᵥ u)) := by
  intro A Q
  let w := G *ᵥ u
  let W := G ⊗ₖ vecMulVec w w
  have hq : Q.PosDef := h.inv.kronecker h.inv
  have ht : Qᵀ = Q := by simpa using hq.isHermitian.eq
  have ha : A * G = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')
  have hag : G * A = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')
  have hw : A *ᵥ w = u := by unfold w; rw [mulVec_mulVec, ha, one_mulVec]
  have hat : Aᵀ = A := by simpa using h.inv.isHermitian.eq
  have he : (Q ⊗ₖ Q) *ᵥ vec W = vec (A ⊗ₖ vecMulVec u u) := by
    rw [kronecker_mulVec_vec, ht]
    unfold Q W
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, ha, Matrix.one_mul, mul_vecMulVec,
      vecMulVec_mul, ← mulVec_transpose, hat, hw]
  have hs : Wᵀ = W := by
    have hg : Gᵀ = G := by simpa using h.isHermitian.eq
    ext i j
    change G j.1 i.1 * (w j.2 * w i.2) = G i.1 j.1 * (w i.2 * w j.2)
    rw [← Matrix.transpose_apply G i.1 j.1, hg, mul_comm (w j.2)]
  have hh := (hq.kronecker hq).star_dotProduct_mulVec_mul_le v (vec W)
  simp only [star_trivial, he] at hh
  rw [vec_dotProduct_vec, hs] at hh
  unfold W at hh
  rw [← mul_kronecker_mul, hag, trace_kronecker, trace_one, vecMulVec_mul_vecMulVec,
    trace_vecMulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm w u] at hh
  have hnn : 0 ≤ u ⬝ᵥ G *ᵥ u := by simpa using h.posSemidef.dotProduct_mulVec_nonneg u
  rw [← Real.sqrt_sq hnn, ← Real.sqrt_mul (Nat.cast_nonneg _),
    ← Real.sqrt_mul (by simpa using (hq.kronecker hq).posSemidef.dotProduct_mulVec_nonneg v),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by simpa [sq,w] using hh)

set_option maxHeartbeats 1200000 in
private theorem ricci_expand (g : RiemannianMetric M) (x : M) (v : Tangent M x) :
    let b := basis x
    let u := b.equivFun v
    ricci g x v v = ∑ j, ∑ k, u j * u k * ricci g x (b j) (b k) := by
  intro b u
  obtain ⟨R,hr,_⟩ := Transport.canonical_representative g
  have he := Transport.ricci_eq g (Transport.metric g) (Transport.connection g)
    (Transport.pairing_eq g) (Transport.isLeviCivita g) R hr x
  have hv : v = ∑ i, u i • b i := by
    simpa only [Module.Basis.equivFun_symm_apply] using (b.equivFun.symm_apply_apply v).symm
  simp_rw [← he]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]
  simp only [mul_left_comm]

set_option maxHeartbeats 800000 in
private theorem gram_expand (g : RiemannianMetric M) (x : M) (v : Tangent M x) :
    let b := basis x
    let u := b.equivFun v
    u ⬝ᵥ gram g x b *ᵥ u = g.g x v v := by
  intro b u
  have hv : v = ∑ i, u i • b i := by
    simpa only [Module.Basis.equivFun_symm_apply] using (b.equivFun.symm_apply_apply v).symm
  rw [show g.g x v v = g.g x (∑ i, u i • b i) v by rw [← hv]]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (u i * ·)
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, mulVec, dotProduct, Geometry.gram, Matrix.of_apply, mul_comm]

theorem ricci_abs_le (g : RiemannianMetric M) (x : M) (v : Tangent M x) :
    |ricci g x v v| ≤ rmNorm g x * (Real.sqrt M.dim * g.g x v v) := by
  let G := gram g x (basis x)
  let u := (basis x).equivFun v
  have hg : G.PosDef := Transport.Native.gramPositive g x (basis x)
  let T := fun i j k l => rm g x (basis x i) (basis x j) (basis x k) (basis x l)
  have hh := rankOne_bound G hg u (fun p => T p.1.1 p.1.2 p.2.2 p.2.1)
  dsimp only at hh
  rw [trace_four G⁻¹ hg.inv (vecMulVec u u) (fun i j => mul_comm (u j) (u i)) T,
    pair_four G⁻¹ T, Fintype.card_fin, gram_expand g x v] at hh
  rw [ricci_expand]
  exact hh


theorem ricci_low_dim (g : RiemannianMetric M) (hn : M.dim ≤ 1) (x : M)
    (v : Tangent M x) : ricci g x v v = 0 := by
  obtain ⟨R,hr,_⟩ := Transport.canonical_representative g
  have h := Transport.symmetries g (Transport.metric g) (Transport.connection g)
    (Transport.pairing_eq g) (Transport.isLeviCivita g) R hr x
  rw [ricci_expand]
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
  apply mul_eq_zero_of_right
  unfold ricci traceMetric
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun l _ => ?_
  apply mul_eq_zero_of_right
  have hij : i = j := Fin.ext (by omega)
  subst i
  exact eq_zero_of_neg_eq (h _ _ _ _).1.symm

def modelK (n : ℕ) (K r : ℝ) : ℝ := -(Real.sqrt n * max K 0) / r^2

theorem ricci_lower {r K : ℝ} (hr : 0 < r) (x : M) (v : Tangent M x)
    (hK : r^2 * rmNorm g x ≤ K) :
    ((M.dim - 1 : ℕ) : ℝ) * modelK M.dim K r * g.g x v v ≤ ricci g x v v := by
  by_cases hn : M.dim ≤ 1
  · simp [Nat.sub_eq_zero_of_le hn, ricci_low_dim g hn]
  have hg : 0 ≤ g.g x v v := by
    by_cases hv : v = 0
    · simp [hv]
    exact (g.positive x v hv).le
  have ht : (1 : ℝ) ≤ (M.dim - 1 : ℕ) := by exact_mod_cast (show 1 ≤ M.dim - 1 by omega)
  have hk : modelK M.dim K r ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _))) (sq_nonneg _)
  have hu := (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    (show rmNorm g x * r^2 ≤ max K 0 by rw [mul_comm]; exact hK.trans (le_max_left _ _))
  calc
    _ ≤ 1 * modelK M.dim K r * g.g x v v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_right ht hk) hg
    _ = -(max K 0 / r^2 * (Real.sqrt M.dim * g.g x v v)) := by unfold modelK; ring
    _ ≤ -(rmNorm g x * (Real.sqrt M.dim * g.g x v v)) :=
      neg_le_neg (mul_le_mul_of_nonneg_right hu (mul_nonneg (Real.sqrt_nonneg _) hg))
    _ ≤ _ := (abs_le.mp (ricci_abs_le g x v)).1


open Sobolev in
theorem measure_pos_open (hm : Closed M) (V : Volume g) {s : Set M} (hs : IsOpen s)
    {a : M} (ha : a ∈ s) : 0 < V.measure.μ s := by
  let c := chart a
  have ht : MeasurableSet c.target := by
    unfold c chart
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  let f := fun y => ENNReal.ofReal (rho V.density a (c.symm y))
  have hf : AEMeasurable f (volume.restrict c.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((WeakEmbedding.rho_smooth V.density a).continuousOn.comp
        (continuousOn_extChartAt_symm a) c.mapsTo_symm)).aemeasurable ht
  have hp : ∀ᵐ y ∂volume.restrict c.target, f y ≠ 0 := by
    filter_upwards [ae_restrict_mem ht] with y hy
    exact (ENNReal.ofReal_pos.mpr (WeakEmbedding.rho_positive V.density a _ (c.map_target hy))).ne'
  have hint : M.model.IsInteriorPoint a := by
    change a ∈ M.model.interior M
    rw [← M.model.compl_boundary, hm.2]
    simp
  have ht' : c.target ∈ 𝓝 (c a) :=
    mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp hint)
  have hx : a ∈ c.source := mem_extChartAt_source a
  have hi : ContinuousAt c.symm (c a) :=
    (continuousOn_extChartAt_symm a _ (c.map_source hx)).continuousAt ht'
  let inv := c.target.piecewise c.symm (fun _ => a)
  have hn : inv ⁻¹' s ∩ c.target ∈ 𝓝 (c a) := by
    have hsa : s ∈ 𝓝 (c.symm (c a)) := by rw [c.left_inv hx]; exact hs.mem_nhds ha
    filter_upwards [hi.preimage_mem_nhds hsa, ht'] with y hy hyt
    exact ⟨by simpa only [mem_preimage, inv, piecewise_eq_of_mem _ _ _ hyt] using hy, hyt⟩
  have hv : 0 < volume.restrict c.target (inv ⁻¹' s) := by
    rw [Measure.restrict_apply' ht]
    exact Measure.measure_pos_of_mem_nhds volume hn
  by_contra! he
  have hz : V.measure.μ.restrict c.source s = 0 :=
    by rw [Measure.restrict_apply hs.measurableSet]; exact measure_mono_null inter_subset_left (nonpos_iff_eq_zero.mp he)
  have hmap := chart_eval V.measure.μ a s hs.measurableSet
  rw [V.measure.formula] at hmap
  exact hv.ne' (withDensity_absolutelyContinuous' hf hp (hmap.trans hz))

open P202.PolarIntegrationData P202.CompleteExponentialData
open P202.Geometry.PolarVolumeIntegration P202.Geometry.CompleteExponentialMinimizers

/-- The identifications still needed between the two manifold presentations.
The metric and Ricci comparisons use the same vector in each fiber. -/
def ComparisonTransport : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M →
  ∀ (g : RiemannianMetric M) (V : Volume g),
  ∃ (S : SmoothManifolds.AtlasData.SmoothManifold M.dim .euclidean M)
    (m : P202.MetricData.RiemannianMetric S)
    (C : P202.ConnectionData.Connection (P202.ConnectionData.tangentBundle S))
    (R : P202.CurvatureData.CurvatureTensor S),
    P202.LeviCivitaData.IsLeviCivita m C ∧ P202.CurvatureData.RepresentsCurvature C R ∧
    (∀ p w, ∃ v : Tangent M p, P202.MetricData.pairing m p w w = g.g p v v ∧
      P202.RicciData.ricci R p w w = ricci g p v v) ∧
    ∀ x r, 0 < r → {y | distance g x y < ENNReal.ofReal r} = metricBall m x r ∧
      V.measure.μ (metricBall m x r) = ballVolume m x r

theorem comparison_of_transport (tr : ComparisonTransport) : Comparison := by
  intro n K
  refine ⟨K * n, 2^n * Real.exp ((n-1 : ℕ) * Real.sqrt (Real.sqrt n * max K 0)), ?_⟩
  intro M hn hm hconn g V r hr hk
  subst n
  constructor
  · intro y
    have h := (le_abs_self _).trans (scalar_abs_le g y)
    refine (mul_le_mul_of_nonneg_left h (sq_nonneg r)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hk y) (Nat.cast_nonneg _)
  obtain ⟨S,m,C,R,hC,hR,he,hb⟩ := tr M hm hconn g V
  have hc := (Support.Geodesics.complete S m C hC).1 hm.1
  let k := modelK M.dim K r
  have hkn : k ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _))) (sq_nonneg _)
  have hl : P202.PolarComparisonData.RicciLowerBound m R k := by
    intro p w
    obtain ⟨v,hv,hw⟩ := he p w
    rw [hv, hw]
    exact ricci_lower hr p v (hk p)
  obtain ⟨_,_,_,hfin⟩ := VolumeComparison.relative S m hc C hC R hR k hkn hl
  obtain ⟨_,_,hD⟩ := VolumeComparison.bounds M.dim
  intro x
  have hv (t : ℝ) (ht : 0 < t) : ballVol V x t = (ballVolume m x t).toReal := by
    rw [ballVol, (hb x t ht).1, (hb x t ht).2]
  have hp (t : ℝ) (ht : 0 < t) : 0 < ballVol V x t := by
    rw [hv t ht]
    refine ENNReal.toReal_pos ?_ ((hfin x).1 t).ne
    rw [← (hb x t ht).2]
    apply (measure_pos_open hm V (metricBall_open m x t) (a := x) ?_).ne'
    change lengthDistance m x x < t
    rwa [lengthDistance_self]
  refine ⟨by rw [(hb x r hr).1]; exact (metricBall_open m x r).measurableSet,
    hp _ hr, hp _ (half_pos hr), ?_⟩
  have hs : Real.sqrt (-k) * r = Real.sqrt (Real.sqrt M.dim * max K 0) := by
    unfold k modelK
    rw [neg_div, neg_neg, Real.sqrt_div (mul_nonneg (Real.sqrt_nonneg _) (le_max_right _ _)),
      Real.sqrt_sq hr.le, div_mul_cancel₀ _ hr.ne']
  rw [hv _ hr, hv _ (half_pos hr), ← hs]
  exact (hD S m hc C hC R hR k hkn hl x r hr).1


/-- The density of a potential obtained from a strictly positive function. -/
theorem density_potential {τ : ℝ} (hτ : 0 < τ) (u : M → ℝ) (x : M) (hu : 0 < u x) :
    density τ (potential τ u) x = u x := by
  unfold density potential
  rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  convert Real.exp_log hu using 2
  ring

/-- A weak moment estimate suffices. The constant need only work on one
fixed metric. The integrand on the right is the Fisher information. -/
def MomentEstimate : Prop :=
  ∀ (M : Manifold), Closed M → ConnectedSpace M →
    ∀ (g : RiemannianMetric M) (V : Volume g) (τ : ℝ), 0 < τ →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ u : M → ℝ, Normalized V u →
      Integrable (fun x => u x * (u x)^δ) V.measure.μ ∧
      Integrable (fun x => gradSq g (potential τ u) x * u x) V.measure.μ ∧
      (∫ x, u x * (u x)^δ ∂V.measure.μ) ≤
        C * (1 + ∫ x, gradSq g (potential τ u) x * u x ∂V.measure.μ)

private theorem log_absorb {t δ a : ℝ} (ht : 0 < t) (hd : 0 < δ) (ha : 0 < a) :
    (1 + Real.log (a * δ)) / δ - a * t^δ ≤ -Real.log t := by
  have h := Real.log_le_sub_one_of_pos (show 0 < a * δ * t^δ by positivity)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow ht] at h
  rw [sub_le_iff_le_add, div_le_iff₀ hd]
  linarith

theorem trialBound_of_moment (hmom : MomentEstimate) : TrialBound := by
  intro M hm hc g V τ K hτ hk
  obtain ⟨δ,C,hd,hC,h⟩ := hmom M hm hc g V τ hτ
  let a := τ / C
  have ha : 0 < a := div_pos hτ hC
  let D := (1 + Real.log (a * δ)) / δ - K * M.dim -
    (M.dim : ℝ) / 2 * Real.log (4 * Real.pi * τ) - M.dim
  refine ⟨min 0 (D - τ), ?_⟩
  rintro t ⟨u,hu,rfl⟩
  obtain ⟨hi,hj,hb⟩ := h u hu
  have hui : Integrable u V.measure.μ := by
    by_contra hn
    exact zero_ne_one ((integral_undef hn).symm.trans hu.2.2)
  let f := potential τ u
  let F := fun x => (τ * (scalar g x + gradSq g f x) + f x - M.dim) * density τ f x
  change min _ _ ≤ ∫ x, F x ∂V.measure.μ
  by_cases hF : Integrable F V.measure.μ
  · refine (min_le_right _ _).trans ?_
    have hp (x : M) : D * u x + τ * (gradSq g f x * u x) - a * (u x * (u x)^δ) ≤ F x := by
      have hR : -(K * M.dim) ≤ τ * scalar g x := by
        have hh := mul_le_mul_of_nonneg_left (abs_le.mp (scalar_abs_le g x)).1 hτ.le
        have hh' := mul_le_mul_of_nonneg_right (hk x) (Nat.cast_nonneg M.dim (α := ℝ))
        linarith
      have hlog := log_absorb (hu.2.1 x) hd ha
      unfold F
      rw [show density τ f x = u x from density_potential hτ u x (hu.2.1 x)]
      calc
        _ = (D + τ * gradSq g f x - a * (u x)^δ) * u x := by ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (hu.2.1 x).le
          unfold D f potential
          linarith
    have hl := integral_mono (((hui.const_mul D).add (hj.const_mul τ)).sub
      (hi.const_mul a)) hF hp
    simp only [Pi.sub_apply, Pi.add_apply] at hl
    have he := integral_sub ((hui.const_mul D).add (hj.const_mul τ)) (hi.const_mul a)
    simp only [Pi.add_apply] at he
    rw [he, integral_add (hui.const_mul D) (hj.const_mul τ), integral_const_mul,
      integral_const_mul, integral_const_mul, hu.2.2] at hl
    have he' := mul_le_mul_of_nonneg_left hb ha.le
    rw [← mul_assoc, show a * C = τ from div_mul_cancel₀ _ hC.ne'] at he'
    linarith
  · rw [integral_undef hF]
    exact min_le_left _ _


open private gradient_clip from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.VolumeBallBumps

theorem fisher_square (g : RiemannianMetric M) {z : M → ℝ} (hz : ScalarOn M univ z)
    (τ : ℝ) (x : M) (hx : z x ≠ 0) :
    gradSq g (potential τ (fun y => (z y)^2)) x * (z x)^2 = 4 * gradSq g z x := by
  let φ := fun t : ℝ => -Real.log (t^2) - (M.dim : ℝ)/2 * Real.log (4 * Real.pi * τ)
  have hd : HasDerivAt φ (-2 / z x) (z x) := by
    have hh := ((((hasDerivAt_id' (z x)).pow 2).log (pow_ne_zero _ hx)).neg.sub_const
      ((M.dim : ℝ)/2 * Real.log (4 * Real.pi * τ)))
    convert hh using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  change g.g x (gradient g (φ ∘ z) x) (gradient g (φ ∘ z) x) * _ = _
  rw [gradient_clip hz x hd]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, gradSq]
  field_simp
  ring

theorem entropy_square (V : Volume g) {τ : ℝ} (hτ : 0 < τ) {z : M → ℝ}
    (hz : ScalarOn M univ z) (hp : ∀ x, z x ≠ 0) :
    entropy g V τ (potential τ (fun y => (z y)^2)) =
      ∫ x, 4 * τ * gradSq g z x + τ * scalar g x * (z x)^2 -
        (z x)^2 * Real.log ((z x)^2) -
        ((M.dim : ℝ)/2 * Real.log (4 * Real.pi * τ) + M.dim) * (z x)^2 ∂V.measure.μ := by
  unfold entropy
  apply integral_congr_ae
  filter_upwards with x
  rw [density_potential hτ _ x (sq_pos_of_ne_zero (hp x))]
  have he := fisher_square g hz τ x (hp x)
  unfold potential at *
  linear_combination τ * he


private theorem continuous_integral [CompactSpace M] (ν : Measure M) [IsFiniteMeasure ν]
    {f : ℝ → M → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun t => ∫ x, f t x ∂ν) := by
  simpa only [Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := ν) hf isCompact_univ)

set_option maxHeartbeats 1200000 in
/-- Add a positive constant to the square root and renormalize. The
continuous integral at parameter zero includes the zero set of z. -/
theorem mu_le_smooth [CompactSpace M] (V : Volume g) [IsFiniteMeasure V.measure.μ]
    {τ : ℝ} (hτ : 0 < τ)
    (hbounded : BddBelow {t | ∃ u : M → ℝ, Normalized V u ∧
      t = entropy g V τ (potential τ u)})
    {z : M → ℝ} (hz : ScalarOn M univ z) (hp : ∀ x, 0 ≤ z x)
    (hm : (∫ x, (z x)^2 ∂V.measure.μ) = 1)
    (hR : Continuous (scalar g)) (hG : Continuous (gradSq g z)) :
    mu g V τ ≤ ∫ x, 4 * τ * gradSq g z x + τ * scalar g x * (z x)^2 -
        (z x)^2 * Real.log ((z x)^2) -
        ((M.dim : ℝ)/2 * Real.log (4 * Real.pi * τ) + M.dim) * (z x)^2 ∂V.measure.μ := by
  have hzc : Continuous z := continuousOn_univ.mp hz.continuousOn
  let m := fun t : ℝ => ∫ x, (z x + t)^2 ∂V.measure.μ
  have hmc : Continuous m := by
    apply continuous_integral V.measure.μ (f := fun t x => (z x + t)^2)
    unfold Function.uncurry
    fun_prop
  have hm0 : m 0 = 1 := by simpa [m] using hm
  let a := fun t => (Real.sqrt (max (1/2) (m t)))⁻¹
  have hm' (t : ℝ) : 0 < max (1/2) (m t) := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hac : Continuous a :=
    (Real.continuous_sqrt.comp (continuous_const.max hmc)).inv₀
      (fun t => (Real.sqrt_pos.mpr (hm' t)).ne')
  have ha0 : a 0 = 1 := by norm_num [a,hm0]
  let w := fun t x => a t * (z x + t)
  let F := fun t x => 4 * τ * (a t ^ 2 * gradSq g z x) + τ * scalar g x * (w t x)^2 -
        (w t x)^2 * Real.log ((w t x)^2) -
        ((M.dim : ℝ)/2 * Real.log (4 * Real.pi * τ) + M.dim) * (w t x)^2
  have hf : Continuous (fun t => ∫ x, F t x ∂V.measure.μ) := by
    apply continuous_integral V.measure.μ (f := F)
    have hw : Continuous (fun p : ℝ × M => (w p.1 p.2)^2) := by unfold w; fun_prop
    exact (((continuous_const.mul ((hac.comp continuous_fst |>.pow 2).mul
      (hG.comp continuous_snd))).add ((continuous_const.mul (hR.comp continuous_snd)).mul hw)).sub
      (Real.continuous_mul_log.comp hw)).sub (continuous_const.mul hw)
  suffices mu g V τ ≤ ∫ x, F 0 x ∂V.measure.μ by simpa only [F,w,ha0,one_pow,one_mul,add_zero] using this
  apply ge_of_tendsto (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 1/2 < m t :=
    hmc.continuousAt.eventually (lt_mem_nhds (by norm_num [hm0]))
  filter_upwards [self_mem_nhdsWithin, hev.filter_mono nhdsWithin_le_nhds] with t ht hmt
  have ht' : 0 < t := ht
  have hw : ScalarOn M univ (w t) := by
    unfold ScalarOn w
    exact contMDiffOn_const.mul (hz.add contMDiffOn_const)
  have hwp (x : M) : 0 < w t x :=
    mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr (hm' _))) (add_pos_of_nonneg_of_pos (hp x) ht')
  have hu : Normalized V (fun x => (w t x)^2) := by
    refine ⟨?_, fun x => sq_pos_of_pos (hwp x), ?_⟩
    · simp only [sq]
      exact hw.mul hw
    · simp only [w,mul_pow,integral_const_mul]
      change a t ^ 2 * m t = 1
      unfold a
      rw [inv_pow, Real.sq_sqrt (hm' t).le, max_eq_right hmt.le, inv_mul_cancel₀ (by linarith)]
  refine le_trans (csInf_le hbounded ⟨_,hu,rfl⟩) (le_of_eq ?_)
  rw [entropy_square V hτ hw (fun x => (hwp x).ne')]
  apply integral_congr_ae
  filter_upwards with x
  have he : gradSq g (w t) x = a t ^ 2 * gradSq g z x := by
    have hd : HasDerivAt (fun y => a t * (y+t)) (a t) (z x) := by
      simpa using (((hasDerivAt_id' (z x)).add_const t).const_mul (a t))
    have hgrad : Geometry.gradient g (w t) x = a t • Geometry.gradient g z x :=
      gradient_clip (g := g) (φ := fun y => a t * (y+t)) hz x hd
    simp only [gradSq,hgrad,map_smul,LinearMap.smul_apply,smul_eq_mul,sq,mul_assoc]
  unfold F
  rw [he]


theorem scalar_smooth (g : RiemannianMetric M) : ScalarOn M univ (scalar g) := by
  obtain ⟨R,hr,_⟩ := Transport.canonical_representative g
  rw [← Transport.scalar_eq g _ _ (Transport.pairing_eq g) (Transport.isLeviCivita g) R hr]
  exact Transport.global_smooth (M := M)
    ⟨_,P202.Geometry.RicciScalarBianchi.scalar_smooth (Transport.metric g) R⟩

/-- Smooth approximations with a uniform gradient factor B are enough.
This permits smoothing the distance before clipping to a bump. -/
def SmoothCutoffs : Prop :=
  ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : Manifold), M.dim = n → Closed M →
    ConnectedSpace M → ∀ (g : RiemannianMetric M) (V : Volume g),
    ∀ (r : ℝ), 0 < r → ∀ x : M,
    IsFiniteMeasure V.measure.μ →
    MeasurableSet {y | distance g x y < ENNReal.ofReal (r/2)} →
    0 < ballVol V x (r/2) →
    let s := {y | distance g x y < ENNReal.ofReal r}
    ∃ z : M → ℝ, ScalarOn M univ z ∧ (∀ y, 0 ≤ z y) ∧
      (∀ y ∉ s, z y = 0) ∧ (∫ y, (z y)^2 ∂V.measure.μ) = 1 ∧
      ∀ᵐ y ∂V.measure.μ, 4 * r^2 * gradSq g z y ≤
        s.indicator (fun _ => 1) y * (B / ballVol V x (r/2))

theorem finite_of_transport (tr : ComparisonTransport) (hm : Closed M)
    (hc : ConnectedSpace M) (V : Volume g) {r : ℝ} (hr : 0 < r)
    (hp : ∀ x, 0 < ballVol V x r) : IsFiniteMeasure V.measure.μ := by
  have := hm.1
  obtain ⟨S,m,_,_,_,_,_,hb⟩ := tr M hm hc g V
  have hl : IsLocallyFiniteMeasure V.measure.μ := by
    constructor
    intro x
    refine ⟨_, ?_, (ENNReal.toReal_pos_iff.mp (hp x)).2⟩
    rw [(hb x r hr).1]
    apply (metricBall_open m x r).mem_nhds
    change lengthDistance m x x < r
    rwa [lengthDistance_self]
  exact isFiniteMeasure_iff_isFiniteMeasureOnCompacts_of_compactSpace.mpr inferInstance

set_option maxHeartbeats 900000 in
theorem estimate_of_smooth (tr : ComparisonTransport) (cuts : SmoothCutoffs)
    (mom : MomentEstimate) : Specs.IndexGeometry.GEO12.VolumeLower.estimate := by
  intro n K
  obtain ⟨A,D,hd⟩ := comparison_of_transport tr n K
  obtain ⟨B,hB,hcut⟩ := cuts n
  refine ⟨B * D + A - n / (2:ℝ) * Real.log (4 * Real.pi) - n, ?_⟩
  intro M hn hm hc g V r hr hk x
  have := hm.1
  obtain ⟨hR,hb⟩ := hd M hn hm hc g V r hr hk
  have hfin := finite_of_transport tr hm hc V hr (fun y => (hb y).2.1)
  obtain ⟨hs,hv,hv',hdoubling⟩ := hb x
  have hsc : Continuous (scalar g) := continuousOn_univ.mp (scalar_smooth g).continuousOn
  have hz := hcut M hn hm hc g V
  have ht : MeasurableSet {y | distance g x y < ENNReal.ofReal (r/2)} := by
    obtain ⟨S,m,_,_,_,_,_,he⟩ := tr M hm hc g V
    rw [(he x _ (half_pos hr)).1]
    exact (metricBall_open m x _).measurableSet
  obtain ⟨z,hsm,hp,hzs,h1,hg⟩ := hz r hr x hfin ht hv'
  have hG : Continuous (gradSq g z) := continuousOn_univ.mp (LocalEstimate.gradSq_smooth g hsm).continuousOn
  have hzc : Continuous z := continuousOn_univ.mp hsm.continuousOn
  have hi {f : M → ℝ} (h : Continuous f) : Integrable f V.measure.μ := by
    rw [← integrableOn_univ]
    exact h.continuousOn.integrableOn_compact isCompact_univ
  have hlog : Integrable (fun y => (z y)^2 * Real.log ((z y)^2)) V.measure.μ :=
    hi (Real.continuous_mul_log.comp (hzc.pow 2))
  have hpot : Integrable (fun y => r^2 * scalar g y * (z y)^2) V.measure.μ :=
    hi ((continuous_const.mul hsc).mul (hzc.pow 2))
  have hτ := sq_pos_of_pos hr
  have bd := trialBound_of_moment mom M hm hc g V _ K hτ hk
  refine ⟨hv, (mu_le_smooth V hτ bd hsm hp h1 hsc hG).trans ?_⟩
  subst n
  have he := cutoff_integral_bound V z _ (hi hG) hB hr hv' hs hv hdoubling hR hzs h1 hg hlog hpot
  have hsub := integral_sub ((((hi hG).const_mul (4*r^2)).add hpot).sub hlog)
    ((hi (hzc.pow 2)).const_mul ((M.dim : ℝ)/2 * Real.log (4 * Real.pi * r^2) + M.dim))
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply] at hsub
  rw [hsub, integral_const_mul, h1, mul_one, ← sub_sub]
  exact he


/-- Geometric construction needed before normalization. -/
def BallBumps : Prop :=
  ∀ n : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (M : Manifold), M.dim = n → Closed M →
    ConnectedSpace M → ∀ (g : RiemannianMetric M) (r : ℝ), 0 < r → ∀ x : M,
    let s := {y | distance g x y < ENNReal.ofReal r}
    ∃ η : M → ℝ, ScalarOn M univ η ∧ (∀ y, 0 ≤ η y) ∧
      (∀ y ∉ s, η y = 0) ∧ (∀ y, distance g x y < ENNReal.ofReal (r/2) → η y = 1) ∧
      ∀ y, 4 * r^2 * gradSq g η y ≤ s.indicator (fun _ => 1) y * B

set_option maxHeartbeats 800000 in
theorem normalize_bumps (bumps : BallBumps) : SmoothCutoffs := by
  intro n
  obtain ⟨B,hB,h⟩ := bumps n
  refine ⟨B,hB,?_⟩
  intro M hn hm hc g V r hr x hfin ht hv s
  have := hm.1
  obtain ⟨η,hη,hp,hs,h1,hg⟩ := h M hn hm hc g r hr x
  let m := ∫ y, (η y)^2 ∂V.measure.μ
  let t := {y | distance g x y < ENNReal.ofReal (r/2)}
  have hi : Integrable (fun y => (η y)^2) V.measure.μ := by
    rw [← integrableOn_univ]
    exact ((continuousOn_univ.mp hη.continuousOn).pow 2).continuousOn.integrableOn_compact isCompact_univ
  have hl : ballVol V x (r/2) ≤ m := by
    have hle (y : M) : t.indicator (fun _ => (1 : ℝ)) y ≤ (η y)^2 := by
      by_cases hy : y ∈ t
      · rw [indicator_of_mem hy, h1 y hy, one_pow]
      · rw [indicator_of_notMem hy]
        exact sq_nonneg _
    have hle' := integral_mono ((integrable_const (1 : ℝ)).indicator ht) hi hle
    rw [integral_indicator_const _ ht, smul_eq_mul, mul_one] at hle'
    exact hle'
  have hm' := hv.trans_le hl
  let a := (Real.sqrt m)⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hm')
  have ha2 : a ^ 2 = m⁻¹ := by unfold a; rw [inv_pow, Real.sq_sqrt hm'.le]
  let z := fun y => a * η y
  refine ⟨z, contMDiffOn_const.mul hη, fun y => mul_nonneg ha.le (hp y),
    fun y hy => by simp [z,hs y hy], ?_, Eventually.of_forall fun y => ?_⟩
  · simp only [z,mul_pow,integral_const_mul,ha2]
    exact inv_mul_cancel₀ hm'.ne'
  · have hd : HasDerivAt (fun u : ℝ => a * u) a (η y) := by
      simpa using (hasDerivAt_id' (η y)).const_mul a
    have he : Geometry.gradient g z y = a • Geometry.gradient g η y :=
      gradient_clip (g := g) (φ := fun u => a * u) hη y hd
    have he' : gradSq g z y = a^2 * gradSq g η y := by
      simp only [gradSq,he,map_smul,LinearMap.smul_apply,smul_eq_mul,sq,mul_assoc]
    have hu : 0 ≤ s.indicator (fun _ => (1 : ℝ)) y := indicator_nonneg (fun _ _ => zero_le_one) _
    rw [he',ha2,← mul_assoc, mul_comm (4*r^2), mul_assoc]
    refine (mul_le_mul_of_nonneg_left (hg y) (inv_nonneg.mpr hm'.le)).trans ?_
    rw [mul_comm m⁻¹, mul_assoc, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB hv hl) hu


section Presentation
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MapData
  SmoothManifolds.TensorData SmoothManifolds.DifferentialData
  P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
set_option maxHeartbeats 1000000
variable {S : SmoothManifold M.dim .euclidean M}

set_option backward.isDefEq.respectTransparency false in
private theorem ricci_natural
    (m : P202.MetricData.RiemannianMetric S)
    (h : P202.MetricData.RiemannianMetric M.presentation)
    (C : Connection (tangentBundle S)) (D : Connection (tangentBundle M.presentation))
    (R : CurvatureTensor S) (T : CurvatureTensor M.presentation)
    (hC : IsLeviCivita m C) (hD : IsLeviCivita h D)
    (hR : RepresentsCurvature C R) (hT : RepresentsCurvature D T)
    (e : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace M.presentation x)
    (hto : IsSmoothMap M.presentation S id) (hfrom : IsSmoothMap S M.presentation id)
    (he : ∀ x, IsDifferential S M.presentation id x (e x).toLinearMap)
    (hp : ∀ x v w, P202.MetricData.pairing m x v w =
      P202.MetricData.pairing h x (e x v) (e x w))
    (x : M) (v : TangentSpace S x) :
    P202.RicciData.ricci R x v v = P202.RicciData.ricci T x (e x v) (e x v) := by
  letI : AddCommGroup (TangentSpace S x) := Module.addCommMonoidToAddCommGroup ℝ
  letI : AddCommGroup (TangentSpace M.presentation x) := Module.addCommMonoidToAddCommGroup ℝ
  let A : Module.End ℝ (TangentSpace S x) :=
    { toFun := fun u => R.val x u v v
      map_add' := by intros; simp only [map_add, LinearMap.add_apply]
      map_smul' := by intros; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  let B : Module.End ℝ (TangentSpace M.presentation x) :=
    { toFun := fun u => T.val x u (e x v) (e x v)
      map_add' := by intros; simp only [map_add, LinearMap.add_apply]
      map_smul' := by intros; simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hf : IsLocalDiffeomorphism S M.presentation id :=
    ⟨hfrom, fun p => ⟨id, hto p, rfl, EventuallyEq.rfl, EventuallyEq.rfl⟩⟩
  have eq : (e x).conj A = B := by
    apply LinearMap.ext
    intro w
    have hh := P202.GlobalGaussBonnet.localIsometry_curvatureTensor id hf
      (fun p => (e p).toLinearMap) he m h (fun p a b => (hp p a b).symm)
      C D hC hD R T hR hT x ((e x).symm w) v v
    change e x (R.val x ((e x).symm w) v v) =
      T.val x (e x ((e x).symm w)) (e x v) (e x v) at hh
    rw [LinearEquiv.apply_symm_apply] at hh
    exact hh
  change LinearMap.trace ℝ _ A = LinearMap.trace ℝ _ B
  rw [← eq]
  exact (LinearMap.trace_conj' A (e x)).symm

open private euclideanInteriorChart euclideanInteriorChart_source from
  MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

private theorem rechart_mem (hto : IsSmoothMap M.presentation S id)
    (hfrom : IsSmoothMap S M.presentation id) (a : M) :
    euclideanInteriorChart (Atlas.chart M a) ∈ S.smoothStructure.val := by
  have ht := S.smoothStructure.property
  have he := ht.2 _ (SmoothManifolds.maximalExtension_isContDiffAtlas ht.1)
    (SmoothManifolds.subset_maximalExtension ht.1)
  apply (Set.ext_iff.mp he _).mp
  intro c hc
  have ha := M.compatible (chart_mem_atlas _ a)
  apply SmoothManifolds.contDiffCompatible_of_germs
  · intro p hp hpc
    rw [euclideanInteriorChart_source] at hp
    exact (hto p).2 _ ha c hc hp.1 hpc
  · intro p hpc hp
    rw [euclideanInteriorChart_source] at hp
    exact (hfrom p).2 c hc _ ha hpc hp.1

open scoped ContDiff in
private theorem rechart_source (hm : Closed M) (a : M) :
    (euclideanInteriorChart (Atlas.chart M a)).source = (Atlas.chart M a).source := by
  rw [euclideanInteriorChart_source]
  apply inter_eq_self_of_subset_left
  intro x hx
  have hi : M.model.IsInteriorPoint x := by
    change x ∈ M.model.interior M
    rw [← M.model.compl_boundary, hm.2]
    simp
  have ht := (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := M.model)
    (n := ∞) (by simp) (chart_mem_atlas _ a) hx).mp hi
  have hs : range M.model ⊆ SmoothManifolds.ModelData.modelSet M.dim M.kind := by
    rintro _ ⟨z,rfl⟩
    rw [M.inclusion]
    exact z.property
  change (Atlas.chart M a x).val ∈ interior _
  have hv : extChartAt M.model a x = (Atlas.chart M a x).val := M.inclusion _
  rw [← hv]
  exact interior_mono ((extChartAt_target_subset_range a).trans hs) ht

open SmoothManifolds.TangentBundleData
private theorem in_coordinates (a x : M) (hx : x ∈ (Atlas.chart M a).source)
    (v : Tangent M x) :
    (P202.MetricData.tangentStructure M.presentation).fiberCoordinates.equiv
      (Atlas.chart M a) (M.compatible (chart_mem_atlas _ a)) x hx (Atlas.tangentEquiv M x v) =
      components a x v := by
  have h := Transport.coordinates a x hx v
  rw [(P202.MetricData.tangentRealization M.presentation).coordinates (Transport.index a) x hx] at h
  exact h

private theorem components_frame (a x : M) (hx : x ∈ (Atlas.chart M a).source) (i : Fin M.dim) :
    components a x (WeakEmbedding.coordinateFrame a x i) = Pi.basisFun ℝ (Fin M.dim) i := by
  let t := trivializationAt (Model M) (TangentSpace M.model) a
  have ht : x ∈ t.baseSet := hx
  have he : (t.linearEquivAt (R := ℝ) x ht) (WeakEmbedding.coordinateFrame a x i) =
      Pi.basisFun ℝ (Fin M.dim) i := by
    unfold WeakEmbedding.coordinateFrame
    dsimp only
    erw [dite_eq_left ht, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  have md := mdifferentiableAt_extChartAt (I := M.model) (x := a) hx
  unfold components mfderiv
  rw [ite_eq_left md]
  exact he

private theorem transport_coordinates
    (e : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace M.presentation x)
    (hto : IsSmoothMap M.presentation S id) (hfrom : IsSmoothMap S M.presentation id)
    (he : ∀ x, IsDifferential S M.presentation id x (e x).toLinearMap)
    (K : FiberCoordinates S) (a x : M) (hx : x ∈ (euclideanInteriorChart (Atlas.chart M a)).source)
    (v : TangentSpace S x) :
    components a x ((Atlas.tangentEquiv M x).symm (e x v)) =
      K.equiv _ (rechart_mem hto hfrom a) x hx v := by
  have hx' := hx
  rw [euclideanInteriorChart_source] at hx'
  have ha := M.compatible (chart_mem_atlas _ a)
  let J := (P202.MetricData.tangentStructure M.presentation).fiberCoordinates
  have jac := SmoothManifolds.differential_jacobian S M.presentation id hfrom x _
    (he x) _ _ (rechart_mem hto hfrom a) ha hx hx'.1
    (K.equiv _ (rechart_mem hto hfrom a) x hx) (J.equiv _ ha x hx'.1)
    (K.isCoordinates _ (rechart_mem hto hfrom a) x hx) (J.isCoordinates _ ha x hx'.1)
    univ id isOpen_univ (mem_univ _) contDiffOn_id EventuallyEq.rfl v
  rw [← in_coordinates a x hx'.1, LinearEquiv.apply_symm_apply]
  rw [fderiv_id] at jac
  exact jac

private theorem metric_weight
    (m : P202.MetricData.RiemannianMetric S) (V : Volume g)
    (e : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace M.presentation x)
    (hto : IsSmoothMap M.presentation S id) (hfrom : IsSmoothMap S M.presentation id)
    (he : ∀ x, IsDifferential S M.presentation id x (e x).toLinearMap)
    (hp : ∀ x v w, P202.MetricData.pairing m x v w =
      g.g x ((Atlas.tangentEquiv M x).symm (e x v)) ((Atlas.tangentEquiv M x).symm (e x w)))
    (K : FiberCoordinates S) (a x : M) (hx : x ∈ (euclideanInteriorChart (Atlas.chart M a)).source) :
    Real.sqrt (P202.VolumeData.gramMatrix m K _ (rechart_mem hto hfrom a) ⟨x,hx⟩).det =
      Sobolev.rho V.density a x := by
  have hx' := hx
  rw [euclideanInteriorChart_source] at hx'
  have hs : x ∈ (Sobolev.chart a).source := by rw [Sobolev.chart,extChartAt_source]; exact hx'.1
  let L := K.equiv _ (rechart_mem hto hfrom a) x hx
  have hf (i : Fin M.dim) :
      (Atlas.tangentEquiv M x).symm (e x (L.symm (Pi.basisFun ℝ _ i))) =
        WeakEmbedding.coordinateFrame a x i := by
    have hi := isInvertible_mfderiv_extChartAt (I := M.model) (x := a) hs
    have hv := transport_coordinates e hto hfrom he K a x hx (L.symm (Pi.basisFun ℝ _ i))
    rw [show K.equiv _ (rechart_mem hto hfrom a) x hx = L from rfl,
      LinearEquiv.apply_symm_apply] at hv
    exact hi.injective (hv.trans (components_frame a x hx'.1 i).symm)
  rw [WeakEmbedding.rho_eq_frame _ a x hs, V.metric]
  unfold volumeDensity
  apply congrArg Real.sqrt
  apply congrArg Matrix.det
  ext i j
  change P202.MetricData.pairing m x (L.symm (Pi.basisFun ℝ _ i)) (L.symm (Pi.basisFun ℝ _ j)) = _
  rw [hp,hf,hf]
  rfl

private theorem chart_source_eq (hm : Closed M) (a : M) :
    (euclideanInteriorChart (Atlas.chart M a)).source = (Sobolev.chart a).source := by
  rw [rechart_source hm, Sobolev.chart, extChartAt_source]

private theorem chart_val (a x : M) :
    ((euclideanInteriorChart (Atlas.chart M a)) x).val = Sobolev.chart a x :=
  (Support.AtlasComparison.extValue M a x).symm

open SmoothManifolds.ModelData
private theorem target_iff (hm : Closed M) (a : M) (y : Euclidean M.dim) :
    (⟨y,mem_univ _⟩ : ModelSpace M.dim .euclidean) ∈
      (euclideanInteriorChart (Atlas.chart M a)).target ↔ y ∈ (Sobolev.chart a).target := by
  let c := euclideanInteriorChart (Atlas.chart M a)
  let d := Sobolev.chart a
  have he : c.source = d.source := chart_source_eq hm a
  constructor
  · intro hy
    let z : ModelSpace M.dim .euclidean := ⟨y,mem_univ _⟩
    have hx : c.symm z ∈ d.source := he ▸ c.map_target hy
    have hval : d (c.symm z) = y :=
      (chart_val a _).symm.trans (congrArg Subtype.val (c.right_inv hy))
    exact hval ▸ d.map_source hx
  · intro hy
    have hx : d.symm y ∈ c.source := he.symm ▸ d.map_target hy
    have hval : c (d.symm y) = ⟨y,mem_univ _⟩ :=
      Subtype.ext ((chart_val a _).trans (d.right_inv hy))
    exact hval ▸ c.map_source hx

open P202.Geometry.RiemannianVolume
private theorem volume_transport (hm : Closed M)
    (m : P202.MetricData.RiemannianMetric S) (V : Volume g)
    (e : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace M.presentation x)
    (hto : IsSmoothMap M.presentation S id) (hfrom : IsSmoothMap S M.presentation id)
    (he : ∀ x, IsDifferential S M.presentation id x (e x).toLinearMap)
    (hp : ∀ x v w, P202.MetricData.pairing m x v w =
      g.g x ((Atlas.tangentEquiv M x).symm (e x v)) ((Atlas.tangentEquiv M x).symm (e x w))) :
    V.measure.μ = P202.CutNullData.volume m := by
  have := hm.1
  obtain ⟨μ,hreg,hfin,hint,hchart⟩ := measure_chart_exists m
  have hμ : P202.CutNullData.volume m = μ :=
    (measure_representation_exists m).unique (measure_representation_exists m).choose_spec.1
      ⟨hreg,hfin,hint⟩
  rw [hμ]
  let K := (P202.MetricData.tangentStructure S).fiberCoordinates
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun a : M => (Sobolev.chart a).source)
    (fun a => isOpen_extChartAt_source a)
    (fun x _ => mem_iUnion.mpr ⟨x, mem_extChartAt_source x⟩)
  suffices V.measure.μ.restrict (⋃ a ∈ t, (Sobolev.chart a).source) =
      μ.restrict (⋃ a ∈ t, (Sobolev.chart a).source) by
    simpa only [Set.eq_univ_of_univ_subset ht, Measure.restrict_univ] using this
  apply Measure.restrict_biUnion_finset_congr.mpr
  intro a _
  let d := Sobolev.chart a
  let c := euclideanInteriorChart (Atlas.chart M a)
  have hc : c ∈ S.smoothStructure.val := rechart_mem hto hfrom a
  have ho : MeasurableSet d.source := (isOpen_extChartAt_source a).measurableSet
  have htarg : MeasurableSet d.target := by
    unfold d Sobolev.chart
    rw [extChartAt_target]
    exact ((chartAt _ a).open_target.preimage M.model.continuous_symm).measurableSet.inter
      M.model.isClosed_range.measurableSet
  let inv := d.target.piecewise d.symm (fun _ => a)
  have hi : Measurable inv :=
    (continuousOn_extChartAt_symm a).measurable_piecewise continuousOn_const htarg
  ext1 s hs
  have hst := hs.inter ho
  let f : M → ℝ≥0∞ := (s ∩ d.source).indicator 1
  have hf : Measurable f := measurable_one.indicator hst
  have hsub : Function.support f ⊆ c.source := by
    rw [show c.source = d.source from chart_source_eq hm a]
    exact Set.support_indicator_subset.trans inter_subset_right
  have hh := (hchart K c hc).1 f hf hsub
  rw [← chart_eval _ a s hs, V.measure.formula, Measure.restrict_apply hs]
  change (volume.restrict d.target).withDensity
    (fun y => ENNReal.ofReal (Sobolev.rho V.density a (d.symm y))) (inv ⁻¹' s) =
      μ (s ∩ d.source)
  rw [withDensity_apply _ (hi hs), Measure.restrict_restrict (hi hs),
    ← lintegral_indicator ((hi hs).inter htarg), ← lintegral_indicator_one hst, hh]
  apply lintegral_congr
  intro y
  have hym : y ∈ modelSet M.dim .euclidean := mem_univ _
  let z : ModelSpace M.dim .euclidean := ⟨y,hym⟩
  unfold P202.VolumeData.chartLIntegrand
  rw [dite_eq_left hym]
  by_cases hy : y ∈ d.target
  · have hy' : z ∈ c.target := (target_iff hm a y).mpr hy
    have hxy : c.symm z = d.symm y := by
      apply c.injOn (c.map_target hy')
      · rw [show c.source = d.source from chart_source_eq hm a]
        exact d.map_target hy
      · rw [c.right_inv hy']
        exact Subtype.ext ((chart_val a _).trans (d.right_inv hy)).symm
    rw [dite_eq_left hy', metric_weight m V e hto hfrom he hp K a _ (c.map_target hy'), hxy]
    by_cases hys : d.symm y ∈ s
    · rw [indicator_of_mem (show y ∈ inv ⁻¹' s ∩ d.target from
        ⟨by simpa only [inv,mem_preimage,piecewise_eq_of_mem _ _ _ hy] using hys,hy⟩)]
      simp [f,hys,d.map_target hy]
    · have hn : y ∉ inv ⁻¹' s ∩ d.target := by
        simp [inv,hy,hys]
      rw [indicator_of_notMem hn]
      simp [f,hys]
  · have hy' : z ∉ c.target := mt (target_iff hm a y).mp hy
    rw [dite_eq_right hy', indicator_of_notMem (show y ∉ inv ⁻¹' s ∩ d.target from fun h => hy h.2)]

open P202.CurveData (PiecewiseC1Curve CoordinateC1On HasVelocityAt speed)
open P202.Geometry.PiecewiseCurves (speed_integrable velocity_eq)
open P202.Geometry.CompleteExponentialMinimizers
  P202.CompleteExponentialData P202.Geometry.GeodesicCriticalityCorners

variable (hm : Closed M) (m : P202.MetricData.RiemannianMetric S)
    (e : ∀ x, TangentSpace S x ≃ₗ[ℝ] TangentSpace M.presentation x)
    (hto : IsSmoothMap M.presentation S id) (hfrom : IsSmoothMap S M.presentation id)
    (he : ∀ x, IsDifferential S M.presentation id x (e x).toLinearMap)
    (hp : ∀ x v w, P202.MetricData.pairing m x v w =
      g.g x ((Atlas.tangentEquiv M x).symm (e x v)) ((Atlas.tangentEquiv M x).symm (e x w)))

include hm e hto hfrom he hp in
private theorem length_transport {a b : ℝ} (q : PiecewiseC1Curve S a b)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 q.toFun Geometry.unitInterval)
    (hi : Ioo a b ⊆ Ioo 0 1) :
    ENNReal.ofReal (P202.CurveData.length m q) =
      ∫⁻ t in Ioo a b, ENNReal.ofReal (Real.sqrt (g.g (q t)
        (Geometry.velocity q.toFun Geometry.unitInterval t) (Geometry.velocity q.toFun Geometry.unitInterval t))) := by
  unfold P202.CurveData.length
  rw [intervalIntegral.integral_of_le q.ordered,
    ofReal_integral_eq_lintegral_ofReal (speed_integrable m q).1
      (Eventually.of_forall fun _ => Real.sqrt_nonneg _), ← restrict_Ioo_eq_restrict_Ioc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hn : Geometry.unitInterval ∈ 𝓝 t := Icc_mem_nhds (hi ht).1 (hi ht).2
  have hat := hc.contMDiffAt hn
  let v := Geometry.velocity q.toFun Geometry.unitInterval t
  let w := (e (q t)).symm (Atlas.tangentEquiv M (q t) v)
  have hx : q t ∈ (euclideanInteriorChart (Atlas.chart M (q t))).source := by
    rw [chart_source_eq hm]
    exact mem_extChartAt_source _
  have hv : HasVelocityAt S q.toFun t w := by
    refine ⟨hat.continuousAt, _, rechart_mem hto hfrom (q t), hx, ?_⟩
    rw [← transport_coordinates e hto hfrom he]
    simp only [w,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply]
    have hmd := mdifferentiableAt_extChartAt (I := M.model) (x := q t)
      (mem_chart_source _ (q t))
    have hd := hat.mdifferentiableAt one_ne_zero
    rw [show (fun s => (euclideanInteriorChart (Atlas.chart M (q t)) (q s)).val) =
      (extChartAt M.model (q t)) ∘ q.toFun from funext fun s => chart_val _ _]
    unfold components v Geometry.velocity
    erw [mfderivWithin_of_mem_nhds hn, ← mfderiv_comp_apply t hmd hd (1 : ℝ), mfderiv_eq_fderiv]
    exact (mdifferentiableAt_iff_differentiableAt.mp (hmd.comp t hd)).hasFDerivAt.hasDerivAt
  unfold P202.CurveData.speed P202.MetricData.tangentNorm
  rw [velocity_eq hv,hp]
  simp only [w,LinearEquiv.apply_symm_apply,LinearEquiv.symm_apply_apply,v]

include hm e hto hfrom he hp in
private theorem lengthDistance_le_native [ConnectedSpace M] (x y : M) :
    ENNReal.ofReal (lengthDistance m x y) ≤ distance g x y := by
  refine le_iInf fun γ => le_iInf fun hc => le_iInf fun hx => le_iInf fun hy => ?_
  subst x y
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : Tendsto (fun t : ℝ => 1-t) (𝓝[>] 0) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ht
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1/2 :=
    Eventually.and self_mem_nhdsWithin (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)))
  have ha := (hc.continuousOn 0 (left_mem_Icc.mpr zero_le_one)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht
      (hev.mono fun t h => ⟨h.1.le,by linarith [h.2]⟩))
  have hb := (hc.continuousOn 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
      (hev.mono fun t h => ⟨by linarith [h.2],by linarith [h.1]⟩))
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((lengthDistance_continuous m).continuousAt.tendsto.comp (ha.prodMk_nhds hb)))
  filter_upwards [hev] with a h
  have hab : a ≤ 1-a := by linarith [h.2]
  have hi : Icc a (1-a) ⊆ Ioo 0 1 :=
    Icc_subset_Ioo h.1 (by linarith [h.1])
  let q : PiecewiseC1Curve S a (1-a) :=
    { ordered := hab
      toFun := γ
      continuousOn := hc.continuousOn.mono (hi.trans Ioo_subset_Icc_self)
      pieces := 1
      node := ![a,1-a]
      monotone_node := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hab | exact absurd hij (by decide)
      first_node := rfl
      last_node := rfl
      regular := by
        intro i
        fin_cases i
        change CoordinateC1On S γ (Icc a (1-a))
        intro t ht'
        have hat := hc.contMDiffAt (Icc_mem_nhds (hi ht').1 (hi ht').2)
        refine ⟨_,rechart_mem hto hfrom (γ t),?_,extChartAt M.model (γ t) ∘ γ,
          contMDiffAt_iff_contDiffAt.mp (contMDiffAt_iff_target.mp hat).2,
          (chart_val _ _).symm,Eventually.of_forall fun s => chart_val _ _⟩
        rw [chart_source_eq hm]
        exact mem_extChartAt_source _ }
  refine (ENNReal.ofReal_le_ofReal (lengthDistance_le_length m q)).trans ?_
  rw [length_transport hm m e hto hfrom he hp q hc (Ioo_subset_Icc_self.trans hi)]
  exact lintegral_mono' (Measure.restrict_mono (Ioo_subset_Icc_self.trans (hi.trans Ioo_subset_Icc_self)) le_rfl) le_rfl

include hfrom in
private theorem native_smooth {γ : ℝ → M}
    (hs : P202.CriticalityData.SmoothCurveOn S γ Geometry.unitInterval) :
    ContMDiffOn 𝓘(ℝ, ℝ) M.model 1 γ Geometry.unitInterval := by
  intro t ht
  rw [contMDiffWithinAt_iff_target,contMDiffWithinAt_iff_contDiffWithinAt]
  refine ⟨hs.1 t ht,?_⟩
  obtain ⟨c,hc,htc,x,hx,hxt,hxe⟩ := hs.2 t ht
  obtain ⟨U,hU,hu,H,hH,hrep⟩ := (hfrom (γ t)).2 c hc (Atlas.chart M (γ t))
    (M.compatible (chart_mem_atlas _ _)) htc (mem_chart_source _ _)
  have hd := (hH.contDiffAt (hU.mem_nhds (show x t ∈ U by rw [hxt]; exact hu))).comp t hx
  have hEq : extChartAt M.model (γ t) ∘ γ =ᶠ[𝓝[Geometry.unitInterval] t] H ∘ x := by
    filter_upwards [hxe,hrep.comp_tendsto (hs.1 t ht)] with r hr hr'
    simp only [Function.comp_apply,Support.AtlasComparison.extValue,← hr]
    exact hr'.symm
  exact (hd.of_le (by simp : 1 ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).contDiffWithinAt.congr_of_eventuallyEq
    hEq (hEq.eq_of_nhdsWithin ht)

include hm e hto hfrom he hp in
private theorem distance_transport [ConnectedSpace M]
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita m C)
    (F : SmoothManifolds.MaximalFlowData.CurveFamily (P202.GeodesicData.Phase S))
    (hF : P202.GeodesicData.IsMaximalFamily S C F) (x y : M) :
    distance g x y = ENNReal.ofReal (lengthDistance m x y) := by
  refine le_antisymm ?_ (lengthDistance_le_native hm m e hto hfrom he hp x y)
  have h := Support.Geodesics.complete S m C hC
  have hc := h.1 hm.1
  obtain ⟨v,q,h0,h1,_,heq,_,_,_,hl,_⟩ := (h.2 hc).2 F hF x y
  have hf := (P202.Geometry.HopfRinow.hopf_rinow S m C hC).1.mp hc
  have hs := maximal_position_smoothCurveOn C F hF ⟨x,v⟩ (J := Icc 0 1)
    (by rw [hf _ _ _ (hF ⟨x,v⟩)]; exact subset_univ _)
  have hq := native_smooth hfrom (smoothCurveOn_congr hs heq)
  refine (iInf_le_of_le q.toFun (iInf_le_of_le hq (iInf_le_of_le h0 (iInf_le_of_le h1 ?_))))
  rw [← hl, length_transport hm m e hto hfrom he hp q hq (Subset.rfl),
    restrict_Ioo_eq_restrict_Icc]
  exact le_rfl

end Presentation

theorem comparisonTransport : ComparisonTransport := by
  intro M hm hconn g V
  obtain ⟨S,m,C,R,F,e,hto,hfrom,he,hp,hC,hR,hF⟩ := Support.Geodesics.boundaryless M g hm.2
  refine ⟨S,m,C,R,hC,hR,?_,?_⟩
  · obtain ⟨T,hT,_⟩ := Transport.canonical_representative g
    intro x w
    refine ⟨(Atlas.tangentEquiv M x).symm (e x w), hp x w w, ?_⟩
    rw [← Transport.ricci_eq g (Transport.metric g) (Transport.connection g)
      (Transport.pairing_eq g) (Transport.isLeviCivita g) T hT, LinearEquiv.apply_symm_apply]
    apply ricci_natural m _ C _ R T hC (Transport.isLeviCivita g) hR hT e hto hfrom he
    intro p u v
    rw [hp, ← Transport.pairing_eq g, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  · intro x r hr
    constructor
    · ext y
      change distance g x y < ENNReal.ofReal r ↔ lengthDistance m x y < r
      rw [distance_transport hm m e hto hfrom he hp C hC F hF, ENNReal.ofReal_lt_ofReal_iff hr]
    · rw [volume_transport hm m V e hto hfrom he hp]
      rfl

theorem comparison : Comparison := comparison_of_transport comparisonTransport


theorem finite_measure (hm : Closed M) (V : Volume g) : IsFiniteMeasure V.measure.μ := by
  have := hm.1
  obtain ⟨S,m,_,_,_,e,hto,hfrom,he,hp,_⟩ := Support.Geodesics.boundaryless M g hm.2
  rw [volume_transport hm m V e hto hfrom he hp]
  exact ⟨(P202.Geometry.RiemannianVolume.measure_representation_exists m).choose_spec.1.2.1
    univ isCompact_univ⟩

private theorem fisher_density (g : RiemannianMetric M) {u : M → ℝ}
    (hu : ScalarOn M univ u) (τ : ℝ) (x : M) (hx : 0 < u x) :
    gradSq g (potential τ u) x * u x = gradSq g u x / u x := by
  let φ := fun t : ℝ => -Real.log t - (M.dim : ℝ)/2 * Real.log (4 * Real.pi * τ)
  have hd : HasDerivAt φ (-(u x)⁻¹) (u x) :=
    (Real.hasDerivAt_log hx.ne').neg.sub_const _
  change g.g x (Geometry.gradient g (φ ∘ u) x) (Geometry.gradient g (φ ∘ u) x) * _ = _
  rw [gradient_clip hu x hd]
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,gradSq]
  field_simp

/-- Integrating the square inequality gives a bound by Fisher information
with the same fixed-metric constants as in the density Sobolev estimate. -/
theorem moment_of_sobolev : MomentEstimate := by
  intro M hm hc g V τ _
  have := hm.1
  have hfin := finite_measure hm V
  obtain ⟨δ,C,hd,hC,h⟩ := densitySobolev M hm hc g V hfin
  refine ⟨δ,C,hd,hC,?_⟩
  intro u hu
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f V.measure.μ := by
    rw [← integrableOn_univ]
    exact hf.continuousOn.integrableOn_compact isCompact_univ
  have huc := continuousOn_univ.mp hu.1.continuousOn
  have hgc := continuousOn_univ.mp (LocalEstimate.gradSq_smooth g hu.1).continuousOn
  have hv := hi hgc.sqrt
  have hf : Integrable (fun x => gradSq g (potential τ u) x * u x) V.measure.μ := by
    simp_rw [fun x => fisher_density g hu.1 τ x (hu.2.1 x)]
    exact hi (hgc.div huc fun x => (hu.2.1 x).ne')
  refine ⟨hi (huc.mul (huc.rpow_const fun x => Or.inl (hu.2.1 x).ne')),hf,
    (h u hu).trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hC.le)⟩
  let t := ∫ x, Real.sqrt (gradSq g u x) ∂V.measure.μ
  have hpt (x : M) : 2*t * Real.sqrt (gradSq g u x) - t^2 * u x ≤
      gradSq g (potential τ u) x * u x := by
    rw [fisher_density g hu.1 τ x (hu.2.1 x), le_div_iff₀ (hu.2.1 x)]
    nlinarith only [sq_nonneg (t * u x - Real.sqrt (gradSq g u x)),
      Real.sq_sqrt (show 0 ≤ gradSq g u x from Smoothing.pos g x _)]
  have hl := integral_mono ((hv.const_mul (2*t)).sub ((hi huc).const_mul (t^2))) hf hpt
  simp only [Pi.sub_apply] at hl
  rw [integral_sub (hv.const_mul (2*t)) ((hi huc).const_mul (t^2)),
    integral_const_mul,integral_const_mul,hu.2.2] at hl
  convert hl using 1
  unfold t
  ring

/-- The metric realizing the length distance also gives the continuous
distance function used in the smooth approximation of the cutoff. -/
theorem ballBumps : BallBumps := by
  intro n
  obtain ⟨B,hB,h⟩ := ballBumpsOfDistance n
  refine ⟨B,hB,?_⟩
  intro M hn hm hc g
  obtain ⟨S,m,C,_,F,e,hto,hfrom,he,hp,hC,_,hF⟩ :=
    Support.Geodesics.boundaryless M g hm.2
  exact h M hn hm hc g ⟨S,m,distance_transport hm m e hto hfrom he hp C hC F hF⟩

/-- The entropy bound holds at every center, uniformly in the metric
and the radius under the scale-invariant curvature bound. -/
theorem estimate : Specs.IndexGeometry.GEO12.VolumeLower.estimate :=
  estimate_of_smooth comparisonTransport (normalize_bumps ballBumps) moment_of_sobolev

theorem lower : Specs.IndexGeometry.GEO12.VolumeLower.lower :=
  lower_of_estimate estimate

end IndexGeometry.GEO12.VolumeLower
