import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.LengthFamily
import Mathlib.Analysis.Calculus.ParametricIntegral
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ParallelTransport
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.LengthTrace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped Topology Manifold
open Filter Set MeasureTheory
open IndexGeometry.GEO12 IndexGeometry.GEO12.Geometry IndexGeometry.GEO12.RicciFlow
open IndexGeometry.GEO12.ReducedLength IndexGeometry.GEO12.LengthTrace
namespace IndexGeometry.GEO12.Support.LengthTrace

def boundary (n : ℝ) (V R : ℝ → ℝ) (s : ℝ) :=
  s * Real.sqrt s * (V s - R s) + n * Real.sqrt s

theorem boundary_deriv {V R : ℝ → ℝ} {s K : ℝ} (n : ℝ) (hs : 0 < s)
    (hd : HasDerivAt (fun r => V r - R r) (K - V s / s) s) :
    HasDerivAt (boundary n V R)
      (s * Real.sqrt s * (K - 2 * R s / s + n / (2 * s ^ 2)) +
        Real.sqrt s * (R s + V s) / 2) s := by
  have hr := Real.hasDerivAt_sqrt hs.ne'
  have h := (((hasDerivAt_id' s).mul hr).mul hd).add (hr.const_mul n)
  convert h using 1 <;> try rfl
  simp only [Pi.mul_apply]
  have hp := Real.sqrt_pos.2 hs
  field_simp
  generalize hq : Real.sqrt s = q
  have e : q ^ 2 = s := hq ▸ Real.sq_sqrt hs.le
  rw [← e]
  ring

theorem integrate_trace {V R K : ℝ → ℝ} {τ : ℝ} (n : ℝ) (ht : 0 < τ)
    (hd : ∀ s ∈ Ioo 0 τ, HasDerivAt (fun r => V r - R r) (K s - V s / s) s)
    (hz : Tendsto (boundary n V R) (𝓝[>] 0) (𝓝 0))
    (he : ContinuousWithinAt (boundary n V R) (Iic τ) τ)
    (hi : IntegrableOn (fun s => s * Real.sqrt s *
      (K s - 2 * R s / s + n / (2 * s ^ 2))) (Icc 0 τ))
    (ha : IntegrableOn (fun s => Real.sqrt s * (R s + V s)) (Icc 0 τ)) :
    (∫ s in Icc 0 τ, s * Real.sqrt s * (K s - 2 * R s / s + n / (2 * s ^ 2))) =
      boundary n V R τ - (∫ s in Icc 0 τ, Real.sqrt s * (R s + V s)) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs => boundary_deriv n hs.1 (hd s hs))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).2 (hi.add (ha.div_const 2)))
    hz (he.mono Iio_subset_Iic_self)
  rw [intervalIntegral.integral_of_le ht.le, ← integral_Icc_eq_integral_Ioc,
    integral_add hi (ha.div_const 2), integral_div, sub_zero] at h
  exact eq_sub_of_add_eq h

theorem boundary_zero {V R : ℝ → ℝ} {τ C δ : ℝ} (n : ℝ)
    (ht : 0 < τ) (hδ : 0 < δ)
    (hn : ∀ s, 0 ≤ V s)
    (hb : ∀ s ∈ Ioc 0 τ, s ≤ δ → Real.sqrt (V s) ≤ C / Real.sqrt s)
    (hR : ContinuousWithinAt R (Icc 0 τ) 0) :
    Tendsto (boundary n V R) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hr : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hi.sqrt
  have hv : Tendsto (fun s => s * Real.sqrt s * V s) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun s => Real.sqrt s * C ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using hr.mul_const (C ^ 2)
    refine tendsto_const_nhds.squeeze' hu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_nonneg (mul_nonneg (le_of_lt hs) (Real.sqrt_nonneg _)) (hn s)
    filter_upwards [self_mem_nhdsWithin, hi.eventually (ge_mem_nhds ht),
      hi.eventually (ge_mem_nhds hδ)] with s hs hst hsd
    have hp : 0 < s := hs
    have e := (le_div_iff₀ (Real.sqrt_pos.2 hp)).mp (hb s ⟨hp,hst⟩ hsd)
    have q := pow_le_pow_left₀ (by positivity) e 2
    rw [mul_pow, Real.sq_sqrt (hn s), Real.sq_sqrt hp.le] at q
    exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left q (Real.sqrt_nonneg s))
  have hR' : Tendsto R (𝓝[>] 0) (𝓝 (R 0)) := by
    apply hR.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioc_mem_nhdsGT ht) Ioc_subset_Icc_self))
  unfold boundary
  simp only [mul_sub]
  simpa using (hv.sub ((hi.mul hr).mul hR')).add (hr.const_mul n)

private theorem normalize {τ D V R L n : ℝ} (ht : 0 < τ)
    (he : 2 * Real.sqrt τ * D =
      (τ * Real.sqrt τ * (V - R) + n * Real.sqrt τ - L / 2) / τ) :
    2 * D = V - R + (n - L / (2 * Real.sqrt τ)) / τ := by
  have hp := Real.sqrt_pos.2 ht
  field_simp at he ⊢
  linarith

variable {M : Manifold}

def evolutionTerm (h : RiemannianMetric M) (x : M) (X : Tangent M x) : ℝ :=
  laplacian h (scalar h) x + 2 * MetricVariation.pair h (ricci h) (ricci h) x -
    2 * ricci h x X X

/-- Reduction of the normalized endpoint identity to second variation and
the speed and scalar evolution along the minimizer. -/
theorem endpoint_of_trace {g : ℝ → RiemannianMetric M} {t₀ t : ℝ} {p x : M}
    {γ : ℝ → M} {f : M → ℝ}
    (ht : 0 < backwardTime t₀ t) (had : Admissible g t₀ p t x γ)
    (hm : action g t₀ t γ = leastAction g t₀ p t x)
    (hb : ActionMinimum.InitialBound g t₀ t γ)
    (hf : TraceFormula g t₀ t γ f) :
    let τ := backwardTime t₀ t
    let I := Icc 0 τ
    let V := fun s => speedSq (g (t₀ - s)) γ I s
    let R := fun s => scalar (g (t₀ - s)) (γ s)
    ContinuousWithinAt R I 0 →
    ContinuousWithinAt (fun s => V s - R s) (Iic τ) τ →
    IntegrableOn (fun s => Real.sqrt s * (R s + V s)) I →
    (∀ s ∈ Ioo 0 τ, HasDerivAt (fun r => V r - R r)
      (evolutionTerm (g (t₀ - s)) (γ s) (velocity γ I s) - V s / s) s) →
    2 * laplacian (g t) f x = speedSq (g t) γ I τ - scalar (g t) x +
      (M.dim - ordinary g t₀ p t x) / τ := by
  intro τ I V R hR hVR ha hd
  obtain ⟨C,δ,_,hδ,hb⟩ := hb
  have hn : ∀ s, 0 ≤ V s := by
    intro s
    change 0 ≤ (g (t₀ - s)).g (γ s) (velocity γ I s) (velocity γ I s)
    by_cases hv : velocity γ I s = 0
    · simp [hv]
    exact ((g (t₀ - s)).positive _ _ hv).le
  have hz := boundary_zero (M.dim : ℝ) ht hδ hn hb hR
  have he : ContinuousWithinAt (boundary M.dim V R) (Iic τ) τ :=
    ((continuousWithinAt_id.mul continuousWithinAt_id.sqrt).mul hVR).add
      (continuousWithinAt_const.mul continuousWithinAt_id.sqrt)
  obtain ⟨E,_,_,hi,eq⟩ := hf
  have h := integrate_trace (V := V) (R := R)
    (K := fun s => evolutionTerm (g (t₀ - s)) (γ s) (velocity γ I s))
    M.dim ht hd hz he hi ha
  change (∫ s in I, traceDensity (g (t₀ - s)) (γ s) (velocity γ I s) s) =
    boundary M.dim V R τ - action g t₀ t γ / 2 at h
  change 2 * Real.sqrt τ * laplacian (g t) f (γ τ) =
    (∫ s in I, traceDensity (g (t₀ - s)) (γ s) (velocity γ I s) s) / τ at eq
  rw [h, hm, had.2.1] at eq
  have out := normalize (D := laplacian (g t) f x) (V := V τ) (R := R τ)
    (n := M.dim) (L := leastAction g t₀ p t x) ht eq
  have et : t₀ - τ = t := sub_sub_cancel _ _
  have ex : γ τ = x := had.2.1
  unfold V R at out
  rw [et, ex] at out
  exact out

open MetricVariation

/-- Contract the connection term before pairing with the curve velocity.
The hypotheses are the divergence and trace identities for ḣ = 2 Ric
in the scaled frame, with a common squared scale a. -/
theorem connection_sum (h : RiemannianMetric M) (x : M)
    (Y : Fin M.dim → Tangent M x) (a : ℝ)
    (div : ∀ w, (∑ i, cov h (fun z u v => 2 * ricci h z u v) x (Y i) (Y i) w) =
      a * d (scalar h) x w)
    (tr : ∀ w, (∑ i, cov h (fun z u v => 2 * ricci h z u v) x w (Y i) (Y i)) =
      2 * a * d (scalar h) x w) :
    (∑ i, symbolRate h (fun z u v => 2 * ricci h z u v) x (Y i) (Y i)) = 0 := by
  let B := cov h (fun z u v => 2 * ricci h z u v) x
  let F := fun i w => (B (Y i) (Y i) w + B (Y i) (Y i) w - B w (Y i) (Y i)) / 2
  have zero (w : Tangent M x) : ∑ i, F i w = 0 := by
    simp only [F, B, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      div, tr]
    ring
  change (∑ i, sharp h x (F i)) = 0
  unfold sharp
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [← Finset.sum_smul, ← Finset.mul_sum, zero, mul_zero, zero_smul]

/-- Trace the square of the transported derivative D = Y/(2s) − Ric♯Y. -/
theorem derivative_square (h : RiemannianMetric M) (x : M)
    (Y : Fin M.dim → Tangent M x) (s a : ℝ)
    (hn : ∀ i, h.g x (Y i) (Y i) = a)
    (hc : (∑ i, h.g x (Y i) (sharp h x (ricci h x (Y i)))) = a * scalar h x)
    (hq : (∑ i, h.g x (sharp h x (ricci h x (Y i))) (sharp h x (ricci h x (Y i)))) =
      a * pair h (ricci h) (ricci h) x) :
    (∑ i, let D := (2 * s)⁻¹ • Y i - sharp h x (ricci h x (Y i))
          2 * h.g x D D) =
      a * (2 * pair h (ricci h) (ricci h) x - 2 * scalar h x / s + M.dim / (2 * s ^ 2)) := by
  have sym (i : Fin M.dim) := h.symm x (sharp h x (ricci h x (Y i))) (Y i)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    hn, sym, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc, hq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem index_trace (h : RiemannianMetric M) (x : M) (X : Tangent M x)
    (E : Frame M x) (s τ : ℝ) :
    let Y := fun i => Real.sqrt (s / τ) • E i
    let a := s / τ
    (∀ i, h.g x (Y i) (Y i) = a) →
    (∑ i, h.g x (Y i) (sharp h x (ricci h x (Y i)))) = a * scalar h x →
    (∑ i, h.g x (sharp h x (ricci h x (Y i))) (sharp h x (ricci h x (Y i)))) =
      a * pair h (ricci h) (ricci h) x →
    (∀ w, (∑ i, cov h (fun z u v => 2 * ricci h z u v) x (Y i) (Y i) w) =
      a * d (scalar h) x w) →
    (∀ w, (∑ i, cov h (fun z u v => 2 * ricci h z u v) x w (Y i) (Y i)) =
      2 * a * d (scalar h) x w) →
    (∑ i, hess h (scalar h) x (Y i) (Y i)) = a * laplacian h (scalar h) x →
    (∑ i, rm h x (Y i) X X (Y i)) = a * ricci h x X X →
    Real.sqrt s * (∑ i, indexDensity h x X (E i) s τ) = traceDensity h x X s / τ := by
  intro Y a hn hc hq hd ht hh hr
  have hs := derivative_square h x Y s a hn hc hq
  have hz := connection_sum h x Y a hd ht
  let D := fun i => (2 * s)⁻¹ • Y i - sharp h x (ricci h x (Y i))
  let Z := fun i => symbolRate h (fun z u v => 2 * ricci h z u v) x (Y i) (Y i)
  have hp : (∑ i, 2 * h.g x (Z i) X) = 0 := by
    simp_rw [h.symm x (Z _) X]
    rw [← Finset.mul_sum, ← map_sum, show ∑ i, Z i = 0 from hz, map_zero, mul_zero]
  change Real.sqrt s * (∑ i, (hess h (scalar h) x (Y i) (Y i) + 2 * h.g x (D i) (D i)
    - 2 * rm h x (Y i) X X (Y i) - 2 * h.g x (Z i) X)) = _
  change (∑ i, 2 * h.g x (D i) (D i)) = _ at hs
  rw [Finset.sum_sub_distrib, hp, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    hh, hs, ← Finset.mul_sum, hr]
  unfold traceDensity a
  ring

/-- The zero endpoint is irrelevant for the density identity. Integrability
of the individual second variations suffices for integrability of the trace. -/
theorem sum_variations {n : ℕ} {τ L : ℝ} (ht : 0 < τ)
    (A : ℝ → ℝ) (B : Fin n → ℝ → ℝ) (H : Fin n → ℝ)
    (hB : ∀ i, IntegrableOn (B i) (Icc 0 τ))
    (hv : ∀ i, 2 * Real.sqrt τ * H i = ∫ s in Icc 0 τ, B i s)
    (hs : ∀ s ∈ Ioc 0 τ, (∑ i, B i s) = A s / τ)
    (hl : ∑ i, H i = L) :
    IntegrableOn A (Icc 0 τ) ∧
    2 * Real.sqrt τ * L = (∫ s in Icc 0 τ, A s) / τ := by
  have e : (fun s => ∑ i, B i s) =ᵐ[volume.restrict (Icc 0 τ)] fun s => A s / τ := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall hs)
  constructor
  · have hi : IntegrableOn (fun s => ∑ i, B i s) (Icc 0 τ) :=
      integrable_finsetSum _ fun i _ => hB i
    have hj := (hi.integrable.congr e).mul_const τ
    simpa only [IntegrableOn, div_mul_cancel₀ _ ht.ne'] using hj
  rw [← hl, Finset.mul_sum]
  simp_rw [hv]
  rw [← integral_finsetSum _ (fun i _ => (hB i).integrable), integral_congr_ae e, integral_div]

theorem scaled_norm (h : RiemannianMetric M) (x : M) {E : Frame M x}
    (he : orthonormal h x E) {s τ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ τ) (i : Fin M.dim) :
    h.g x (Real.sqrt (s / τ) • E i) (Real.sqrt (s / τ) • E i) = s / τ := by
  have e : h.g x (E i) (E i) = 1 := by
    have hdiag := congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i i) he
    simpa [gram] using hdiag
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, e, mul_one]
  exact Real.mul_self_sqrt (div_nonneg hs ht)

/-- Combine metric compatibility along γ with the minimizing acceleration
and the backward scalar evolution. -/
theorem evolution_deriv {V R : ℝ → ℝ} {s : ℝ}
    (h : RiemannianMetric M) (x : M) (X : Tangent M x)
    (hV : V s = h.g x X X)
    (hgrad : h.g x X (gradient h (scalar h) x) = d (scalar h) x X)
    (hric : h.g x X (sharp h x (ricci h x X)) = ricci h x X X)
    (hv : HasDerivAt V (2 * ricci h x X X + 2 * h.g x X
      ((1/2 : ℝ) • gradient h (scalar h) x - (2 : ℝ) • sharp h x (ricci h x X) -
        (2 * s)⁻¹ • X)) s)
    (hr : HasDerivAt R (d (scalar h) x X - (laplacian h (scalar h) x +
      2 * pair h (ricci h) (ricci h) x)) s) :
    HasDerivAt (fun r => V r - R r) (evolutionTerm h x X - V s / s) s := by
  convert hv.sub hr using 1
  simp only [map_sub, map_smul, smul_eq_mul, hgrad, hric, hV, evolutionTerm,
    div_eq_mul_inv, mul_inv_rev]
  ring

theorem orthonormal_coord (h : RiemannianMetric M) (x : M) {E : Frame M x}
    (he : orthonormal h x E) (i : Fin M.dim) (v : Tangent M x) :
    h.g x (E i) v = E.coord i v := by
  have e : h.g x (E i) = E.coord i := by
    apply E.ext
    intro j
    have a := congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i j) he
    simpa [gram, Matrix.one_apply, Module.Basis.coord_apply, Finsupp.single_apply,
      eq_comm] using a
  rw [e]

/-- Only the inverse metric on the covectors of the frame is needed. -/
theorem orthonormal_trace (h : RiemannianMetric M) (x : M) {E : Frame M x}
    (he : orthonormal h x E)
    (hi : ∀ v, sharp h x (h.g x v) = v)
    (B : Tangent M x →ₗ[ℝ] Cotangent M x) :
    (∑ i, B (E i) (E i)) = traceMetric h x (fun u v => B u v) := by
  have expand (v w : Tangent M x) :
      B v w = ∑ i, h.g x (E i) w * B v (E i) := by
    conv_lhs => rw [← E.sum_repr w]
    simp only [map_sum, map_smul, smul_eq_mul,
      orthonormal_coord h x he, Module.Basis.coord_apply]
  have dual (i : Fin M.dim) : B (E i) (E i) =
      B (sharp h x (h.g x (E i))) (E i) := by rw [hi]
  conv_lhs =>
    arg 2
    ext i
    rw [dual]
  unfold traceMetric sharp
  simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  -- The inverse Gram matrix contracts the second slot of B here.
  rw [expand (basis x j) (basis x k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem scaled_trace (h : RiemannianMetric M) (x : M) {E : Frame M x}
    (he : orthonormal h x E) (hi : ∀ v, sharp h x (h.g x v) = v)
    (B : Tangent M x →ₗ[ℝ] Cotangent M x) {a : ℝ} (ha : 0 ≤ a) :
    (∑ i, B (Real.sqrt a • E i) (Real.sqrt a • E i)) =
      a * traceMetric h x (fun u v => B u v) := by
  rw [← orthonormal_trace h x he hi B, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt ha]

open TensorCalculus Transport.Native

theorem raise_metric (h : RiemannianMetric M) (x : M) (v : Tangent M x) :
    sharp h x (h.g x v) = v := by
  apply metric_ext h
  intro i
  rw [metricDual M, h.symm x v]

theorem gradient_diff (h : RiemannianMetric M) {x : M} {U : Set M} {f : M → ℝ}
    (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M U f) :
    DiffField x (gradient h f) := by
  apply diff_of_smooth ho hx
  apply smooth_of_metric h ho
  intro V hv hs Z hz
  apply (directional_smooth hv (hf.mono hs) hz).congr
  exact fun y _ => metricDual M h y (mfderiv M.model 𝓘(ℝ, ℝ) f y).toLinearMap (Z y)

theorem hess_trace (h : RiemannianMetric M) {x : M} {E : Frame M x}
    (he : orthonormal h x E) {U : Set M} {f : M → ℝ}
    (ho : IsOpen U) (hx : x ∈ U) (hf : ScalarOn M U f) :
    (∑ i, hess h f x (E i) (E i)) = laplacian h f x :=
  orthonormal_trace h x he (raise_metric h x)
    ((h.g x).comp (leviLinear h (gradient_diff h ho hx hf)))

theorem ricci_square (h : RiemannianMetric M) (x : M) (u v : Tangent M x) :
    h.g x (sharp h x (ricci h x u)) (sharp h x (ricci h x v)) =
      traceMetric h x (fun z w => ricci h x u z * ricci h x v w) := by
  change h.g x (raiseEnd h (ricciForm h) x u) (sharp h x (ricci h x v)) = _
  rw [raise_pair]
  simp only [sharp, map_sum, map_smul, smul_eq_mul, traceMetric]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change (_ * _) * ricci h x u (basis x i) = _
  ring

/-- The linear map in the derivative direction and last argument of ∇Ric. -/
theorem cov_slice (h : RiemannianMetric M) (x : M) (v : Tangent M x) :
    ∃ B : Tangent M x →ₗ[ℝ] Cotangent M x, ∀ p w,
      cov h (ricci h) x p v w = B p w := by
  let A := raiseEnd h (ricciForm h)
  have hv : DiffField x (fun y => A y (Geometry.extend x v y)) :=
    diff_of_smooth (isOpen_extChartAt_source x) (mem_extChartAt_source x)
      (raise_smooth h (ricciForm h) (isOpen_extChartAt_source x)
        (ricciForm_smooth h) (extend_smooth x v))
  refine ⟨(h.g x).comp (leviLinear h hv - (A x).comp (leviLinear h (diff_extend v))), ?_⟩
  exact fun p w => bilinearD_end h (ricciForm h) isOpen_univ (mem_univ x)
    (ricciForm_smooth h) p v w

theorem cov_trace_slice (h : RiemannianMetric M) (x : M) (w : Tangent M x) :
    ∃ B : Tangent M x →ₗ[ℝ] Cotangent M x, ∀ u v,
      cov h (ricci h) x w u v = B u v := by
  choose B hb using cov_slice h x
  let F := cov h (ricci h) x w
  have e (u v) : F u v = B u w v := hb u w v
  have e' (u v) : F u v = B v w u := (ricciD_symm h w u v).trans (hb v w u)
  refine ⟨LinearMap.mk₂ ℝ F ?_ ?_ ?_ ?_, fun _ _ => rfl⟩
  · intros; simp only [e', map_add]
  · intros; simp only [e', map_smul]
  · intros; simp only [e, map_add]
  · intros; simp only [e, map_smul]

theorem scaled_cov_traces (h : RiemannianMetric M) (x : M) {E : Frame M x}
    (he : orthonormal h x E) {a : ℝ} (ha : 0 ≤ a) (w : Tangent M x) :
    let Y := fun i => Real.sqrt a • E i
    let H : Two M := fun z u v => 2 * ricci h z u v
    (∑ i, cov h H x (Y i) (Y i) w) = a * d (scalar h) x w ∧
    (∑ i, cov h H x w (Y i) (Y i)) = 2 * a * d (scalar h) x w := by
  intro Y H
  obtain ⟨B,hB⟩ := cov_slice h x w
  obtain ⟨C,hC⟩ := cov_trace_slice h x w
  have e (u v) : cov h (ricci h) x u v w = B u v :=
    (ricciD_symm h u v w).trans (hB u v)
  have db : traceMetric h x (fun u v => B u v) = 1 / 2 * d (scalar h) x w := by
    simp_rw [← e]
    exact contractedBianchi M h x w
  have dc : traceMetric h x (fun u v => C u v) = d (scalar h) x w := by
    simp_rw [← hC]
    exact (contraction_derivative h (ricciForm h) isOpen_univ (mem_univ x)
      (ricciForm_smooth h) w).symm
  constructor
  · simp only [H, Y, cov_scale, e, ← Finset.mul_sum,
      scaled_trace h x he (raise_metric h x) B ha, db]
    ring
  · simp only [H, Y, cov_scale, hC, ← Finset.mul_sum,
      scaled_trace h x he (raise_metric h x) C ha, dc]
    ring

theorem scaled_ricci_square (h : RiemannianMetric M) (x : M) {E : Frame M x}
    (he : orthonormal h x E) {a : ℝ} (ha : 0 ≤ a) :
    let Y := fun i => Real.sqrt a • E i
    (∑ i, h.g x (sharp h x (ricci h x (Y i))) (sharp h x (ricci h x (Y i)))) =
      a * pair h (ricci h) (ricci h) x := by
  let L := raiseEnd h (ricciForm h) x
  let B : Tangent M x →ₗ[ℝ] Cotangent M x :=
    LinearMap.mk₂ ℝ (fun u v => h.g x (L u) (L v))
      (by intros; simp) (by intros; simp) (by intros; simp) (by intros; simp)
  have e : (fun u v => B u v) = fun u v =>
      traceMetric h x (fun z w => ricci h x u z * ricci h x v w) := by
    funext u v
    exact ricci_square h x u v
  have z := scaled_trace h x he (raise_metric h x) B ha
  rw [e] at z
  exact z

/-- Pointwise trace of the complete time-dependent second variation. -/
theorem orthonormal_index_trace (h : RiemannianMetric M) (x : M)
    (X : Tangent M x) {E : Frame M x} (he : orthonormal h x E)
    {s τ : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ τ) :
    Real.sqrt s * (∑ i, indexDensity h x X (E i) s τ) = traceDensity h x X s / τ := by
  have ha := div_nonneg hs ht
  refine index_trace h x X E s τ (scaled_norm h x he hs ht) ?_
    (scaled_ricci_square h x he ha) (fun w => (scaled_cov_traces h x he ha w).1)
    (fun w => (scaled_cov_traces h x he ha w).2) ?_ ?_
  · have e (u : Tangent M x) : h.g x u (sharp h x (ricci h x u)) = ricci h x u u :=
      metricDual M h x (ricciForm h x u) u
    simp_rw [e]
    exact scaled_trace h x he (raise_metric h x) (ricciForm h x) ha
  · have hf : ScalarOn M univ (scalar h) :=
      contraction_smooth h (ricciForm h) isOpen_univ (ricciForm_smooth h)
    exact scaled_trace h x he (raise_metric h x)
      ((h.g x).comp (leviLinear h (gradient_diff h isOpen_univ (mem_univ x) hf))) ha
  · have z := scaled_trace h x he (raise_metric h x)
      (curvatureSlice h (Geometry.extend x X) (Geometry.extend x X) x) ha
    change (∑ i, rm h x (Real.sqrt (s/τ) • E i) (Geometry.extend x X x)
      (Geometry.extend x X x) (Real.sqrt (s/τ) • E i)) =
      _ * ricci h x (Geometry.extend x X x) (Geometry.extend x X x) at z
    simpa only [extend_self] using z

theorem trace_of_variations {g : ℝ → RiemannianMetric M} {t₀ t : ℝ} {γ : ℝ → M}
    {U : Set M} {f : M → ℝ} (ho : IsOpen U) (hx : γ (backwardTime t₀ t) ∈ U)
    (hf : ScalarOn M U f) (ht : 0 < backwardTime t₀ t)
    (E : ∀ s, Frame M (γ s)) :
    let τ := backwardTime t₀ t
    let I := Icc 0 τ
    let X := velocity γ I
    let h := fun s => g (t₀ - s)
    (∀ s ∈ Ioc 0 τ, orthonormal (h s) (γ s) (E s)) →
    (∀ s ∈ Ioc 0 τ, ∀ i, HasDerivWithinAt (fun r => components (γ s) (γ r) (E r i))
      (components (γ s) (γ s) (-sharp (h s) (γ s) (ricci (h s) (γ s) (E s i)) -
        leviCivita (h s) (Geometry.extend (γ s) (E s i)) (γ s) (X s))) I s) →
    (∀ i, let B := fun s => Real.sqrt s * indexDensity (h s) (γ s) (X s) (E s i) s τ
          IntegrableOn B I ∧
          2 * Real.sqrt τ * hess (g t) f (γ τ) (E τ i) (E τ i) = ∫ s in I, B s) →
    TraceFormula g t₀ t γ f := by
  intro τ I X h he hd hv
  have hp (s) (hs : s ∈ Ioc 0 τ) :=
    orthonormal_index_trace (h s) (γ s) (X s) (he s hs) hs.1.le ht.le
  refine ⟨E, fun s hs => ⟨he s hs, hd s hs, hp s hs⟩, hv, ?_⟩
  have he' : orthonormal (g t) (γ τ) (E τ) := by
    have et : t₀ - τ = t := sub_sub_cancel _ _
    simpa only [h, et] using he τ ⟨ht,le_rfl⟩
  exact sum_variations ht (fun s => traceDensity (h s) (γ s) (X s) s)
    (fun i s => Real.sqrt s * indexDensity (h s) (γ s) (X s) (E s i) s τ)
    (fun i => hess (g t) f (γ τ) (E τ i) (E τ i))
    (fun i => (hv i).1) (fun i => (hv i).2)
    (fun s hs => by rw [← Finset.mul_sum]; exact hp s hs) (hess_trace _ he' ho hx hf)

open ActionMinimum
open scoped ContDiff
variable {g : ℝ → RiemannianMetric M} {γ : ℝ → M} {T t₀ t : ℝ} {p x : M}

theorem sqrt_curve_cont (hc : SmoothRoot t₀ t γ) :
    ContinuousOn γ (Icc 0 (backwardTime t₀ t)) := by
  have hm : MapsTo Real.sqrt (Icc 0 (backwardTime t₀ t))
      (Icc 0 (Real.sqrt (backwardTime t₀ t))) :=
    fun _ hs => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hs.2⟩
  exact (hc.continuousOn.comp Real.continuous_sqrt.continuousOn hm).congr
    (fun s hs => congrArg γ (Real.sq_sqrt hs.1).symm)

theorem sqrt_curve_diff (hc : SmoothRoot t₀ t γ) {s : ℝ} (hs : s ∈ Ioo 0 (backwardTime t₀ t)) :
    MDifferentiableAt 𝓘(ℝ, ℝ) M.model γ s := by
  have h₁ := Real.sqrt_pos.2 hs.1
  have h₂ := Real.sqrt_lt_sqrt hs.1.le hs.2
  have h := (hc.contMDiffAt (Icc_mem_nhds h₁ h₂)).mdifferentiableAt (by simp)
  apply (h.comp s (Real.hasDerivAt_sqrt hs.1.ne').differentiableAt.mdifferentiableAt).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs.1] with r hr
  exact congrArg γ (Real.sq_sqrt (le_of_lt hr)).symm

theorem slab_time (hd : RegularDomain T t₀ p t x) :
    MapsTo (fun s => t₀ - s) (Icc 0 (backwardTime t₀ t)) (Ico 0 T) :=
  fun _ hs => ⟨hd.1.trans (le_sub_comm.mpr hs.2), (sub_le_self _ hs.1).trans_lt hd.2.2.1⟩

theorem backward_cont (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) (F : ℝ → M → ℝ)
    (hf : ContinuousOn (fun z : ℝ × M => F z.1 z.2) (Ico 0 T ×ˢ univ)) :
    ContinuousOn (fun s => F (t₀ - s) (γ s)) (Icc 0 (backwardTime t₀ t)) := by
  have hu : Continuous (fun s : ℝ => t₀ - s) := by fun_prop
  have H := hf.comp (hu.continuousOn.prodMk (sqrt_curve_cont hc))
    (fun s hs => ⟨slab_time hd hs, mem_univ _⟩)
  exact H

theorem scalar_cont (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) :
    ContinuousOn (fun s => scalar (g (t₀ - s)) (γ s)) (Icc 0 (backwardTime t₀ t)) := by
  have hn : (Ico 0 T).Nontrivial :=
    ⟨t, ⟨hd.1,hd.2.1.trans hd.2.2.1⟩, t₀, ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩,hd.2.1.ne⟩
  exact backward_cont hd hc (fun u => scalar (g u))
    (scalar_smooth hg (convex_Ico _ _) hn).continuousOn

theorem speed_regular (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) :
    let τ := backwardTime t₀ t
    let V := fun s => speedSq (g (t₀ - s)) γ (Icc 0 τ) s
    ContinuousWithinAt V (Iic τ) τ ∧ IntegrableOn (fun s => Real.sqrt s * V s) (Icc 0 τ) := by
  intro τ V
  have ht : 0 < τ := sub_pos.mpr hd.2.1
  let b := Real.sqrt τ
  let J := Icc 0 b
  let W := fun r => speedSq (g (t₀ - r ^ 2)) (fun q : ℝ => γ (q ^ 2)) J r
  have hw : ContinuousOn W J := by
    apply continuous_speedSq hg.1 (by fun_prop) _ hc (uniqueDiffOn_Icc (Real.sqrt_pos.2 ht))
    intro r hr
    exact slab_time hd (show r^2 ∈ Icc 0 τ from
      ⟨sq_nonneg _, (pow_le_pow_left₀ hr.1 hr.2 2).trans_eq (Real.sq_sqrt ht.le)⟩)
  have eq (r) (hr : r ∈ Ioc 0 b) : W r = (2*r)^2 * V (r^2) := speedSq_square γ _ ht hr
  constructor
  · have hq : ContinuousOn (fun s => W (Real.sqrt s) / (2 * Real.sqrt s)^2) (Ioc 0 τ) :=
      (hw.comp Real.continuous_sqrt.continuousOn
        (fun _ hs => ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt hs.2⟩)).div (by fun_prop)
        (fun s hs => by have := hs.1; positivity)
    have hv : ContinuousOn V (Ioc 0 τ) := by
      apply hq.congr
      intro s hs
      have hp := Real.sqrt_pos.2 hs.1
      dsimp only
      rw [eq _ ⟨hp,Real.sqrt_le_sqrt hs.2⟩, Real.sq_sqrt hs.1.le,
        mul_div_cancel_left₀ _ (by positivity)]
    exact (hv τ ⟨ht,le_rfl⟩).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)) self_mem_nhdsWithin)
  · have hm : MonotoneOn (fun r : ℝ => r^2) (Ioc 0 b) :=
      fun _ ha _ _ hab => pow_le_pow_left₀ ha.1.le hab 2
    have im : (fun r : ℝ => r^2) '' Ioc 0 b = Ioc 0 τ := by
      ext s
      constructor
      · rintro ⟨r,hr,rfl⟩
        exact ⟨pow_pos hr.1 2,(pow_le_pow_left₀ hr.1.le hr.2 2).trans_eq (Real.sq_sqrt ht.le)⟩
      · intro hs
        exact ⟨_,⟨Real.sqrt_pos.2 hs.1,Real.sqrt_le_sqrt hs.2⟩,Real.sq_sqrt hs.1.le⟩
    have he := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioc
      (f' := fun r => 2 * r) (fun r _ => by
        simpa using! ((hasDerivAt_id' r).pow 2).hasDerivWithinAt (s := Ioc 0 b)) hm
      (fun s => Real.sqrt s * V s)
    rw [im] at he
    rw [integrableOn_Icc_iff_integrableOn_Ioc, he]
    apply ((hw.integrableOn_Icc.mono_set Ioc_subset_Icc_self).integrable.div_const 2).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [eq _ hr, Real.sqrt_sq hr.1.le, smul_eq_mul]
    ring

open SpatialTimeDerivative
open private chartSmooth pull domain timeRate chartD from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.SpatialTimeDerivative

set_option backward.isDefEq.respectTransparency false in
theorem backward_chain {s : ℝ} {U : Set M} {F : ℝ → M → ℝ} {b : ℝ}
    (hd : RegularDomain T t₀ p t x) (hc : SmoothRoot t₀ t γ)
    (hs : s ∈ Ioo 0 (backwardTime t₀ t))
    (ho : IsOpen U) (hx : γ s ∈ U)
    (hf : ContMDiffOn (𝓘(ℝ, ℝ).prod M.model) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ × M => F z.1 z.2) (Ico 0 T ×ˢ U))
    (hb : HasDerivWithinAt (fun r => F r (γ s)) b (Ico 0 T) (t₀ - s)) :
    HasDerivAt (fun r => F (t₀-r) (γ r))
      (d (F (t₀-s)) (γ s) (velocity γ (Icc 0 (backwardTime t₀ t)) s) - b) s := by
  let y := γ s
  let e := extChartAt M.model y
  let I := Icc 0 (backwardTime t₀ t)
  have hi : I ∈ 𝓝 s := Icc_mem_nhds hs.1 hs.2
  have ha : γ s ∈ e.source := mem_extChartAt_source _
  have ht := slab_time hd (mem_Icc_of_Ioo hs)
  have hu : Ico (0:ℝ) T ∈ 𝓝 (t₀-s) :=
    Ico_mem_nhds (by unfold backwardTime at hs; linarith [hd.1,hs.2]) ht.2
  let L := fderivWithin ℝ (pull F y) (domain M (Ico 0 T)) (t₀-s,e y)
  have hL : HasFDerivWithinAt (pull F y) L (domain M (Ico 0 T)) (t₀-s,e y) :=
    ((chartSmooth (F := F) ho hf ht hx ha).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have htime : L (1,0) = b := by
    have h := (timeRate (S := range M.model) (z := e y) (mem_range_self _) hL).hasDerivAt hu
    apply HasDerivAt.unique _ (hb.hasDerivAt hu)
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun r => congrArg (F r) (e.left_inv ha).symm)
  have hγ := sqrt_curve_diff hc hs
  have he : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (γ s) :=
    mdifferentiableAt_extChartAt (mem_chart_source _ _)
  have hq : HasDerivAt (e ∘ γ) (components y y (velocity γ I s)) s := by
    rw [velocity_components hi (sqrt_curve_cont hc) ha]
    exact (he.comp s hγ).differentiableAt.hasDerivAt
  have hk : HasDerivAt (fun r => t₀-r) (-1) s := by
    simpa using (hasDerivAt_id' s).const_sub t₀
  have h := hL.comp_hasDerivAt s (hk.prodMk hq)
    (by filter_upwards [hi] with r hr using ⟨slab_time hd hr,mem_range_self _⟩)
  have eq : d (F (t₀-s)) y (velocity γ I s) - b =
      L (-1,components y y (velocity γ I s)) := by
    rw [chartD (F := F) ho hf ht hx ha, ← htime]
    change L _ - L _ = _
    rw [← map_sub]
    simp [y]
  rw [eq]
  apply h.congr_of_eventuallyEq
  filter_upwards [hγ.continuousAt ((isOpen_extChartAt_source y).mem_nhds ha)] with r hr
  exact congrArg (F (t₀-r)) (e.left_inv hr).symm

open private decompose from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionMinimum
open ActionVariation
open private varying from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ActionChartEquation

theorem moving_eval {s : ℝ} {V : ∀ r, Tangent M (γ r)} {D : Tangent M (γ s)}
    {A : ∀ r, Cotangent M (γ r)} {b : Tangent M (γ s) → ℝ}
    (hc : ContinuousAt γ s)
    (hv : HasDerivAt (fun r => components (γ s) (γ r) (V r)) (components (γ s) (γ s) D) s)
    (hf : ∀ v, HasDerivAt (fun r => A r (Geometry.extend (γ s) v (γ r))) (b v) s) :
    HasDerivAt (fun r => A r (V r)) (b (V s) + A s D) s := by
  exact (LengthFamily.moving_eval (c := γ) (V := V) (A := A) (b := b)
    (mem_univ s) uniqueDiffWithinAt_univ hc.continuousWithinAt hv.hasDerivWithinAt
    (fun v => (hf v).hasDerivWithinAt)).hasDerivAt univ_mem

/- Product rule for a metric evolving by backward Ricci flow. The two
component derivatives are in the chart centered at the current point. -/
set_option maxHeartbeats 1200000 in
theorem backward_metric_deriv (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) {s : ℝ} (hs : s ∈ Ioo 0 (backwardTime t₀ t))
    (V W : ∀ r, Tangent M (γ r)) (P Q : Tangent M (γ s)) :
    let y := γ s
    let X := velocity γ (Icc 0 (backwardTime t₀ t)) s
    let h := g (t₀-s)
    let C := fun v => leviCivita h (Geometry.extend y v) y X
    HasDerivAt (fun r => components y (γ r) (V r)) (components y y (P - C (V s))) s →
    HasDerivAt (fun r => components y (γ r) (W r)) (components y y (Q - C (W s))) s →
    HasDerivAt (fun r => (g (t₀-r)).g (γ r) (V r) (W r))
      (2 * ricci h y (V s) (W s) + h.g y P (W s) + h.g y (V s) Q) s := by
  intro y X h C hv hw
  let F := Geometry.extend y
  let H := fun (r : ℝ) => (g (t₀-r)).g (γ r)
  have hγ := (sqrt_curve_diff hc hs).continuousAt
  have ht := slab_time hd (mem_Icc_of_Ioo hs)
  let U := (extChartAt M.model y).source
  have ho : IsOpen U := isOpen_extChartAt_source y
  have hy : y ∈ U := mem_extChartAt_source y
  let B := fun u v => h.g y (C u) v + h.g y u (C v) - -2 * ricci h y u v
  have fixed (u v : Tangent M y) :
      HasDerivAt (fun r => H r (F u (γ r)) (F v (γ r))) (B u v) s := by
    let G := fun r z => (g r).g z (F u z) (F v z)
    have hg' : HasDerivWithinAt (fun r => G r y) (-2 * ricci h y u v) (Ico 0 T) (t₀-s) := by
      simpa only [G, F, extend_self] using hg.2 (t₀-s) ht y u v
    have h₁ := backward_chain (F := G) hd hc hs ho hy
      (hg.1 U ho _ _ (extend_smooth y u) (extend_smooth y v)) hg'
    have h₂ := compatible M h U ho _ _ _ (extend_smooth y X) (extend_smooth y u)
      (extend_smooth y v) y hy
    simp only [nabla, extend_self] at h₂
    have h₃ : d (G (t₀-s)) y X = h.g y (C u) v + h.g y u (C v) := h₂
    change HasDerivAt _ (d (G (t₀-s)) y X - _) s at h₁
    rw [h₃] at h₁
    exact h₁
  have left (u : Tangent M y) :
      HasDerivAt (fun r => H r (V r) (F u (γ r)))
        (B u (V s) + H s (F u y) (P - C (V s))) s := by
    have z := moving_eval (A := fun r => H r (F u (γ r))) (b := B u) hγ hv (fixed u)
    exact z.congr_of_eventuallyEq (Eventually.of_forall fun r => (g (t₀-r)).symm _ _ _)
  have z := moving_eval (A := fun r => H r (V r))
    (b := fun u => B u (V s) + H s (F u y) (P - C (V s))) hγ hw left
  have sym : ricci h y (W s) (V s) = ricci h y (V s) (W s) :=
    (curvatureIdentities M h y (W s) (V s) X X).2.2.2
  have e : B (W s) (V s) + H s (F (W s) y) (P - C (V s)) +
      H s (V s) (Q - C (W s)) =
      2 * ricci h y (V s) (W s) + h.g y P (W s) + h.g y (V s) Q := by
    change B _ _ + h.g y (Geometry.extend y (W s) y) _ + h.g y (V s) _ = _
    unfold B
    rw [extend_self, map_sub, map_sub, sym, h.symm y (C (W s)), h.symm y P]
    ring
  rw [e] at z
  exact z

set_option maxHeartbeats 1200000 in
theorem minimizer_evolution (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) (he : Equation g t₀ t γ)
    {s : ℝ} (hs : s ∈ Ioo 0 (backwardTime t₀ t)) :
    let I := Icc 0 (backwardTime t₀ t)
    let V := fun r => speedSq (g (t₀-r)) γ I r
    let R := fun r => scalar (g (t₀-r)) (γ r)
    HasDerivAt (fun r => V r - R r)
      (evolutionTerm (g (t₀-s)) (γ s) (velocity γ I s) - V s / s) s := by
  intro I V R
  let y := γ s
  let h := g (t₀-s)
  let X := velocity γ I
  let P := (1/2 : ℝ) • gradient h (scalar h) y - (2 : ℝ) • sharp h y (ricci h y (X s)) -
    (2*s)⁻¹ • X s
  have hx := (he s ⟨hs.1,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hv := backward_metric_deriv hg hd hc hs X X P P hx hx
  have hn : (Ico 0 T).Nontrivial :=
    ⟨t, ⟨hd.1,hd.2.1.trans hd.2.2.1⟩, t₀, ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩,hd.2.1.ne⟩
  have hr := backward_chain (F := fun u => scalar (g u)) hd hc hs isOpen_univ (mem_univ _)
    (scalar_smooth hg (convex_Ico _ _) hn)
    (scalarFlow M g _ (convex_Ico _ _) hg _ (slab_time hd (mem_Icc_of_Ioo hs)) y)
  apply evolution_deriv h y (X s) rfl
    (metricDual M h y (mfderiv M.model 𝓘(ℝ, ℝ) (scalar h) y).toLinearMap (X s))
    (metricDual M h y (ricciForm h y (X s)) (X s)) _ hr
  have e : 2 * ricci h y (X s) (X s) + h.g y P (X s) + h.g y (X s) P =
      2 * ricci h y (X s) (X s) + 2 * h.g y (X s) P := by
    rw [h.symm y P]; ring
  rw [e] at hv
  exact hv

theorem minimizer_trace (hm : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) (ha : Admissible g t₀ p t x γ)
    (hmin : action g t₀ t γ = leastAction g t₀ p t x)
    {f : M → ℝ} (hf : TraceFormula g t₀ t γ f) :
    let τ := backwardTime t₀ t
    2 * laplacian (g t) f x = speedSq (g t) γ (Icc 0 τ) τ - scalar (g t) x +
      (M.dim - ordinary g t₀ p t x) / τ := by
  have ht : 0 < backwardTime t₀ t := sub_pos.mpr hd.2.1
  obtain ⟨hc,hb,he⟩ := regularity M g T t₀ p t x hm hg hd γ ha hmin
  have hr := scalar_cont hg hd hc
  obtain ⟨hv,hi⟩ := speed_regular hg hd hc
  refine endpoint_of_trace ht ha hmin hb hf (hr _ (left_mem_Icc.mpr ht.le)) ?_ ?_
    (fun s hs => minimizer_evolution hg hd hc he hs)
  · apply hv.sub
    exact (hr _ (right_mem_Icc.mpr ht.le)).mono_of_mem_nhdsWithin
      (inter_mem (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht)) self_mem_nhdsWithin)
  · simp only [mul_add]
    exact ((Real.continuous_sqrt.continuousOn.mul hr).integrableOn_Icc).add hi

theorem moving_norm_cont (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) (V : ∀ r, Tangent M (γ r)) {s : ℝ}
    (hs : s ∈ Ioc 0 (backwardTime t₀ t))
    (hv : ContinuousWithinAt (fun r => components (γ s) (γ r) (V r))
      (Icc 0 (backwardTime t₀ t)) s) :
    ContinuousWithinAt (fun r => (g (t₀-r)).g (γ r) (V r) (V r))
      (Icc 0 (backwardTime t₀ t)) s := by
  let a := γ s
  let U := (extChartAt M.model a).source
  let I := Icc 0 (backwardTime t₀ t)
  have hi : s ∈ I := ⟨hs.1.le, hs.2⟩
  have hγ := sqrt_curve_cont hc s hi
  have hu : γ s ∈ U := mem_extChartAt_source _
  let S := I ∩ γ ⁻¹' U
  have hS : S ∈ 𝓝[I] s :=
    inter_mem self_mem_nhdsWithin (hγ ((isOpen_extChartAt_source a).mem_nhds hu))
  let z := fun r => ((t₀-r,γ r), components a (γ r) (V r))
  have hz : ContinuousWithinAt z S s :=
    (((continuousWithinAt_const.sub continuousWithinAt_id).prodMk hγ).prodMk hv).mono
      inter_subset_left
  have hm : MapsTo z S ((Ico 0 T ×ˢ U) ×ˢ univ) :=
    fun r hr => ⟨⟨slab_time hd hr.1,hr.2⟩,mem_univ _⟩
  have he := (continuousOn_coordQuad hg.1 a (z s) (hm ⟨hi,hu⟩)).comp hz hm
  apply ContinuousWithinAt.mono_of_mem_nhdsWithin _ hS
  apply he.congr_of_eventuallyEq_of_mem _ ⟨hi,hu⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (coordQuad_components _ hr.2 (V r)).symm

def Transported (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (γ : ℝ → M)
    (V : ∀ s, Tangent M (γ s)) : Prop :=
  let I := Icc 0 (backwardTime t₀ t)
  ∀ s ∈ Ioc 0 (backwardTime t₀ t),
    let y := γ s
    let h := g (t₀-s)
    HasDerivWithinAt (fun r => components y (γ r) (V r))
      (components y y (-sharp h y (ricci h y (V s)) -
        leviCivita h (Geometry.extend y (V s)) y (velocity γ I s))) I s

theorem moving_pair_cont (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) (V W : ∀ r, Tangent M (γ r)) {s : ℝ}
    (hs' : s ∈ Ioc 0 (backwardTime t₀ t))
    (a : ContinuousWithinAt (fun r => components (γ s) (γ r) (V r)) (Icc 0 (backwardTime t₀ t)) s)
    (b : ContinuousWithinAt (fun r => components (γ s) (γ r) (W r)) (Icc 0 (backwardTime t₀ t)) s) :
    ContinuousWithinAt (fun r => (g (t₀-r)).g (γ r) (V r) (W r))
      (Icc 0 (backwardTime t₀ t)) s := by
    let τ := backwardTime t₀ t
    have c := moving_norm_cont hg hd hc V hs' a
    have d₁ := moving_norm_cont hg hd hc W hs' b
    have ab : ContinuousWithinAt (fun q => components (γ s) (γ q) (V q + W q))
        (Icc 0 τ) s := by simpa only [components,map_add] using! a.add b
    have e := moving_norm_cont hg hd hc (fun q => V q + W q) hs' ab
    apply (((e.sub c).sub d₁).div_const 2).congr
    all_goals
      intros
      simp only [Pi.sub_apply,map_add,LinearMap.add_apply]
      rw [(g _).symm _ (W _) (V _)]; ring

theorem transported_pair (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) {V W : ∀ s, Tangent M (γ s)}
    (hv : Transported g t₀ t γ V) (hw : Transported g t₀ t γ W)
    {r : ℝ} (hr : r ∈ Ioc 0 (backwardTime t₀ t)) :
    let τ := backwardTime t₀ t
    (g (t₀-r)).g (γ r) (V r) (W r) = (g t).g (γ τ) (V τ) (W τ) := by
  intro τ
  let F := fun s => (g (t₀-s)).g (γ s) (V s) (W s)
  have et : t₀ - τ = t := sub_sub_cancel _ _
  suffices F r = F τ by simpa only [F, et] using this
  rcases hr.2.eq_or_lt with h | h
  · exact congrArg F h
  have hF : ContinuousOn F (Icc r τ) := by
    intro s hs
    have hs' : s ∈ Ioc 0 τ := ⟨hr.1.trans_le hs.1,hs.2⟩
    exact (moving_pair_cont hg hd hc V W hs' (hv s hs').continuousWithinAt
      (hw s hs').continuousWithinAt).mono (Icc_subset_Icc hr.1.le le_rfl)
  have hz (s) (hs : s ∈ Ioo r τ) : HasDerivAt F 0 s := by
    have h₁ : s ∈ Ioo 0 τ := ⟨hr.1.trans hs.1,hs.2⟩
    have h₂ : s ∈ Ioc 0 τ := ⟨h₁.1,hs.2.le⟩
    let k := g (t₀-s)
    let y := γ s
    have hv' := (hv s h₂).hasDerivAt (Icc_mem_nhds h₁.1 h₁.2)
    have hw' := (hw s h₂).hasDerivAt (Icc_mem_nhds h₁.1 h₁.2)
    have m := backward_metric_deriv hg hd hc h₁ V W _ _ hv' hw'
    have e (u v : Tangent M y) : k.g y u (sharp k y (ricci k y v)) = ricci k y v u :=
      metricDual M k y (ricciForm k y v) u
    have sym : ricci k y (W s) (V s) = ricci k y (V s) (W s) :=
      (curvatureIdentities M k y (W s) (V s) (V s) (V s)).2.2.2
    convert m using 1
    rw [map_neg,LinearMap.neg_apply,map_neg,k.symm y (sharp _ _ _),e,e,sym]
    change 0 = 2 * ricci k y (V s) (W s) + _ + _
    ring
  obtain ⟨_,_,eq⟩ := exists_hasDerivAt_eq_slope F (fun _ => 0) h hF hz
  exact (sub_eq_zero.mp ((div_eq_zero_iff.mp eq.symm).resolve_right (sub_ne_zero.mpr h.ne'))).symm

theorem frame_preserved (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) {E : ∀ s, Frame M (γ s)}
    (he : ∀ i, Transported g t₀ t γ (fun s => E s i))
    (ho : orthonormal (g t) (γ (backwardTime t₀ t)) (E (backwardTime t₀ t))) :
    ∀ s ∈ Ioc 0 (backwardTime t₀ t), orthonormal (g (t₀-s)) (γ s) (E s) := by
  intro s hs
  unfold orthonormal
  rw [← show gram (g t) _ _ = 1 from ho]
  exact Matrix.ext fun i j => transported_pair hg hd hc (he i) (he j) hs

theorem unit_pair_bound (h : RiemannianMetric M) (y : M)
    (v w : Tangent M y) (hw : h.g y w w = 1) :
    |h.g y v w| ≤ Real.sqrt (h.g y v v) := by
  let z := v - h.g y v w • w
  have hz : 0 ≤ h.g y z z := by
    by_cases he : z = 0
    · simp [he]
    exact (h.positive y z he).le
  simp only [z, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hw, h.symm y w v] at hz
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

def firstDensity (h : RiemannianMetric M) (y : M) (X E : Tangent M y) (s : ℝ) :=
  s * d (scalar h) y E + h.g y X E - 2*s*ricci h y X E

def momentumPair (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (γ : ℝ → M)
    (V : ∀ s, Tangent M (γ s)) (s : ℝ) :=
  2*s*(g (t₀-s)).g (γ s) (velocity γ (Icc 0 (backwardTime t₀ t)) s) (V s)

set_option maxHeartbeats 800000 in
theorem momentum_deriv (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) (he : Equation g t₀ t γ)
    {V : ∀ r, Tangent M (γ r)} (hv : Transported g t₀ t γ V)
    {s : ℝ} (hs : s ∈ Ioo 0 (backwardTime t₀ t)) :
    HasDerivAt (momentumPair g t₀ t γ V)
      (firstDensity (g (t₀-s)) (γ s) (velocity γ (Icc 0 (backwardTime t₀ t)) s) (V s) s) s := by
  let y := γ s
  let h := g (t₀-s)
  let X := velocity γ (Icc 0 (backwardTime t₀ t))
  let P := (1/2 : ℝ) • gradient h (scalar h) y - (2 : ℝ) • sharp h y (ricci h y (X s)) -
    (2*s)⁻¹ • X s
  have hx := (he s ⟨hs.1,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hy := (hv s ⟨hs.1,hs.2.le⟩).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have m := backward_metric_deriv hg hd hc hs X V P (-sharp h y (ricci h y (V s))) hx hy
  have h₁ : h.g y (gradient h (scalar h) y) (V s) = d (scalar h) y (V s) :=
    (h.symm _ _ _).trans (metricDual M h y (mfderiv M.model 𝓘(ℝ, ℝ) (scalar h) y).toLinearMap _)
  have h₂ : h.g y (sharp h y (ricci h y (X s))) (V s) = ricci h y (X s) (V s) :=
    raise_pair h (ricciForm h) y _ _
  have h₃ : h.g y (X s) (sharp h y (ricci h y (V s))) = ricci h y (X s) (V s) :=
    (metricDual M h y (ricciForm h y (V s)) (X s)).trans
      (curvatureIdentities M h y (V s) (X s) (X s) (V s)).2.2.2
  have md : HasDerivAt (fun r => (g (t₀-r)).g (γ r) (X r) (V r))
      (2 * ricci h y (X s) (V s) + h.g y P (V s) +
        h.g y (X s) (-sharp h y (ricci h y (V s)))) s := m
  convert ((hasDerivAt_id' s).const_mul 2).mul md using 1 <;> try rfl
  simp only [P, map_sub, map_neg, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, h₁, h₂, h₃, firstDensity, h, y, X]
  have hp := hs.1
  field_simp
  ring


theorem momentum_zero (ht : 0 < backwardTime t₀ t) (hb : InitialBound g t₀ t γ)
    {V : ∀ r, Tangent M (γ r)}
    (hu : ∀ s ∈ Ioc 0 (backwardTime t₀ t), (g (t₀-s)).g (γ s) (V s) (V s) = 1) :
    Tendsto (momentumPair g t₀ t γ V) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,δ,_,hδ,hb⟩ := hb
  have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he : Tendsto (fun s => Real.sqrt s * (2*C)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hi.sqrt.mul_const (2*C)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_const_nhds.squeeze' he (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [Ioc_mem_nhdsGT ht, hi.eventually (ge_mem_nhds hδ)] with s hs hsδ
  have hpos := hs.1
  have hp := Real.sqrt_pos.2 hpos
  let X := velocity γ (Icc 0 (backwardTime t₀ t)) s
  have h := (unit_pair_bound _ _ X _ (hu s hs)).trans (hb s hs hsδ)
  unfold momentumPair
  simp only [Function.comp_apply]
  rw [abs_mul, abs_of_pos (by positivity : 0 < 2*s)]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*s)).trans_eq ?_
  rw [← mul_div_assoc, div_eq_iff hp.ne']
  linear_combination -2*C * Real.sq_sqrt hpos.le

theorem integrate_first (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) (hb : InitialBound g t₀ t γ) (he : Equation g t₀ t γ)
    {V : ∀ r, Tangent M (γ r)} (hv : Transported g t₀ t γ V)
    (hu : ∀ s ∈ Ioc 0 (backwardTime t₀ t), (g (t₀-s)).g (γ s) (V s) (V s) = 1) :
    let τ := backwardTime t₀ t
    let X := velocity γ (Icc 0 τ)
    let A := fun s => firstDensity (g (t₀-s)) (γ s) (X s) (V s) s
    IntegrableOn A (Icc 0 τ) →
    (∫ s in Icc 0 τ, A s) = 2 * τ * (g t).g (γ τ) (X τ) (V τ) := by
  intro τ X A hi
  have ht : 0 < τ := sub_pos.mpr hd.2.1
  have hτ : τ ∈ Ioc 0 τ := ⟨ht,le_rfl⟩
  have h := moving_pair_cont hg hd hc X V hτ (he τ hτ).continuousWithinAt
    (hv τ hτ).continuousWithinAt
  have hm : ContinuousWithinAt (momentumPair g t₀ t γ V) (Icc 0 τ) τ :=
    (continuousWithinAt_const.mul continuousWithinAt_id).mul h
  have htend : Tendsto (momentumPair g t₀ t γ V) (𝓝[<] τ) (𝓝 (momentumPair g t₀ t γ V τ)) :=
    hm.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (mem_of_superset (Ioo_mem_nhdsLT ht) Ioo_subset_Icc_self)))
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun _ hs => momentum_deriv hg hd hc he hv hs)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.le).2 hi)
    (momentum_zero ht hb hu) htend
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.le, e, sub_zero,
    momentumPair, show t₀ - τ = t from sub_sub_cancel _ _]

theorem gradient_of_variations (hm : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) (ha : Admissible g t₀ p t x γ)
    (hmin : action g t₀ t γ = leastAction g t₀ p t x)
    {f : M → ℝ} {E : ∀ s, Frame M (γ s)}
    (he : ∀ i, Transported g t₀ t γ (fun s => E s i))
    (ho : orthonormal (g t) (γ (backwardTime t₀ t)) (E (backwardTime t₀ t))) :
    let τ := backwardTime t₀ t
    let X := velocity γ (Icc 0 τ)
    (∀ i, let A := fun s => firstDensity (g (t₀-s)) (γ s) (X s) (E s i) s
          IntegrableOn A (Icc 0 τ) ∧
          2 * τ * d f (γ τ) (E τ i) = ∫ s in Icc 0 τ, A s) →
    gradient (g t) f (γ τ) = X τ := by
  intro τ X hv
  obtain ⟨hc,hb,hq⟩ := regularity M g T t₀ p t x hm hg hd γ ha hmin
  have ht : 0 < τ := sub_pos.mpr hd.2.1
  apply (E τ).equivFun.injective
  funext i
  change (E τ).coord i _ = (E τ).coord i _
  rw [← orthonormal_coord _ _ ho, ← orthonormal_coord _ _ ho, (g t).symm _ _ (X τ)]
  have hu (s) (hs : s ∈ Ioc 0 τ) : (g (t₀-s)).g (γ s) (E s i) (E s i) = 1 := by
    have H := frame_preserved hg hd hc he ho s hs
    have z := congrArg (fun B : Matrix (Fin M.dim) (Fin M.dim) ℝ => B i i) H
    simpa only [gram,Matrix.of_apply,Matrix.one_apply_eq] using z
  have h := (hv i).2.trans (integrate_first hg hd hc hb hq (he i) hu (hv i).1)
  exact (metricDual M (g t) (γ τ) (mfderiv M.model 𝓘(ℝ, ℝ) f (γ τ)).toLinearMap _).trans
    (mul_left_cancel₀ (by positivity : 2 * τ ≠ 0) h)

def variedLength (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (c : M → ℝ → M) (z : M) :=
  rootAction g t₀ t (c z) / (2 * Real.sqrt (backwardTime t₀ t))

theorem varied_upper (hm : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) {c : M → ℝ → M} {z : M}
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (c z) (Icc 0 (Real.sqrt (backwardTime t₀ t))))
    (h₀ : c z 0 = p) (h₁ : c z (Real.sqrt (backwardTime t₀ t)) = z) :
    ordinary g t₀ p t z ≤ variedLength g t₀ t c z := by
  have ht : 0 < backwardTime t₀ t := sub_pos.mpr hd.2.1
  have hb := Real.sqrt_pos.mpr ht
  have hz : z ∈ connectedComponent p := by
    apply (isPreconnected_Icc.image (c z) hc.continuousOn).subset_connectedComponent
      (show p ∈ c z '' _ from ⟨0,left_mem_Icc.mpr hb.le,h₀⟩)
    exact ⟨_,right_mem_Icc.mpr hb.le,h₁⟩
  have hr : RegularDomain T t₀ p t z := ⟨hd.1,hd.2.1,hd.2.2.1,hz⟩
  have htime : MapsTo (fun _ : ℝ => t₀) (Icc 0 (Real.sqrt (backwardTime t₀ t))) (Ico 0 T) :=
    fun _ _ => ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩
  have hA : RootAdmissible g t₀ p t z (c z) := ⟨h₀,h₁,curveAC_of_smooth hc,
    (continuous_speedSq hg.1 continuousOn_const htime hc (uniqueDiffOn_Icc hb)).integrableOn_Icc⟩
  obtain ⟨ha,he⟩ := fromRoot ht hA
  exact div_le_div_of_nonneg_right
    (csInf_le (actions_bddBelow hm hg hr) ⟨_,ha,he.symm⟩) (by positivity)

theorem varied_touch (hd : RegularDomain T t₀ p t x)
    (ha : Admissible g t₀ p t x γ) (hmin : action g t₀ t γ = leastAction g t₀ p t x)
    {c : M → ℝ → M} (he : c x = fun r : ℝ => γ (r^2)) :
    variedLength g t₀ t c x = ordinary g t₀ p t x := by
  unfold variedLength ordinary
  rw [he, ← (toRoot (sub_pos.mpr hd.2.1) ha).2, hmin]


/-- Assemble the comparison, gradient and Laplacian from a family of
root-parameter curves and its two directional variation formulas. -/
theorem support_at_of_variations (hm : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) (ha : Admissible g t₀ p t x γ)
    (hmin : action g t₀ t γ = leastAction g t₀ p t x)
    {U : Set M} (ho : IsOpen U) (hx : x ∈ U) {C : ℝ}
    (c : M → ℝ → M) (E : ∀ s, Frame M (γ s))
    (hbase : c x = fun r : ℝ => γ (r^2))
    (he : ∀ i, Transported g t₀ t γ (fun s => E s i)) :
    let τ := backwardTime t₀ t
    let I := Icc 0 τ
    let X := velocity γ I
    let H := fun s => g (t₀-s)
    let f := variedLength g t₀ t c
    (∀ z ∈ U, ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (c z) (Icc 0 (Real.sqrt τ)) ∧
      c z 0 = p ∧ c z (Real.sqrt τ) = z) →
    orthonormal (g t) (γ τ) (E τ) →
    ScalarOn M U f →
    (∀ z ∈ U, ∀ v : Tangent M z, |hess (g t) f z v v| ≤ C * (g t).g z v v) →
    (∀ i, let A := fun s => firstDensity (H s) (γ s) (X s) (E s i) s
          IntegrableOn A I ∧ 2 * τ * d f (γ τ) (E τ i) = ∫ s in I, A s) →
    (∀ i, let B := fun s => Real.sqrt s * indexDensity (H s) (γ s) (X s) (E s i) s τ
          IntegrableOn B I ∧
          2 * Real.sqrt τ * hess (g t) f (γ τ) (E τ i) (E τ i) = ∫ s in I, B s) →
    ∃ F : M → ℝ, ScalarOn M U F ∧ F x = ordinary g t₀ p t x ∧
      (∀ z ∈ U, ordinary g t₀ p t z ≤ F z) ∧
      (∀ z ∈ U, ∀ v : Tangent M z, |hess (g t) F z v v| ≤ C * (g t).g z v v) ∧
      gradient (g t) F (γ τ) = X τ ∧ TraceFormula g t₀ t γ F ∧
      2 * laplacian (g t) F x ≤ speedSq (g t) γ I τ - scalar (g t) x +
        (M.dim - ordinary g t₀ p t x) / τ := by
  intro τ I X H f hc hb hf hC h₁ h₂
  have hs := (regularity M g T t₀ p t x hm hg hd γ ha hmin).1
  have hy : γ τ ∈ U := ha.2.1.symm ▸ hx
  have htr := trace_of_variations ho hy hf (sub_pos.mpr hd.2.1) E
    (frame_preserved hg hd hs he hb) (fun s h i => he i s h) h₂
  refine ⟨f, hf, varied_touch hd ha hmin hbase, ?_, hC,
    gradient_of_variations hm hg hd ha hmin he hb h₁, htr,
    (minimizer_trace hm hg hd ha hmin htr).le⟩
  intro z hz
  obtain ⟨hsz,hp,he'⟩ := hc z hz
  exact varied_upper hm hg hd hsz hp he'

theorem frame_of_unit_family (h : RiemannianMetric M) (y : M)
    (v : Fin M.dim → Tangent M y)
    (hv : ∀ i j, h.g y (v i) (v j) = if i = j then 1 else 0) :
    ∃ E : Frame M y, (∀ i, E i = v i) ∧ orthonormal h y E := by
  have hi : LinearIndependent ℝ v :=
    LinearMap.BilinForm.linearIndependent_of_iIsOrtho (B := h.g y)
      (fun i j hij => (hv i j).trans (by simp [hij])) (fun i => by simp [hv])
  let E := basisOfLinearIndependentOfCardEqFinrank' v hi
    (Module.finrank_eq_card_basis (basis y)).symm
  have he : ∀ i, E i = v i := fun i => by simp [E]
  refine ⟨E,he,Matrix.ext fun i j => ?_⟩
  simp only [gram, Matrix.of_apply, he, hv, Matrix.one_apply]

theorem exists_on_frame (h : RiemannianMetric M) (y : M) :
    ∃ E : Frame M y, orthonormal h y E := by
  let : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
  have hs : LinearMap.BilinForm.IsSymm (h.g y) := ⟨h.symm y⟩
  obtain ⟨B,hB⟩ := LinearMap.BilinForm.exists_orthogonal_basis (LinearMap.BilinForm.isSymm_iff.mp hs)
  have eq : M.dim = Module.finrank ℝ (Tangent M y) := by
    rw [Module.finrank_eq_card_basis (basis y), Fintype.card_fin]
  let b := fun i : Fin M.dim => B (Fin.cast eq i)
  let a := fun i => Real.sqrt (h.g y (b i) (b i))
  suffices ∀ i j, h.g y ((a i)⁻¹ • b i) ((a j)⁻¹ • b j) = if i = j then 1 else 0 by
    obtain ⟨E,_,he⟩ := frame_of_unit_family h y (fun i => (a i)⁻¹ • b i) this
    exact ⟨E,he⟩
  intro i j
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  split_ifs with hij
  · subst j
    have hp := h.positive y (b i) (B.ne_zero _)
    rw [← mul_assoc, ← mul_inv, show a i * a i = h.g y (b i) (b i) from
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · have hz : h.g y (b i) (b j) = 0 :=
      hB (show Fin.cast eq i ≠ Fin.cast eq j from fun e => hij (Fin.cast_injective eq e))
    rw [hz, mul_zero, mul_zero]

theorem frame_of_transported_fields (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) (hc : SmoothRoot t₀ t γ)
    (V : Fin M.dim → ∀ s, Tangent M (γ s))
    (hv : ∀ i, Transported g t₀ t γ (V i))
    (hh₀ : ∀ i j, let τ := backwardTime t₀ t
      (g t).g (γ τ) (V i τ) (V j τ) = if i = j then 1 else 0) :
    ∃ E : ∀ s, Frame M (γ s), (∀ i, Transported g t₀ t γ (fun s => E s i)) ∧
      orthonormal (g t) (γ (backwardTime t₀ t)) (E (backwardTime t₀ t)) ∧
      ∀ s ∈ Ioc 0 (backwardTime t₀ t), ∀ i, E s i = V i s := by
  classical
  let τ := backwardTime t₀ t
  have ht : 0 < τ := sub_pos.mpr hd.2.1
  have hh (s : ℝ) (h : s ∈ Ioc 0 τ) (i j : Fin M.dim) :
      (g (t₀-s)).g (γ s) (V i s) (V j s) = if i = j then 1 else 0 :=
    (transported_pair hg hd hc (hv i) (hv j) h).trans (hh₀ i j)
  have aux (s : ℝ) : ∃ E : Frame M (γ s), s ∈ Ioc 0 τ →
      (∀ i, E i = V i s) ∧ orthonormal (g (t₀-s)) (γ s) E := by
    by_cases h : s ∈ Ioc 0 τ
    · obtain ⟨E,he⟩ := frame_of_unit_family _ _ _ (hh s h)
      exact ⟨E,fun _ => he⟩
    exact ⟨basis _, fun h' => (h h').elim⟩
  choose E hE using aux
  refine ⟨E, ?_, ?_,fun s hs => (hE s hs).1⟩
  · intro i s hs
    simp only [(hE s hs).1 i]
    apply (hv i s hs).congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds hs.1)] with r hr hr'
      rw [(hE r ⟨hr',hr.2⟩).1 i]
    · rw [(hE s hs).1 i]
  · simpa only [show t₀ - τ = t from sub_sub_cancel _ _] using (hE τ ⟨ht,le_rfl⟩).2


theorem transported_frame_of_solutions (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) (hc : SmoothRoot t₀ t γ)
    (hs : ∀ v : Tangent M (γ (backwardTime t₀ t)),
      ∃ V : ∀ s, Tangent M (γ s), Transported g t₀ t γ V ∧ V (backwardTime t₀ t) = v) :
    ∃ E : ∀ s, Frame M (γ s), (∀ i, Transported g t₀ t γ (fun s => E s i)) ∧
      orthonormal (g t) (γ (backwardTime t₀ t)) (E (backwardTime t₀ t)) := by
  classical
  let τ := backwardTime t₀ t
  obtain ⟨B,hB⟩ := exists_on_frame (g t) (γ τ)
  choose V hv hvτ using fun i => hs (B i)
  have hh (i j) : (g t).g (γ τ) (V i τ) (V j τ) = if i = j then 1 else 0 := by
    rw [hvτ,hvτ]
    have e := congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i j) hB
    simpa only [gram, Matrix.of_apply, Matrix.one_apply] using e
  obtain ⟨E,hE,ho,_⟩ := frame_of_transported_fields hg hd hc V hv hh
  exact ⟨E,hE,ho⟩

open LengthFamily (chartColumn rootRate along_root_chain)

section LinearTransport
variable {c : ℝ → M} {b : ℝ} {G : ℝ → RiemannianMetric M}
  {B : ∀ r, Tangent M (c r) →ₗ[ℝ] Tangent M (c r)}

/-- The velocity uses the full interval even on a chart subinterval. -/
def fieldEquation (c : ℝ → M) (b : ℝ) (G : ℝ → RiemannianMetric M)
    (B : ∀ r, Tangent M (c r) →ₗ[ℝ] Tangent M (c r))
    (V : ∀ r, Tangent M (c r)) (J : Set ℝ) : Prop :=
  ∀ r ∈ J, HasDerivWithinAt (fun q => components (c r) (c q) (V q))
    (components (c r) (c r) (B r (V r) - leviCivita (G r) (Geometry.extend (c r) (V r))
      (c r) (velocity c (Icc 0 b) r))) J r

def solvable (c : ℝ → M) (b : ℝ) (G : ℝ → RiemannianMetric M)
    (B : ∀ r, Tangent M (c r) →ₗ[ℝ] Tangent M (c r)) (l r : ℝ) : Prop :=
  ∀ v : Tangent M (c r), ∃ V : ∀ s, Tangent M (c s), V r = v ∧ fieldEquation c b G B V (Icc l r)

theorem solvable_join {l r : ℝ} (hl : 0 ≤ l) (hr : l ≤ r)
    (h₁ : solvable c b G B 0 l) (h₂ : solvable c b G B l r) : solvable c b G B 0 r := by
  intro v
  obtain ⟨W,hw,hW⟩ := h₂ v
  obtain ⟨V,hv,hV⟩ := h₁ (W l)
  let Y := fun s => if s ≤ l then V s else W s
  have hL (s) (hs : s ∈ Icc 0 l) : Y s = V s := by simp [Y,hs.2]
  have hR (s) (hs : s ∈ Icc l r) : Y s = W s := by
    rcases hs.1.eq_or_lt with e | e
    · subst s; exact (hL _ ⟨hl, le_rfl⟩).trans hv
    simp [Y,e.not_ge]
  refine ⟨Y, (hR r ⟨hr, le_rfl⟩).trans hw, ?_⟩
  intro s hs
  have aux (u w : ℝ) (Z : ∀ q, Tangent M (c q))
      (hz : ∀ q ∈ Icc u w, Y q = Z q) (hd : fieldEquation c b G B Z (Icc u w)) :
      HasDerivWithinAt (fun q => components (c s) (c q) (Y q))
        (components (c s) (c s) (B s (Y s) - leviCivita (G s) (Geometry.extend (c s) (Y s))
          (c s) (velocity c (Icc 0 b) s))) (Icc u w) s := by
    by_cases h : s ∈ Icc u w
    · rw [hz s h]
      exact (hd s h).congr_of_mem (fun q hq => congrArg _ (hz q hq)) h
    apply HasFDerivWithinAt.of_notMem_closure
    simpa only [closure_Icc] using h
  simpa only [Icc_union_Icc_eq_Icc hl hr] using
    (aux _ _ V hL hV).union (aux _ _ W hR hW)


theorem chart_system {l r : ℝ} (hl : l ≤ r)
    (A : Fin M.dim → ℝ → Model M) (hA : ∀ i, ContinuousOn (A i) (Icc l r))
    (v : Model M) :
    ∃ z : ℝ → Model M, z r = v ∧
      ∀ s ∈ Icc l r, HasDerivWithinAt z (∑ i, z s i • A i s) (Icc l r) s := by
  let P := fun i => (ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ)
  let L := fun s => ∑ i, (P i).smulRight (A i s)
  have hL : ContinuousOn L (Icc l r) := by
    apply continuousOn_finsetSum
    intro i _
    exact (ContinuousLinearMap.smulRightL ℝ (Model M) (Model M) (P i)).continuous.comp_continuousOn (hA i)
  obtain ⟨z,_,he,hz,_⟩ := P202.Geometry.ParallelTransport.linear_ode_on_compact
    hl L hL (right_mem_Icc.mpr hl) v
  refine ⟨z,he, fun s hs => ?_⟩
  simpa only [L, sum_apply, ContinuousLinearMap.smulRight_apply,
    P, ContinuousLinearMap.proj_apply] using hz s hs

theorem center_covector (h : RiemannianMetric M) (y : M)
    (D v : Tangent M y) (i : Fin M.dim) :
    covectorD h (Geometry.extend y D) (coframe y i) y v =
      -coframe y i y (leviCivita h (Geometry.extend y v) y D) := by
  have ho := isOpen_extChartAt_source (I := M.model) y
  have hy := mem_extChartAt_source (I := M.model) y
  have e := covectorD_eval h ho hy (coframe_smooth i) (extend_smooth y D) (extend_smooth y v)
  have eq : (fun z => coframe y i z (Geometry.extend y v z)) =ᶠ[𝓝 y]
      (fun _ => components y y v i) := by
    filter_upwards [ho.mem_nhds hy] with z hz
    have a : components y z (Geometry.extend y v z) = components y y v :=
      ((isInvertible_mfderiv_extChartAt hz).inverse_apply_eq.mp rfl).symm
    exact congrFun a i
  simp only [dualD,nabla,extend_self,d_congr eq] at e
  rw [e, d, mfderiv_const]
  exact zero_sub _

set_option backward.isDefEq.respectTransparency false in
theorem field_component_deriv (_hb : 0 < b)
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b)) {s : ℝ} (hs : s ∈ Icc 0 b)
    (h : RiemannianMetric M) (i : Fin M.dim)
    {U : Set M} (ho : IsOpen U) (hy : c s ∈ U)
    {Z : TangentField M} (hz : VectorFieldOn M U Z) :
    let y := c s
    let D := velocity c (Icc 0 b) s
    HasDerivWithinAt (fun q => coframe y i (c q) (Z (c q)))
      (covectorD h (Geometry.extend y D) (coframe y i) y (Z y) +
        coframe y i y (leviCivita h Z y D)) (Icc 0 b) s := by
  intro y D
  let S := (extChartAt M.model y).source ∩ U
  have hS : IsOpen S := (isOpen_extChartAt_source y).inter ho
  have hm : y ∈ S := ⟨mem_extChartAt_source _,hy⟩
  have ha : CovectorFieldOn M S (coframe y i) :=
    fun V hv hv' => coframe_smooth i V hv (hv'.trans inter_subset_left)
  have hz' : VectorFieldOn M S Z := hz.mono inter_subset_right
  have e := covectorD_eval h hS hm ha ((extend_smooth y D).mono inter_subset_left) hz'
  simp only [dualD,nabla,extend_self] at e
  rw [e, sub_add_cancel]
  have H := (diff_scalar_on hS hm (ha S hS Subset.rfl Z hz')).hasMFDerivAt
  have K := H.comp_hasMFDerivWithinAt s
    ((hc.mdifferentiableOn (by simp) s hs).hasMFDerivWithinAt)
  exact K.hasFDerivWithinAt.hasDerivWithinAt

open IndexGeometry.GEO12.LengthAddition (inFrame)

theorem lift_column (a y : M) (hy : y ∈ (extChartAt M.model a).source)
    (v : Fin M.dim → Tangent M y) (z : Model M) :
    inFrame a y (∑ j, z j • components a y (v j)) = ∑ j, z j • v j := by
  unfold inFrame
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_smul, smul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, decompose hy]


set_option maxHeartbeats 1000000 in
theorem solve_chart (hb : 0 < b) (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    {l r : ℝ} (hl : l ≤ r) (hs : Icc l r ⊆ Icc 0 b)
    {a : M} (ha : MapsTo c (Icc l r) (extChartAt M.model a).source)
    (hA : ∀ i, ContinuousOn (chartColumn c b G B a i) (Icc l r)) :
    solvable c b G B l r := by
  intro v
  obtain ⟨z,he,hz⟩ := chart_system hl _ hA (components a (c r) v)
  let V := fun s => inFrame a (c s) (z s)
  refine ⟨V, ?_, ?_⟩
  · unfold V inFrame
    rw [he]
    exact decompose (ha (right_mem_Icc.mpr hl)) v
  intro s h
  let y := c s
  let D := velocity c (Icc 0 b) s
  let Z := coordField a
  let R := fun i => leviCivita (G s) (Z i) y D
  let W := fun i => B s (Z i y) - R i
  let dz := ∑ i, z s i • components a y (W i)
  have hd : HasDerivWithinAt z dz (Icc l r) s := hz s h
  have hsum : inFrame a y dz = B s (V s) - ∑ i, z s i • R i := by
    rw [lift_column a y (ha h) W]
    simp only [W,smul_sub,Finset.sum_sub_distrib,V,inFrame,map_sum,map_smul,Z,y]
  apply hasDerivWithinAt_pi.mpr
  intro i
  let α := coframe y i y
  let β := covectorD (G s) (Geometry.extend y D) (coframe y i) y
  have heach (j) : HasDerivWithinAt (fun q => coframe y i (c q) (Z j (c q)))
      (β (Z j y) + α (R j)) (Icc l r) s :=
    (field_component_deriv hb hc (hs h) (G s) i (isOpen_extChartAt_source a) (ha h)
      (Z := Z j) (extend_smooth a _)).mono hs
  have H := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
    (hasDerivWithinAt_pi.mp hd j).mul (heach j)
  have H' : HasDerivWithinAt (fun q => coframe y i (c q) (V q))
      (α (inFrame a y dz) + (β (V s) + α (∑ j, z s j • R j))) (Icc l r) s := by
    simpa only [V,inFrame,map_sum,map_smul,smul_eq_mul,Finset.sum_add_distrib,
      mul_add,Pi.mul_apply,Z,y,α] using! H
  apply H'.congr_deriv
  have hβ : β (V s) = -α (leviCivita (G s) (Geometry.extend y (V s)) y D) :=
    center_covector _ _ _ _ _
  change _ = α (B s (V s) - _)
  rw [hsum,hβ,map_sub,map_sub]
  abel

theorem root_transport (hg : IsFlow g (Ico 0 T)) (hn : (Ico 0 T).Nontrivial)
    (hb : 0 < b) (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    (hm : MapsTo (fun r : ℝ => t₀-r^2) (Icc 0 b) (Ico 0 T)) :
    solvable c b (fun r => g (t₀-r^2)) (rootRate g t₀ c) 0 b := by
  apply patch_induction hb.le hc.continuousOn
  · exact fun l r hl hs a ha => solve_chart hb hc hl hs ha (fun i => (LengthFamily.smoothColumn hg hn hb hc hm hs ha i).continuousOn)
  · exact fun l r hl hr _ => solvable_join hl hr

end LinearTransport

/-- Change parameter from the regular root variable back to backward time.
Only the equality of base points for s ≥ 0 is used. -/
def unsquare (γ : ℝ → M) (V : ∀ r : ℝ, Tangent M (γ (r^2))) (s : ℝ) : Tangent M (γ s) :=
  (tangentSpaceCastModel M.model (γ s)).symm
    (tangentSpaceCastModel M.model (γ ((Real.sqrt s)^2)) (V (Real.sqrt s)))

theorem unsquare_sq (V : ∀ r : ℝ, Tangent M (γ (r^2))) {r : ℝ} (hr : 0 ≤ r) :
    unsquare γ V (r^2) = V r := by
  unfold unsquare
  rw [Real.sqrt_sq hr]
  exact ContinuousLinearEquiv.symm_apply_apply _ _

theorem transported_of_root (ht : 0 < backwardTime t₀ t)
    (V : ∀ r : ℝ, Tangent M (γ (r^2)))
    (hV : fieldEquation (fun r => γ (r^2)) (Real.sqrt (backwardTime t₀ t))
      (fun r => g (t₀-r^2)) (rootRate g t₀ (fun r => γ (r^2))) V
      (Icc 0 (Real.sqrt (backwardTime t₀ t)))) :
    Transported g t₀ t γ (unsquare γ V) := by
  let τ := backwardTime t₀ t
  let b := Real.sqrt τ
  let I := Icc 0 τ
  let J := Icc 0 b
  let c := fun r : ℝ => γ (r^2)
  intro s hs
  obtain ⟨r,hr,rfl⟩ : ∃ r ∈ Ioc 0 b, r^2 = s :=
    ⟨_,⟨Real.sqrt_pos.mpr hs.1,Real.sqrt_le_sqrt hs.2⟩,Real.sq_sqrt hs.1.le⟩
  let y := γ (r^2)
  let k := g (t₀-r^2)
  let L := leviLinear k (diff_extend (V r))
  let X := velocity γ I (r^2)
  let R := sharp k y (ricci k y (V r))
  have h : HasDerivWithinAt (fun q => components y (c q) (V q))
      (components y y ((-2*r) • R - L (velocity c J r))) J r := hV r ⟨hr.1.le,hr.2⟩
  have e : velocity c J r = (2*r) • X := velocity_square γ ht hr
  have d₁ : (-2*r) • R - L (velocity c J r) = (2*r) • (-R - L X) := by
    rw [e, map_smul, smul_sub, smul_neg, neg_mul, neg_smul]
  rw [d₁] at h
  have hm : MapsTo Real.sqrt I J :=
    fun _ h => ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt h.2⟩
  have hq := h.scomp_of_eq (r^2)
    ((Real.hasDerivAt_sqrt hs.1.ne').hasDerivWithinAt (s := I)) hm (Real.sqrt_sq hr.1.le).symm
  have hp : 2*r ≠ 0 := (mul_pos (by norm_num) hr.1).ne'
  have e' : components y y ((2*r) • (-R - L X)) =
      (2*r) • components y y (-R - L X) := map_smul _ _ _
  rw [Real.sqrt_sq hr.1.le, e', one_div, inv_smul_smul₀ hp] at hq
  rw [unsquare_sq V hr.1.le]
  apply hq.congr_of_mem _ (mem_Icc_of_Ioc hs)
  intro u hu
  obtain ⟨q,hq',rfl⟩ : ∃ q : ℝ, 0 ≤ q ∧ q^2 = u :=
    ⟨_,Real.sqrt_nonneg _,Real.sq_sqrt hu.1⟩
  rw [Function.comp_apply, Real.sqrt_sq hq', unsquare_sq V hq']

theorem transport_solutions (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ) (v : Tangent M (γ (backwardTime t₀ t))) :
    ∃ V : ∀ r, Tangent M (γ r), Transported g t₀ t γ V ∧ V (backwardTime t₀ t) = v := by
  let τ := backwardTime t₀ t
  let b := Real.sqrt τ
  have ht : 0 < τ := sub_pos.mpr hd.2.1
  have hb := Real.sqrt_pos.mpr ht
  have hn : (Ico 0 T).Nontrivial :=
    ⟨t, ⟨hd.1,hd.2.1.trans hd.2.2.1⟩, t₀, ⟨hd.1.trans hd.2.1.le,hd.2.2.1⟩,hd.2.1.ne⟩
  have hm : MapsTo (fun r : ℝ => t₀-r^2) (Icc 0 b) (Ico 0 T) := by
    intro r hr
    exact slab_time hd (show r^2 ∈ Icc 0 τ from
      ⟨sq_nonneg _, (pow_le_pow_left₀ hr.1 hr.2 2).trans_eq (Real.sq_sqrt ht.le)⟩)
  let w : Tangent M (γ (b^2)) := (tangentSpaceCastModel M.model (γ (b^2))).symm
    (tangentSpaceCastModel M.model (γ τ) v)
  obtain ⟨W,hw,hW⟩ := root_transport hg hn hb hc hm w
  refine ⟨unsquare γ W, transported_of_root ht W hW, ?_⟩
  unfold unsquare
  rw [hw]
  exact (congrArg (tangentSpaceCastModel M.model (γ τ)).symm
    ((tangentSpaceCastModel M.model (γ (b^2))).apply_symm_apply _)).trans
      ((tangentSpaceCastModel M.model (γ τ)).symm_apply_apply v)

theorem minimizer_frame (hm : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) (ha : Admissible g t₀ p t x γ)
    (hmin : action g t₀ t γ = leastAction g t₀ p t x) :
    ∃ E : ∀ s, Frame M (γ s), (∀ i, Transported g t₀ t γ (fun s => E s i)) ∧
      orthonormal (g t) (γ (backwardTime t₀ t)) (E (backwardTime t₀ t)) ∧
      ∀ s ∈ Ioc 0 (backwardTime t₀ t), orthonormal (g (t₀-s)) (γ s) (E s) := by
  have hc := (regularity M g T t₀ p t x hm hg hd γ ha hmin).1
  obtain ⟨E,he,ho⟩ := transported_frame_of_solutions hg hd hc (transport_solutions hg hd hc)
  exact ⟨E,he,ho,frame_preserved hg hd hc he ho⟩


/-- Directional derivatives of the regular action integrand along a
pointwise geodesic variation. W denotes the velocity with respect to r. -/
def rootFirst (h : RiemannianMetric M) (y : M) (W Y D : Tangent M y) (r : ℝ) :=
  2*r^2*d (scalar h) y Y + h.g y W D

def rootSecond (h : RiemannianMetric M) (y : M) (W Y D : Tangent M y) (r : ℝ) :=
  2*r^2*hess h (scalar h) y Y Y + h.g y D D - Geometry.rm h y Y W W Y -
    2*r*h.g y (symbolRate h (fun z v w => 2 * ricci h z v w) y Y Y) W

def rootD (h : RiemannianMetric M) (y : M) (E : Tangent M y) (r b : ℝ) :=
  b⁻¹ • E - (2*r) • sharp h y (ricci h y ((r/b) • E))

theorem rootFirst_eq (h : RiemannianMetric M) (y : M) (X E : Tangent M y)
    (r : ℝ) {b : ℝ} (hb : 0 < b) :
    b * rootFirst h y ((2*r) • X) ((r/b) • E) (rootD h y E r b) r =
      2*r*firstDensity h y X E (r^2) := by
  have e (v : Tangent M y) : h.g y X (sharp h y (ricci h y v)) = ricci h y v X :=
    metricDual M h y (ricciForm h y v) X
  have eq : ricci h y E X = ricci h y X E := (curvatureIdentities M h y E X E X).2.2.2
  have hd : d (scalar h) y ((r/b) • E) = (r/b) * d (scalar h) y E :=
    map_smul (mfderiv M.model 𝓘(ℝ, ℝ) (scalar h) y) _ _
  simp only [rootFirst,rootD,firstDensity,map_smul,LinearMap.smul_apply,map_sub,
    smul_eq_mul,e,ricci_smul,eq,hd]
  field_simp
  ring

theorem rootSecond_eq (h : RiemannianMetric M) (y : M) (X E : Tangent M y)
    {r τ : ℝ} (hr : 0 < r) (ht : 0 < τ) :
    let b := Real.sqrt τ
    rootSecond h y ((2*r) • X) ((r/b) • E) (rootD h y E r b) r =
      2*r*(Real.sqrt (r^2) * indexDensity h y X E (r^2) τ) := by
  intro b
  let Y := (r/b) • E
  let D := (2*r^2)⁻¹ • Y - sharp h y (ricci h y Y)
  have hd : rootD h y E r b = (2*r) • D := by
    unfold rootD D Y
    rw [smul_sub,smul_smul,smul_smul]
    have hb := Real.sqrt_pos.2 ht
    rw [show 2*r * (2*r^2)⁻¹ * (r/b) = b⁻¹ by unfold b; field_simp]
  have hrm : Geometry.rm h y Y ((2*r) • X) ((2*r) • X) Y =
      (2*r)*(2*r)*Geometry.rm h y Y X X Y := by
    have sk (u v w z : Tangent M y) : Geometry.rm h y u v w z = -Geometry.rm h y v u w z := firstSkew M h y u v w z
    rw [sk Y, rm_smul, lastSkew h X Y, Geometry.rm,
      map_smul, smul_eq_mul]
    have e : h.g y (curvature h (Geometry.extend y X) (Geometry.extend y Y)
      (Geometry.extend y Y) y) X = Geometry.rm h y Y X X Y := by
      change Geometry.rm h y X Y Y X = _
      rw [sk X, lastSkew h Y X Y X, neg_neg]
    rw [e]
    ring
  have hy : Real.sqrt (r^2 / τ) • E = Y := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hr.le]
  rw [hd,Real.sqrt_sq hr.le]
  unfold indexDensity
  rw [hy]
  change rootSecond h y _ Y _ r = 2*r*(r* (hess h (scalar h) y Y Y +
    2 * h.g y D D - 2 * Geometry.rm h y Y X X Y -
    2 * h.g y (symbolRate h (fun z v w => 2 * ricci h z v w) y Y Y) X))
  simp only [rootSecond,hrm,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring


/-- Change variables for a variation density whose pullback agrees with a
continuous integrand off the initial endpoint. -/
theorem root_integral {τ : ℝ} (ht : 0 < τ) (A D : ℝ → ℝ)
    (hA : ContinuousOn A (Icc 0 (Real.sqrt τ)))
    (he : ∀ r ∈ Ioc 0 (Real.sqrt τ), A r = 2*r*D (r^2)) :
    IntegrableOn D (Icc 0 τ) ∧
    (∫ s in Icc 0 τ, D s) = ∫ r in Icc 0 (Real.sqrt τ), A r := by
  let S := Ioc 0 (Real.sqrt τ)
  have hm : MonotoneOn (fun r : ℝ => r^2) S :=
    fun _ ha _ _ hab => pow_le_pow_left₀ ha.1.le hab 2
  have im : (fun r : ℝ => r^2) '' S = Ioc 0 τ := by
    ext s
    constructor
    · rintro ⟨r,hr,rfl⟩
      exact ⟨pow_pos hr.1 2,(pow_le_pow_left₀ hr.1.le hr.2 2).trans_eq (Real.sq_sqrt ht.le)⟩
    · intro hs
      exact ⟨_,⟨Real.sqrt_pos.2 hs.1,Real.sqrt_le_sqrt hs.2⟩,Real.sq_sqrt hs.1.le⟩
  have hd (r : ℝ) (_ : r ∈ S) : HasDerivWithinAt (fun x : ℝ => x^2) (2*r) S r := by
    simpa using! ((hasDerivAt_id' r).pow 2).hasDerivWithinAt (s := S)
  have hi := integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn measurableSet_Ioc hd hm D
  have h := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioc hd hm D
  rw [im] at hi h
  rw [integrableOn_Icc_iff_integrableOn_Ioc,hi,integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc,h]
  exact ⟨(hA.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun he measurableSet_Ioc,
    setIntegral_congr_fun measurableSet_Ioc (fun r hr => (he r hr).symm)⟩

/-- A compact rectangle gives the uniform bound for differentiation of
the regular action, including a second application to its first derivative. -/
theorem vary_integral {a b l u : ℝ} (ha : a ∈ Ioo l u)
    (F D : ℝ → ℝ → ℝ)
    (hf : ∀ v ∈ Icc l u, ContinuousOn (F v) (Icc 0 b))
    (hd : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc l u ×ˢ Icc 0 b))
    (he : ∀ r ∈ Icc 0 b, ∀ v ∈ Icc l u, HasDerivAt (fun q => F q r) (D v r) v) :
    HasDerivAt (fun v => ∫ r in Icc 0 b, F v r) (∫ r in Icc 0 b, D a r) a := by
  obtain ⟨K,hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hm := Icc_mem_nhds ha.1 ha.2
  have ha' := mem_Icc_of_Ioo ha
  have hc : ContinuousOn (D a) (Icc 0 b) :=
    hd.comp (continuousOn_const.prodMk continuousOn_id) (fun r hr => ⟨ha',hr⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (μ := volume.restrict (Icc 0 b)) (bound := fun _ => K)
    hm ?_ (hf a ha').integrableOn_Icc hc.integrableOn_Icc.aestronglyMeasurable
    ?_ (show IntegrableOn (fun _ => K) (Icc (0:ℝ) b) MeasureTheory.volume from continuousOn_const.integrableOn_Icc) ?_).2
  · filter_upwards [hm] with v hv using (hf v hv).integrableOn_Icc.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact fun v hv => hK (v,r) ⟨hv,hr⟩
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr using he r hr

theorem two_variations {b l u : ℝ} (h₀ : (0:ℝ) ∈ Ioo l u)
    (F P Q : ℝ → ℝ → ℝ)
    (hf : ∀ v ∈ Icc l u, ContinuousOn (F v) (Icc 0 b))
    (hp : ContinuousOn (fun z : ℝ × ℝ => P z.1 z.2) (Icc l u ×ˢ Icc 0 b))
    (hq : ContinuousOn (fun z : ℝ × ℝ => Q z.1 z.2) (Icc l u ×ˢ Icc 0 b))
    (he : ∀ r ∈ Icc 0 b, ∀ v ∈ Icc l u,
      HasDerivAt (fun q => F q r) (P v r) v ∧ HasDerivAt (fun q => P q r) (Q v r) v) :
    let L := fun v => ∫ r in Icc 0 b, F v r
    HasDerivAt L (∫ r in Icc 0 b, P 0 r) 0 ∧
    HasDerivAt (deriv L) (∫ r in Icc 0 b, Q 0 r) 0 := by
  intro L
  have h₁ (v) (hv : v ∈ Ioo l u) : HasDerivAt L (∫ r in Icc 0 b, P v r) v :=
    vary_integral hv F P hf hp (fun r hr w hw => (he r hr w hw).1)
  have hp' (v) (hv : v ∈ Icc l u) : ContinuousOn (P v) (Icc 0 b) :=
    hp.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hr => ⟨hv,hr⟩)
  refine ⟨h₁ _ h₀, (vary_integral h₀ P Q hp' hq
    (fun r hr v hv => (he r hr v hv).2)).congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds h₀.1 h₀.2] with v hv using (h₁ v hv).deriv

theorem root_variation_integrals (ht : 0 < backwardTime t₀ t)
    (E : ∀ s, Tangent M (γ s)) (P Q : ℝ → ℝ) :
    let τ := backwardTime t₀ t
    let b := Real.sqrt τ
    let J := Icc 0 b
    let c := fun r : ℝ => γ (r^2)
    let W := velocity c J
    let H := fun s => g (t₀-s)
    let X := velocity γ (Icc 0 τ)
    let A := fun s => firstDensity (H s) (γ s) (X s) (E s) s
    let B := fun s => Real.sqrt s * indexDensity (H s) (γ s) (X s) (E s) s τ
    ContinuousOn P J → ContinuousOn Q J →
    (∀ r ∈ Ioc 0 b,
      let Y := (r / b) • E (r^2)
      let D := rootD (H (r^2)) (c r) (E (r^2)) r b
      P r = rootFirst (H (r^2)) (c r) (W r) Y D r ∧
      Q r = rootSecond (H (r^2)) (c r) (W r) Y D r) →
    (IntegrableOn A (Icc 0 τ) ∧ (∫ s in Icc 0 τ, A s) = b * ∫ r in J, P r) ∧
    (IntegrableOn B (Icc 0 τ) ∧ (∫ s in Icc 0 τ, B s) = ∫ r in J, Q r) := by
  intro τ b J c W H X A B hp hq he
  have e (r) (hr : r ∈ Ioc 0 b) : W r = (2*r) • X (r^2) := velocity_square γ ht hr
  constructor
  · rw [← integral_const_mul]
    apply root_integral ht _ A (continuousOn_const.mul hp)
    intro r hr
    change b * P r = _
    rw [(he r hr).1,e r hr]
    exact rootFirst_eq _ _ _ _ _ (Real.sqrt_pos.2 ht)
  · apply root_integral ht Q B hq
    intro r hr
    rw [(he r hr).2,e r hr]
    exact rootSecond_eq _ _ _ _ hr.1 ht

/-- Convert the derivatives of a one-dimensional family of regular action
integrands to the two identities used by support_at_of_variations.
The endpoint path has initial velocity E τ and zero covariant acceleration. -/
theorem directional_variations (ht : 0 < backwardTime t₀ t)
    (E : ∀ s, Tangent M (γ s)) (f : M → ℝ) {l u : ℝ} (h₀ : (0:ℝ) ∈ Ioo l u)
    (F P Q : ℝ → ℝ → ℝ) :
    let τ := backwardTime t₀ t
    let b := Real.sqrt τ
    let J := Icc 0 b
    let c := fun r : ℝ => γ (r^2)
    let W := velocity c J
    let H := fun s => g (t₀-s)
    let X := velocity γ (Icc 0 τ)
    let A := fun s => firstDensity (H s) (γ s) (X s) (E s) s
    let B := fun s => Real.sqrt s * indexDensity (H s) (γ s) (X s) (E s) s τ
    let L := fun v => ∫ r in J, F v r
    (∀ v ∈ Icc l u, ContinuousOn (F v) J) →
    ContinuousOn (fun z : ℝ × ℝ => P z.1 z.2) (Icc l u ×ˢ J) →
    ContinuousOn (fun z : ℝ × ℝ => Q z.1 z.2) (Icc l u ×ˢ J) →
    (∀ r ∈ J, ∀ v ∈ Icc l u, HasDerivAt (fun q => F q r) (P v r) v ∧
      HasDerivAt (fun q => P q r) (Q v r) v) →
    (∀ r ∈ Ioc 0 b,
      let Y := (r / b) • E (r^2)
      let D := rootD (H (r^2)) (c r) (E (r^2)) r b
      P 0 r = rootFirst (H (r^2)) (c r) (W r) Y D r ∧
      Q 0 r = rootSecond (H (r^2)) (c r) (W r) Y D r) →
    HasDerivAt L (2*b*d f (γ τ) (E τ)) 0 →
    HasDerivAt (deriv L) (2*b*hess (g t) f (γ τ) (E τ) (E τ)) 0 →
    (IntegrableOn A (Icc 0 τ) ∧ 2*τ*d f (γ τ) (E τ) = ∫ s in Icc 0 τ, A s) ∧
    (IntegrableOn B (Icc 0 τ) ∧ 2*b*hess (g t) f (γ τ) (E τ) (E τ) =
      ∫ s in Icc 0 τ, B s) := by
  intro τ b J c W H X A B L hf hp hq he hz hd hh
  have h₁ : ContinuousOn (P 0) J := hp.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hr => ⟨mem_Icc_of_Ioo h₀,hr⟩)
  have h₂ : ContinuousOn (Q 0) J := hq.comp (continuousOn_const.prodMk continuousOn_id)
    (fun _ hr => ⟨mem_Icc_of_Ioo h₀,hr⟩)
  obtain ⟨d₁,d₂⟩ := two_variations h₀ F P Q hf hp hq he
  obtain ⟨⟨ia,ea⟩,⟨ib,eb⟩⟩ := root_variation_integrals (g := g) ht E _ _ h₁ h₂ hz
  refine ⟨⟨ia,?_⟩, ib,(hh.unique d₂).trans eb.symm⟩
  rw [ea, d₁.unique hd]
  have hsq : b^2 = τ := Real.sq_sqrt ht.le
  change 2*τ*_ = b * (2*b*_)
  linear_combination -2 * d f (γ τ) (E τ) * hsq


/-- Two derivatives at zero with differentiability on a neighborhood. -/
def Jet (F : ℝ → ℝ) (a b : ℝ) : Prop :=
  (∀ᶠ v in 𝓝 (0:ℝ), DifferentiableAt ℝ F v) ∧
  HasDerivAt F a 0 ∧ HasDerivAt (deriv F) b 0

theorem Jet.congr {F G : ℝ → ℝ} {a b : ℝ} (h : Jet F a b)
    (he : G =ᶠ[𝓝 0] F) : Jet G a b := by
  refine ⟨?_,h.2.1.congr_of_eventuallyEq he,h.2.2.congr_of_eventuallyEq he.deriv⟩
  filter_upwards [h.1,he.eventuallyEq_nhds] with v hv ev using hv.congr_of_eventuallyEq ev

theorem Jet.mul {F G : ℝ → ℝ} {a b c d : ℝ} (hf : Jet F a b) (hg : Jet G c d) :
    Jet (fun v => F v * G v) (a * G 0 + F 0 * c)
      (b * G 0 + 2 * a * c + F 0 * d) := by
  refine ⟨?_,hf.2.1.mul hg.2.1,?_⟩
  · filter_upwards [hf.1,hg.1] with v hv hw using hv.mul hw
  have h := (hf.2.2.mul hg.2.1).add (hf.2.1.mul hg.2.2)
  rw [hf.2.1.deriv,hg.2.1.deriv] at h
  convert h.congr_of_eventuallyEq (f₁ := deriv (fun v => F v * G v)) ?_ using 1
  · ring
  · filter_upwards [hf.1,hg.1] with v hv hw using (hv.hasDerivAt.mul hw.hasDerivAt).deriv

variable {c : ℝ → M}
theorem scalar_curve {s : ℝ} {f : M → ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) M.model c s)
    (hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f (c s)) :
    HasDerivAt (fun v => f (c v)) (d f (c s) (velocity c univ s)) s := by
  have he := mfderiv_comp s hf hc
  rw [mfderiv_eq_fderiv] at he
  have hd : DifferentiableAt ℝ (f ∘ c) s := (hf.comp s hc).differentiableAt
  unfold d velocity
  rw [mfderivWithin_univ]
  exact (show HasDerivAt (f ∘ c) (fderiv ℝ (f ∘ c) s 1) s from hd.hasDerivAt) |>.congr_deriv
    (congrArg (fun L => L (1 : ℝ)) he)

def StraightAt (h : RiemannianMetric M) (c : ℝ → M) : Prop :=
  (∀ᶠ v in 𝓝 (0:ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) M.model c v) ∧
  let Y := velocity c univ 0
  HasDerivAt (fun v => components (c 0) (c v) (velocity c univ v))
    (components (c 0) (c 0) (-Geometry.leviCivita h (Geometry.extend (c 0) Y) (c 0) Y)) 0

set_option maxHeartbeats 1000000 in
theorem StraightAt.scalar_jet {h : RiemannianMetric M} (hc : StraightAt h c)
    {U : Set M} (ho : IsOpen U) (hx : c 0 ∈ U) {f : M → ℝ} (hf : ScalarOn M U f) :
    let Y := velocity c univ 0
    Jet (fun v => f (c v)) (d f (c 0) Y) (hess h f (c 0) Y Y) := by
  intro Y
  let y := c 0
  let V := U ∩ (extChartAt M.model y).source
  have hv : IsOpen V := ho.inter (isOpen_extChartAt_source y)
  have hy : y ∈ V := ⟨hx,mem_extChartAt_source y⟩
  have h0 := hc.1.self_of_nhds
  have hd : ∀ᶠ v in 𝓝 (0:ℝ), HasDerivAt (fun w => f (c w))
      (d f (c v) (velocity c univ v)) v := by
    filter_upwards [hc.1,h0.continuousAt (ho.mem_nhds hx)] with v hm hu
    exact scalar_curve hm ((hf.contMDiffAt (ho.mem_nhds hu)).mdifferentiableAt (by simp))
  refine ⟨hd.mono fun v h => h.differentiableAt,hd.self_of_nhds,?_⟩
  have e (u : Tangent M y) : VectorFieldOn M V (Geometry.extend y u) :=
    (extend_smooth y u).mono inter_subset_right
  have hF : ScalarOn M V f := hf.mono inter_subset_left
  have hg : VectorFieldOn M V (gradient h f) := by
    apply smooth_of_metric h hv
    intro B hb hs Z hz
    apply (directional_smooth hb (hF.mono hs) hz).congr
    exact fun z _ => metricDual M h z (mfderiv M.model 𝓘(ℝ, ℝ) f z).toLinearMap _
  have pair (z : M) (w : Tangent M z) : h.g z (gradient h f z) w = d f z w :=
    (h.symm z _ _).trans (metricDual M h z (mfderiv M.model 𝓘(ℝ, ℝ) f z).toLinearMap w)
  have he := compatible M h _ hv _ _ _ (e Y) hg (e Y) y hy
  simp only [nabla, extend_self, pair] at he
  let A : ∀ v, Cotangent M (c v) := fun v => (mfderiv M.model 𝓘(ℝ, ℝ) f (c v)).toLinearMap
  have hm := moving_eval (A := A) (V := velocity c univ)
    (b := fun u => d (fun z => d f z (Geometry.extend y u z)) y Y)
    h0.continuousAt hc.2 (fun u => scalar_curve h0
      (((directional_smooth hv hF (e u)).contMDiffAt (hv.mem_nhds hy)).mdifferentiableAt (by simp)))
  apply HasDerivAt.congr_of_eventuallyEq _ (hd.mono fun v h => h.deriv)
  apply hm.congr_deriv
  rw [map_neg]
  change d (fun z => d f z (Geometry.extend y Y z)) y Y +
    -d f y (Geometry.leviCivita h (Geometry.extend y Y) y Y) = _
  rw [he,add_neg_cancel_right]
  rfl


theorem Jet.sum {ι : Type} [Fintype ι] {F : ι → ℝ → ℝ} {a b : ι → ℝ}
    (h : ∀ i, Jet (F i) (a i) (b i)) :
    Jet (fun v => ∑ i, F i v) (∑ i, a i) (∑ i, b i) := by
  have he := eventually_all.mpr (fun i => (h i).1)
  refine ⟨?_,HasDerivAt.fun_sum fun i _ => (h i).2.1,?_⟩
  · filter_upwards [he] with v hv
    exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hv i).hasDerivAt).differentiableAt
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (h i).2.2).congr_of_eventuallyEq
  filter_upwards [he] with v hv
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hv i).hasDerivAt).deriv

theorem Jet.moving {ι : Type} [Fintype ι] {F z : ι → ℝ → ℝ} {a b u w : ι → ℝ}
    {A B C D : ℝ} (hf : ∀ i, Jet (F i) (a i) (b i)) (hz : ∀ i, Jet (z i) (u i) (w i))
    (h0 : Jet (fun v => ∑ i, F i v * z i 0) A B)
    (h1 : Jet (fun v => ∑ i, F i v * u i) C D) :
    Jet (fun v => ∑ i, F i v * z i v) (A + ∑ i, F i 0 * u i)
      (B + 2*C + ∑ i, F i 0 * w i) := by
  have h := Jet.sum fun i => (hf i).mul (hz i)
  have eq (q : ι → ℝ) : Jet (fun v => ∑ i, F i v * q i)
      (∑ i, a i * q i) (∑ i, b i * q i) := by
    apply Jet.sum
    intro i
    have hc : Jet (fun _ => q i) 0 0 :=
      ⟨Eventually.of_forall fun _ => differentiableAt_const _,hasDerivAt_const _ _,
        by simpa using (hasDerivAt_const (0:ℝ) (0:ℝ))⟩
    simpa using (hf i).mul hc
  have he := eq (fun i => z i 0)
  rw [h0.2.1.unique he.2.1,h0.2.2.unique he.2.2,h1.2.1.unique (eq u).2.1]
  simpa only [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum] using h

def FieldJet (W : ∀ v, Tangent M (c v)) (U V : Tangent M (c 0)) :=
  ∀ i : Fin M.dim, Jet (fun v => components (c 0) (c v) (W v) i)
    (components (c 0) (c 0) U i) (components (c 0) (c 0) V i)

set_option maxHeartbeats 800000 in
theorem FieldJet.eval {W : ∀ v, Tangent M (c v)} {U V : Tangent M (c 0)}
    (hw : FieldJet (c := c) W U V) (hc : ContinuousAt c 0)
    (A : ∀ v, Cotangent M (c v)) {a b : Tangent M (c 0) → ℝ}
    (hf : ∀ u, Jet (fun v => A v (Geometry.extend (c 0) u (c v))) (a u) (b u)) :
    Jet (fun v => A v (W v)) (a (W 0) + A 0 U)
      (b (W 0) + 2*a U + A 0 V) := by
  let y := c 0
  let F := fun i v => A v (coordField y i (c v))
  have he : ∀ᶠ v in 𝓝 (0:ℝ), c v ∈ (extChartAt M.model y).source :=
    hc ((isOpen_extChartAt_source y).mem_nhds (mem_extChartAt_source y))
  have exp (v) (hv : c v ∈ (extChartAt M.model y).source) (w : Tangent M (c v)) :
      (∑ i, F i v * components y (c v) w i) = A v w := by
    simpa only [F, map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg (A v) (decompose hv w)
  have fix (u : Tangent M y) :
      Jet (fun v => ∑ i, F i v * components y y u i) (a u) (b u) := by
    apply (hf u).congr
    filter_upwards [he] with v hv
    have eq : components y (c v) (Geometry.extend y u (c v)) = components y y u :=
      ((isInvertible_mfderiv_extChartAt hv).inverse_apply_eq.mp rfl).symm
    rw [← eq]
    exact exp v hv _
  have h := Jet.moving (F := F) (z := fun i v => components y (c v) (W v) i)
    (a := fun i => a (basis y i)) (b := fun i => b (basis y i))
    (fun i => hf (basis y i)) hw (fix (W 0)) (fix U)
  rw [exp 0 he.self_of_nhds U,exp 0 he.self_of_nhds V] at h
  apply h.congr
  filter_upwards [he] with v hv using (exp v hv (W v)).symm

def frozenPair (h : RiemannianMetric M) (y : M) (u w : Tangent M y) (z : M) :=
  h.g z (Geometry.extend y u z) (Geometry.extend y w z)

theorem frozen_symm (h : RiemannianMetric M) (y : M) (u w : Tangent M y) :
    frozenPair h y u w = frozenPair h y w u := funext fun z => h.symm z _ _

set_option maxHeartbeats 1200000 in
theorem FieldJet.square {h : RiemannianMetric M} (hc : StraightAt h c)
    {W : ∀ v, Tangent M (c v)} {U V : Tangent M (c 0)}
    (hw : FieldJet (c := c) W U V) :
    let y := c 0
    let Y := velocity c univ 0
    let w := W 0
    Jet (fun v => h.g (c v) (W v) (W v))
      (d (frozenPair h y w w) y Y + 2*h.g y w U)
      (hess h (frozenPair h y w w) y Y Y + 4*d (frozenPair h y U w) y Y +
        2*h.g y U U + 2*h.g y w V) := by
  intro y Y w
  let a := fun p q => d (frozenPair h y p q) y Y
  let b := fun p q => hess h (frozenPair h y p q) y Y Y
  have he := hc.1.self_of_nhds.continuousAt
  have base (p q : Tangent M y) : Jet (fun v => frozenPair h y p q (c v)) (a p q) (b p q) :=
    hc.scalar_jet (isOpen_extChartAt_source y) (mem_extChartAt_source y)
      (h.smooth _ (isOpen_extChartAt_source y) _ _ (extend_smooth y p) (extend_smooth y q))
  have inner (p : Tangent M y) :
      Jet (fun v => h.g (c v) (W v) (Geometry.extend y p (c v)))
        (a p w + h.g y p U) (b p w + 2*a p U + h.g y p V) := by
    have h₁ := hw.eval he (fun v => h.g (c v) (Geometry.extend y p (c v)))
      (a := a p) (b := b p) (base p)
    change Jet _ (a p w + h.g y (Geometry.extend y p y) U)
      (b p w + 2*a p U + h.g y (Geometry.extend y p y) V) at h₁
    rw [extend_self] at h₁
    exact h₁.congr (Eventually.of_forall fun v => h.symm _ _ _)
  have hn := hw.eval he (fun v => h.g (c v) (W v))
    (a := fun p => a p w + h.g y p U) (b := fun p => b p w + 2*a p U + h.g y p V) inner
  have eq : a w U = a U w := by unfold a; rw [frozen_symm h y w U]
  rw [eq] at hn
  change Jet _ (a w w + 2*h.g y w U) (b w w + 4*a U w + 2*h.g y U U + 2*h.g y w V)
  convert hn using 1 <;> dsimp only [w,y] <;> ring

def christoffelAt (h : RiemannianMetric M) (y : M) (u v : Tangent M y) :=
  Geometry.leviCivita h (Geometry.extend y v) y u

def christoffelDerivative (h : RiemannianMetric M) (y : M) (w u : Tangent M y) :=
  Geometry.leviCivita h (nabla h (Geometry.extend y u) (Geometry.extend y u)) y w -
    christoffelAt h y w (christoffelAt h y u u)

theorem frozen_d (h : RiemannianMetric M) (y : M) (Y U W : Tangent M y) :
    d (frozenPair h y U W) y Y =
      h.g y (christoffelAt h y Y U) W + h.g y U (christoffelAt h y Y W) := by
  have he := compatible M h _ (isOpen_extChartAt_source y) _ _ _
    (extend_smooth y Y) (extend_smooth y U) (extend_smooth y W) y (mem_extChartAt_source y)
  simp only [nabla, extend_self] at he
  exact he

open HessianTimeDerivative
open private hessEq from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.HessianTimeDerivative

set_option maxHeartbeats 1200000 in
theorem frozen_hess (h : RiemannianMetric M) (y : M) (Y W : Tangent M y) :
    hess h (frozenPair h y W W) y Y Y =
      2*(h.g y (christoffelAt h y Y W) (christoffelAt h y Y W) +
        h.g y (christoffelDerivative h y W Y) W - Geometry.rm h y Y W W Y) := by
  have ho := isOpen_extChartAt_source (I := M.model) y
  have hy := mem_extChartAt_source (I := M.model) y
  have hf : ScalarOn M (extChartAt M.model y).source (frozenPair h y W W) :=
    h.smooth _ ho _ _ (extend_smooth y W) (extend_smooth y W)
  have he := twice_metric h ho hy (extend_smooth y Y) (extend_smooth y Y)
    (extend_smooth y W) (extend_smooth y W)
  have hr := lastSkew h Y W Y W
  rw [Geometry.rm, coordinate_curvature,
    nabla_congr h (Geometry.extend y Y) (coordinate_nabla_swap h W Y)] at hr
  simp only [act, nabla, extend_self, map_sub, LinearMap.sub_apply] at he hr
  unfold hess
  rw [hessEq h _ y hf, frozen_d]
  simp only [christoffelDerivative, christoffelAt, map_sub, LinearMap.sub_apply,
    coordinate_symmetry h y (Geometry.leviCivita h (Geometry.extend y Y) y Y) W]
  simp only [h.symm] at he hr ⊢
  change d (fun z => d (frozenPair h y W W) z (Geometry.extend y Y z)) y Y = _ at he
  linarith only [he,hr]

theorem Jet.linear {F G : ℝ → ℝ} {a b c d : ℝ} (hf : Jet F a b) (hg : Jet G c d)
    (k l : ℝ) : Jet (fun v => k * F v + l * G v) (k*a+l*c) (k*b+l*d) := by
  refine ⟨?_,(hf.2.1.const_mul k).add (hg.2.1.const_mul l),?_⟩
  · filter_upwards [hf.1,hg.1] with v hv hw using (hv.const_mul k).add (hw.const_mul l)
  apply ((hf.2.2.const_mul k).add (hg.2.2.const_mul l)).congr_of_eventuallyEq
  filter_upwards [hf.1,hg.1] with v hv hw
  exact ((hv.hasDerivAt.const_mul k).add (hw.hasDerivAt.const_mul l)).deriv

def mixedAcceleration (h : RiemannianMetric M) (y : M) (Y W U : Tangent M y) (r : ℝ) :=
  -christoffelDerivative h y W Y - (2:ℝ) • christoffelAt h y Y U -
    (2*r) • symbolRate h (fun z v w => 2 * ricci h z v w) y Y Y

set_option maxHeartbeats 1200000 in
theorem lagrangian_jet {h : RiemannianMetric M} (hc : StraightAt h c)
    (r : ℝ) (W : ∀ v, Tangent M (c v)) (U : Tangent M (c 0)) :
    let y := c 0
    let Y := velocity c univ 0
    let w := W 0
    let D := U + christoffelAt h y Y w
    FieldJet (c := c) W U (mixedAcceleration h y Y w U r) →
    Jet (fun v => h.g (c v) (W v) (W v) / 2 + 2*r^2*scalar h (c v))
      (rootFirst h y w Y D r) (rootSecond h y w Y D r) := by
  intro y Y w D hw
  have hf : ScalarOn M univ (scalar h) :=
    contraction_smooth h (ricciForm h) isOpen_univ (ricciForm_smooth h)
  have hj := (hw.square hc).linear (hc.scalar_jet isOpen_univ (mem_univ _) hf) (1/2) (2*r^2)
  simp only [frozen_hess,frozen_d] at hj
  convert hj using 1
  · funext v
    ring
  · dsimp only [rootFirst,D,y,w,Y]
    simp only [map_add,h.symm]
    ring
  · dsimp only [rootSecond,D,y,w,Y,mixedAcceleration]
    simp only [map_add,map_sub,map_smul,map_neg,LinearMap.add_apply,
      smul_eq_mul,h.symm]
    ring

theorem Jet.derivatives {F P : ℝ → ℝ} {a b q : ℝ} (hj : Jet F a b)
    (hp : ∀ᶠ v in 𝓝 (0:ℝ), HasDerivAt F (P v) v) (hq : HasDerivAt P q 0) :
    P 0 = a ∧ q = b :=
  ⟨hp.self_of_nhds.unique hj.2.1,
    hq.unique (hj.2.2.congr_of_eventuallyEq (hp.mono fun _ h => h.deriv.symm))⟩

theorem endpoint_jet {h : RiemannianMetric M} (hc : StraightAt h c)
    {U : Set M} (ho : IsOpen U) (hx : x ∈ U) {f : M → ℝ} (hf : ScalarOn M U f)
    (he : c 0 = x) {Y : Tangent M x} (hy : (he ▸ velocity c univ 0 : Tangent M x) = Y)
    (k : ℝ) {L : ℝ → ℝ} (hl : L =ᶠ[𝓝 0] fun v => k * f (c v)) :
    Jet L (k * d f x Y) (k * hess h f x Y Y) := by
  subst x
  change velocity c univ 0 = Y at hy
  subst Y
  have hj := hc.scalar_jet ho hx hf
  apply Jet.congr _ hl
  simpa using hj.linear hj k 0

theorem pointwise_jet {h : RiemannianMetric M} (hc : StraightAt h c)
    (r : ℝ) (W : ∀ v, Tangent M (c v)) (U : Tangent M (c 0))
    (hw : FieldJet (c := c) W U (mixedAcceleration h (c 0) (velocity c univ 0) (W 0) U r))
    (he : c 0 = x) {Y X D : Tangent M x} (hy : (he ▸ velocity c univ 0 : Tangent M x) = Y)
    (hx : (he ▸ W 0 : Tangent M x) = X)
    (hd : (he ▸ (U + christoffelAt h (c 0) (velocity c univ 0) (W 0)) : Tangent M x) = D) :
    Jet (fun v => h.g (c v) (W v) (W v) / 2 + 2*r^2*scalar h (c v))
      (rootFirst h x X Y D r) (rootSecond h x X Y D r) := by
  subst x
  subst Y X D
  exact lagrangian_jet hc r W U hw

def rootIntegrand (g : ℝ → RiemannianMetric M) (t₀ t : ℝ) (a : ℝ → M) (r : ℝ) :=
  let J := Icc 0 (Real.sqrt (backwardTime t₀ t))
  speedSq (g (t₀ - r^2)) a J r / 2 + 2*r^2*scalar (g (t₀ - r^2)) (a r)

/-- Pointwise conditions on the variation along a given endpoint direction. -/
def VariationAlong (g : ℝ → RiemannianMetric M) (t₀ t : ℝ)
    (γ : ℝ → M) (E : ∀ s, Tangent M (γ s)) (a : M → ℝ → M) (z : ℝ → M) : Prop :=
  let τ := backwardTime t₀ t
  let b := Real.sqrt τ
  let J := Icc 0 b
  let F := fun v => rootIntegrand g t₀ t (a (z v))
  let P := fun v r => deriv (fun w => F w r) v
  let Q := fun v r => deriv (fun w => P w r) v
  StraightAt (g t) z ∧
  (∃ he : z 0 = γ τ, (he ▸ velocity z univ 0 : Tangent M (γ τ)) = E τ) ∧
  (∃ l u, (0:ℝ) ∈ Ioo l u ∧
    (∀ v ∈ Icc l u, ContinuousOn (F v) J) ∧
    ContinuousOn (fun w : ℝ × ℝ => P w.1 w.2) (Icc l u ×ˢ J) ∧
    ContinuousOn (fun w : ℝ × ℝ => Q w.1 w.2) (Icc l u ×ˢ J) ∧
    ∀ r ∈ J, ∀ v ∈ Icc l u, DifferentiableAt ℝ (fun w => F w r) v ∧
      DifferentiableAt ℝ (fun w => P w r) v) ∧
  ∀ r ∈ Ioc 0 b,
    let y := fun v => a (z v) r
    let W := fun v => velocity (a (z v)) J r
    let h := g (t₀ - r^2)
    let Y := velocity y univ 0
    StraightAt h y ∧
    ∃ (U : Tangent M (y 0)) (he : y 0 = γ (r^2)),
      FieldJet (c := y) W U (mixedAcceleration h (y 0) Y (W 0) U r) ∧
      (he ▸ Y : Tangent M (γ (r^2))) = (r/b) • E (r^2) ∧
      (he ▸ W 0 : Tangent M (γ (r^2))) = velocity (fun q : ℝ => γ (q^2)) J r ∧
      (he ▸ (U + christoffelAt h (y 0) Y (W 0)) : Tangent M (γ (r^2))) =
        rootD h (γ (r^2)) (E (r^2)) r b

set_option maxHeartbeats 1500000 in
theorem VariationAlong.integrals {E : ∀ s, Tangent M (γ s)} {a : M → ℝ → M} {z : ℝ → M}
    (hv : VariationAlong g t₀ t γ E a z) (ht : 0 < backwardTime t₀ t)
    {U : Set M} (ho : IsOpen U) (hx : γ (backwardTime t₀ t) ∈ U)
    (hf : ScalarOn M U (variedLength g t₀ t a)) :
    let τ := backwardTime t₀ t
    let f := variedLength g t₀ t a
    let X := velocity γ (Icc 0 τ)
    let H := fun s => g (t₀-s)
    let A := fun s => firstDensity (H s) (γ s) (X s) (E s) s
    let B := fun s => Real.sqrt s * indexDensity (H s) (γ s) (X s) (E s) s τ
    (IntegrableOn A (Icc 0 τ) ∧ 2*τ*d f (γ τ) (E τ) = ∫ s in Icc 0 τ, A s) ∧
    (IntegrableOn B (Icc 0 τ) ∧ 2*Real.sqrt τ*hess (g t) f (γ τ) (E τ) (E τ) =
      ∫ s in Icc 0 τ, B s) := by
  intro τ f X H A B
  let b := Real.sqrt τ
  let J := Icc 0 b
  let F := fun v => rootIntegrand g t₀ t (a (z v))
  let P := fun v r => deriv (fun w => F w r) v
  let Q := fun v r => deriv (fun w => P w r) v
  obtain ⟨hz,⟨he,hy⟩,⟨l,u,h₀,hF,hP,hQ,hd⟩,hw⟩ := hv
  have hl : (fun v => ∫ r in J, F v r) =ᶠ[𝓝 (0:ℝ)] fun v => 2*b*f (z v) := by
    refine Eventually.of_forall fun v => ?_
    change rootAction g t₀ t (a (z v)) = 2*b*(rootAction g t₀ t (a (z v)) / (2*b))
    exact (mul_div_cancel₀ _ (show 2*b ≠ 0 by have := Real.sqrt_pos.2 ht; positivity)).symm
  have hj := endpoint_jet hz ho hx hf he hy (2*b) hl
  refine directional_variations ht E f h₀ F P Q hF hP hQ ?_ ?_ hj.2.1 hj.2.2
  · exact fun r hr v h => ⟨(hd r hr v h).1.hasDerivAt,(hd r hr v h).2.hasDerivAt⟩
  · intro r hr
    obtain ⟨hc,U',e,hu,hy',hx',hd'⟩ := hw r hr
    have hm : ∀ᶠ v in 𝓝 (0:ℝ), HasDerivAt (fun w => F w r) (P v r) v := by
      filter_upwards [Icc_mem_nhds h₀.1 h₀.2] with v h
      exact (hd r ⟨hr.1.le,hr.2⟩ v h).1.hasDerivAt
    exact (pointwise_jet hc r (fun v => velocity (a (z v)) J r) U' hu e hy' hx' hd').derivatives
      hm (hd r ⟨hr.1.le,hr.2⟩ 0 (mem_Icc_of_Ioo h₀)).2.hasDerivAt

theorem support_at_of_family (hm : Closed M) (hg : IsFlow g (Ico 0 T))
    (hd : RegularDomain T t₀ p t x) (ha : Admissible g t₀ p t x γ)
    (hmin : action g t₀ t γ = leastAction g t₀ p t x)
    {U : Set M} (ho : IsOpen U) (hx : x ∈ U) {C : ℝ}
    (c : M → ℝ → M) (E : ∀ s, Frame M (γ s))
    (hbase : c x = fun r : ℝ => γ (r^2))
    (he : ∀ i, Transported g t₀ t γ (fun s => E s i)) :
    let τ := backwardTime t₀ t
    let I := Icc 0 τ
    let X := velocity γ I
    let f := variedLength g t₀ t c
    (∀ z ∈ U, ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (c z) (Icc 0 (Real.sqrt τ)) ∧
      c z 0 = p ∧ c z (Real.sqrt τ) = z) →
    orthonormal (g t) (γ τ) (E τ) →
    ScalarOn M U f →
    (∀ z ∈ U, ∀ v : Tangent M z, |hess (g t) f z v v| ≤ C * (g t).g z v v) →
    (∀ i, ∃ z, VariationAlong g t₀ t γ (fun s => E s i) c z) →
    ∃ F : M → ℝ, ScalarOn M U F ∧ F x = ordinary g t₀ p t x ∧
      (∀ z ∈ U, ordinary g t₀ p t z ≤ F z) ∧
      (∀ z ∈ U, ∀ v : Tangent M z, |hess (g t) F z v v| ≤ C * (g t).g z v v) ∧
      gradient (g t) F (γ τ) = X τ ∧ TraceFormula g t₀ t γ F ∧
      2 * laplacian (g t) F x ≤ speedSq (g t) γ I τ - scalar (g t) x +
        (M.dim - ordinary g t₀ p t x) / τ := by
  intro τ I X f hc hb hf hC hv
  have hy : γ τ ∈ U := ha.2.1.symm ▸ hx
  have heq (i : Fin M.dim) := (hv i).choose_spec.integrals (sub_pos.mpr hd.2.1) ho hy hf
  exact support_at_of_variations hm hg hd ha hmin ho hx c E hbase he hc hb hf hC
    (fun i => (heq i).1) (fun i => (heq i).2)

open ConnectionTimeDerivative
theorem rate_opposite (h : RiemannianMetric M) (y : M) (u v : Tangent M y) :
    rate h (fun z a b => -2 * ricci h z a b) y u v =
      -symbolRate h (fun z a b => 2 * ricci h z a b) y u v := by
  apply metric_ext h
  intro i
  unfold symbolRate rate
  rw [map_neg, sharp_basis, sharp_basis]
  simp only [ConnectionTimeDerivative.cov,neg_mul,d_neg]
  ring

theorem spatial_christoffel (h : RiemannianMetric M) (y : M) (Y W : Tangent M y)
    (i : Fin M.dim) :
    d (fun z => components y z
      (nabla h (Geometry.extend y Y) (Geometry.extend y Y) z) i) y W =
      components y y (christoffelDerivative h y W Y) i := by
  have ho := isOpen_extChartAt_source (I := M.model) y
  have hy := mem_extChartAt_source (I := M.model) y
  have e := covectorD_eval h ho hy (coframe_smooth i) (extend_smooth y W)
    (nabla_smooth h ho (extend_smooth y Y) (extend_smooth y Y))
  rw [center_covector] at e
  simp only [dualD,nabla,extend_self] at e
  unfold christoffelDerivative christoffelAt components
  rw [map_sub]
  erw [Pi.sub_apply]
  exact sub_eq_iff_eq_add.mp e.symm |>.trans (by
    rw [sub_eq_add_neg,add_comm]
    rfl)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem along_root_christoffel {s b : ℝ} (hg : IsFlow g (Ico 0 T))
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    (hs : s ∈ Icc 0 b) (ht : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T)
    (Y : Tangent M (c s)) (i : Fin M.dim) :
    let y := c s
    let W := velocity c (Icc 0 b) s
    let h := g (t₀-s^2)
    let e := Geometry.extend y Y
    HasDerivWithinAt (fun r => components y (c r) (nabla (g (t₀-r^2)) e e (c r)) i)
      (components y y (christoffelDerivative h y W Y +
        (2*s) • symbolRate h (fun z a b => 2 * ricci h z a b) y Y Y) i)
      (Icc 0 b) s := by
  intro y W h e
  let F := fun t z => components y z (nabla (g t) e e z) i
  let S := (extChartAt M.model y).source
  have ho : IsOpen S := isOpen_extChartAt_source y
  have hy : y ∈ S := mem_extChartAt_source _
  have hf := connectionSmooth (convex_Ico _ _) hg.1 ho (extend_smooth y Y) (extend_smooth y Y) y i
  have hr := extendRate (convex_Ico _ _) hg.1 (ht s hs) (hg.2 _ (ht s hs)) y Y Y
  rw [rate_opposite] at hr
  let L := (ContinuousLinearMap.proj i : Model M →L[ℝ] ℝ).comp
    (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model y) y)
  let R := symbolRate h (fun z a b => 2 * ricci h z a b) y Y Y
  have hb : HasDerivWithinAt (fun t => F t y) (L (-R)) (Ico 0 T) (t₀-s^2) := by
    unfold F nabla e
    simp only [extend_self]
    let L₀ : Model M →L[ℝ] ℝ := L
    have h₀ : HasDerivWithinAt (fun t => (show Model M from christoffelAt (g t) y Y Y))
        (show Model M from -R) (Ico 0 T) (t₀-s^2) := hr
    exact L₀.hasFDerivAt.comp_hasDerivWithinAt _ h₀
  have hd := along_root_chain (F := F) hc hs ht (ho.inter ho) ⟨hy,hy⟩ hf hb
  have he : d (F (t₀-s^2)) (c s) W = components y y (christoffelDerivative h y W Y) i :=
    spatial_christoffel h y Y W i
  apply hd.congr_deriv
  rw [he,map_neg,mul_neg,sub_neg_eq_add]
  unfold components
  rw [map_add,map_smul]
  rfl

/-- Symmetric quadratic expressions in moving chart components. -/
theorem moving_square {n : ℕ} {s b : ℝ} {J : Set ℝ}
    (A : ℝ → Fin n → Fin n → ℝ) {V : ℝ → Fin n → ℝ} {D : Fin n → ℝ}
    (hu : UniqueDiffWithinAt ℝ J s)
    (ha : ∀ i j, DifferentiableWithinAt ℝ (fun r => A r i j) J s)
    (hs : ∀ i j, A s i j = A s j i)
    (hv : HasDerivWithinAt V D J s)
    (hb : HasDerivWithinAt (fun r => ∑ i, (∑ j, A r i j * V s j) * V s i) b J s) :
    HasDerivWithinAt (fun r => ∑ i, (∑ j, A r i j * V r j) * V r i)
      (b + 2 * ∑ i, (∑ j, A s i j * V s j) * D i) J s := by
  let B := fun r i => ∑ j, A r i j * V r j
  let C := fun r j => ∑ i, A r i j * V s i
  have swap (r) (z : Fin n → ℝ) :
      (∑ i, (∑ j, A r i j * z j) * V s i) = ∑ j, C r j * z j := by
    simp only [C,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_right_comm _ _ _
  have hd (j) : DifferentiableWithinAt ℝ (fun r => C r j) J s :=
    (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ =>
      (ha i j).hasDerivWithinAt.mul_const (V s i)).differentiableWithinAt
  simp_rw [swap] at hb
  have h := varying (A := C) hu hd hv hb
  have he : C s = B s := by
    funext j
    exact Finset.sum_congr rfl fun i _ => congrArg (· * V s i) (hs i j)
  rw [he] at h
  have hf (i) : DifferentiableWithinAt ℝ (fun r => B r i) J s :=
    (HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ =>
      (ha i j).hasDerivWithinAt.mul (hasDerivWithinAt_pi.mp hv j)).differentiableWithinAt
  have h' := varying (A := B) hu hf hv (h.congr
    (fun r _ => swap r (V r)) (swap s (V s)))
  apply h'.congr_deriv
  rw [add_assoc,← two_mul]

def chartSymbol (h : RiemannianMetric M) (a z : M) (k i j : Fin M.dim) :=
  components a z (nabla h (coordField a i) (coordField a j) z) k

theorem chartSymbol_eval (h : RiemannianMetric M) (a z : M)
    (hz : z ∈ (extChartAt M.model a).source) (k : Fin M.dim) (p q : Tangent M a) :
    (∑ i, (∑ j, chartSymbol h a z k i j * components a a q j) * components a a p i) =
      components a z (nabla h (Geometry.extend a p) (Geometry.extend a q) z) k := by
  let α := coframe a k z
  have ho := isOpen_extChartAt_source (I := M.model) a
  let B := fun u => α.comp (leviLinear h (diff_of_smooth ho hz (extend_smooth a u)))
  have swap (u v : Tangent M a) : B u (Geometry.extend a v z) = B v (Geometry.extend a u z) :=
    congrArg α (sub_eq_zero.mp ((torsionFree M h _ ho _ _
      (extend_smooth a v) (extend_smooth a u) z hz).trans (bracket_extend a v u z hz)))
  have exp (u v : Tangent M a) :
      (∑ i, B u (coordField a i z) * components a a v i) = B u (Geometry.extend a v z) := by
    have e : components a z (Geometry.extend a v z) = components a a v :=
      ((isInvertible_mfderiv_extChartAt hz).inverse_apply_eq.mp rfl).symm
    rw [← e]
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using
      congrArg (B u) (decompose hz (Geometry.extend a v z))
  refine Eq.trans ?_ (exp q p)
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  refine Eq.trans ?_ ((exp (basis a i) q).trans (swap _ _))
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (· * components a a q j) (swap (basis a j) (basis a i))

set_option backward.isDefEq.respectTransparency false in
theorem chartSymbol_diff {s b : ℝ} (hg : IsFlow g (Ico 0 T))
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    (hs : s ∈ Icc 0 b) (ht : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T)
    (i j k : Fin M.dim) :
    DifferentiableWithinAt ℝ (fun r => chartSymbol (g (t₀-r^2)) (c s) (c r) k i j)
      (Icc 0 b) s := by
  let y := c s
  let F := fun t z => chartSymbol (g t) y z k i j
  have ho := isOpen_extChartAt_source (I := M.model) y
  have hy := mem_extChartAt_source (I := M.model) y
  have hf := connectionSmooth (convex_Ico _ _) hg.1 ho (extend_smooth y (basis y i))
    (extend_smooth y (basis y j)) y k
  let L : Model M →L[ℝ] ℝ := (ContinuousLinearMap.proj k : Model M →L[ℝ] ℝ).comp
    (mfderiv M.model 𝓘(ℝ, Model M) (extChartAt M.model y) y)
  have hr := extendRate (convex_Ico _ _) hg.1 (ht s hs) (hg.2 _ (ht s hs)) y (basis y i) (basis y j)
  have hb : DifferentiableWithinAt ℝ (fun t => F t y) (Ico 0 T) (t₀-s^2) := by
    unfold F chartSymbol nabla coordField
    simp only [extend_self]
    exact (L.hasFDerivAt.comp_hasDerivWithinAt _ hr).differentiableWithinAt
  exact (along_root_chain (F := F) hc hs ht (ho.inter ho) ⟨hy,hy⟩ hf
    hb.hasDerivWithinAt).differentiableWithinAt

set_option maxHeartbeats 1200000 in
theorem acceleration_deriv {s b : ℝ} (hg : IsFlow g (Ico 0 T))
    (hc : ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ c (Icc 0 b))
    (hb : 0 < b) (hs : s ∈ Icc 0 b) (ht : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T)
    (Y : ∀ r, Tangent M (c r)) (U : Tangent M (c s))
    (hy : HasDerivWithinAt (fun r => components (c s) (c r) (Y r))
      (components (c s) (c s) U) (Icc 0 b) s) (k : Fin M.dim) :
    let y := c s
    let W := velocity c (Icc 0 b) s
    let h := g (t₀-s^2)
    let A := fun r => chartSymbol (g (t₀-r^2)) y (c r) k
    let V := fun r => components y (c r) (Y r)
    HasDerivWithinAt (fun r => -(∑ i, (∑ j, A r i j * V r j) * V r i))
      (components y y (mixedAcceleration h y (Y s) W U s) k) (Icc 0 b) s := by
  intro y W h A V
  have ho := isOpen_extChartAt_source (I := M.model) y
  have hx := mem_extChartAt_source (I := M.model) y
  have he := hc.continuousOn s hs (ho.mem_nhds hx)
  have h₀ := along_root_christoffel hg hc hs ht (Y s) k
  let R := symbolRate h (fun z a b => 2 * ricci h z a b) y (Y s) (Y s)
  let B := christoffelDerivative h y W (Y s)
  have h₁ : HasDerivWithinAt (fun r => ∑ i, (∑ j, A r i j * V s j) * V s i)
      (components y y (B + (2*s) • R) k) (Icc 0 b) s := by
    apply h₀.congr_of_eventuallyEq_of_mem _ hs
    filter_upwards [he] with r hr
    exact chartSymbol_eval _ _ _ hr _ _ _
  have hsym (i j) : A s i j = A s j i :=
    congrArg (coframe y k y) (coordinate_nabla_swap h (basis y i) (basis y j)).self_of_nhds
  have hd := moving_square A (V := V) (uniqueDiffOn_Icc hb s hs)
    (fun i j => chartSymbol_diff hg hc hs ht i j k) hsym hy h₁
  have eq : (∑ i, (∑ j, A s i j * V s j) * components y y U i) =
      components y y (christoffelAt h y (Y s) U) k := by
    refine (chartSymbol_eval h y y hx k U (Y s)).trans ?_
    unfold nabla christoffelAt
    rw [extend_self,coordinate_symmetry h y U (Y s)]
  apply hd.neg.congr_deriv
  rw [eq]
  change -(coframe y k y (B + (2*s) • R) + 2*coframe y k y (christoffelAt h y (Y s) U)) =
    coframe y k y (-B - (2:ℝ) • christoffelAt h y (Y s) U - (2*s) • R)
  simp only [map_add,map_sub,map_smul,map_neg,smul_eq_mul]
  ring

theorem scaled_transport_deriv {b s : ℝ} (hs : s ∈ Icc 0 b)
    (V : ∀ r, Tangent M (c r))
    (hv : fieldEquation c b (fun r => g (t₀-r^2)) (rootRate g t₀ c) V (Icc 0 b)) :
    let y := c s
    let W := velocity c (Icc 0 b) s
    let h := g (t₀-s^2)
    let Y := fun r => (r/b) • V r
    let U := rootD h y (V s) s b - christoffelAt h y (Y s) W
    HasDerivWithinAt (fun r => components y (c r) (Y r))
      (components y y U) (Icc 0 b) s := by
  intro y W h Y U
  let R := raiseEnd h (ricciForm h) y
  let L := leviLinear h (diff_extend W)
  have e : Geometry.leviCivita h (Geometry.extend y (V s)) y W = L (V s) :=
    coordinate_symmetry h y W (V s)
  have hd : HasDerivWithinAt (fun r => components y (c r) (V r))
      (components y y ((-2*s) • R (V s) - Geometry.leviCivita h (Geometry.extend y (V s)) y W))
      (Icc 0 b) s := hv s hs
  rw [e] at hd
  have hk : HasDerivAt (fun r => r/b) b⁻¹ s := by
    simpa using (hasDerivAt_id' s).div_const b
  have h₁ := hk.hasDerivWithinAt.smul hd
  have he : U = (s/b) • ((-2*s) • R (V s) - L (V s)) + b⁻¹ • V s := by
    change b⁻¹ • V s - (2*s) • R ((s/b) • V s) - L ((s/b) • V s) = _
    rw [map_smul,map_smul,smul_sub,neg_mul,neg_smul,smul_neg,smul_comm (s/b) (2*s)]
    module
  rw [he]
  simp only [components,Y,map_smul,map_add,add_comm] at h₁ ⊢
  exact h₁

section Partials
variable {b s v : ℝ}

def strip (b : ℝ) := (univ : Set ℝ) ×ˢ Icc 0 b
def dv (b : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  fderivWithin ℝ F (strip b) p (1,0)
def dr (b : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :=
  fderivWithin ℝ F (strip b) p (0,1)

theorem strip_unique (hb : 0 < b) : UniqueDiffOn ℝ (strip b) :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Icc hb)

theorem dv_smooth {F : ℝ × ℝ → ℝ} (hb : 0 < b) (hs : s ∈ Icc 0 b)
    (hf : ContDiffWithinAt ℝ ∞ F (strip b) (v,s)) :
    ContDiffWithinAt ℝ ∞ (dv b F) (strip b) (v,s) :=
  (hf.fderivWithin_right (m := ∞) (strip_unique hb) (by simp)
    ⟨mem_univ _,hs⟩).clm_apply contDiffWithinAt_const

theorem dr_derivative {F : ℝ × ℝ → ℝ} (_hs : s ∈ Icc 0 b)
    (hf : ContDiffWithinAt ℝ ∞ F (strip b) (v,s)) :
    HasDerivWithinAt (fun r => F (v,r)) (dr b F (v,s)) (Icc 0 b) s :=
  (hf.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt s
    (((hasDerivAt_const s v).prodMk (hasDerivAt_id' s)).hasDerivWithinAt)
    (by intro r hr; exact ⟨mem_univ _,hr⟩)

private theorem evalPartial {G : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ} {S : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    (h : ContDiffWithinAt ℝ 1 G S q) (v : ℝ × ℝ) :
    HasFDerivWithinAt (fun p => G p v) ((fderivWithin ℝ G S q).flip v) S q := by
  simpa using (h.differentiableWithinAt (by simp)).hasFDerivWithinAt.clm_apply
    (hasFDerivWithinAt_const v q S)


theorem commute_partials {F : ℝ × ℝ → ℝ} (hb : 0 < b) (hs : s ∈ Icc 0 b)
    (hf : ContDiffWithinAt ℝ 2 F (strip b) (v,s)) :
    HasDerivAt (fun u => dr b F (u,s)) (dr b (dv b F) (v,s)) v := by
  have hu := strip_unique hb
  have hm : (v,s) ∈ strip b := ⟨mem_univ _,hs⟩
  have hcl : (v,s) ∈ closure (interior (strip b)) := by
    unfold strip
    rw [((show Convex ℝ (Set.univ : Set ℝ) from convex_univ).prod (convex_Icc (0:ℝ) b)).closure_interior_eq_closure_of_nonempty_interior
      (by rw [interior_prod_eq,interior_univ,interior_Icc]; exact univ_nonempty.prod (nonempty_Ioo.mpr hb))]
    exact subset_closure hm
  have symm := hf.isSymmSndFDerivWithinAt (by simp) hu hcl hm
  have hd := hf.fderivWithin_right (m := 1) hu (by norm_num) hm
  have he := (evalPartial hd (0,1)).comp_hasDerivAt v
    ((hasDerivAt_id' v).prodMk (hasDerivAt_const v s))
    (by filter_upwards with _; exact ⟨mem_univ _,hs⟩)
  apply he.congr_deriv
  unfold dr dv
  rw [(evalPartial hd (1,0)).fderivWithin (hu _ hm),ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.flip_apply,symm.eq]

end Partials

theorem mixed_jet {b s u w : ℝ} {F : ℝ × ℝ → ℝ} (hb : 0 < b) (hs : s ∈ Icc 0 b)
    (hf : ContDiffWithinAt ℝ ∞ F (strip b) (0,s))
    (h₁ : HasDerivWithinAt (fun r => dv b F (0,r)) u (Icc 0 b) s)
    (h₂ : HasDerivWithinAt (fun r => dv b (dv b F) (0,r)) w (Icc 0 b) s) :
    Jet (fun v => dr b F (v,s)) u w := by
  have ht : Tendsto (fun v : ℝ => (v,s)) (𝓝 0) (𝓝[strip b] (0,s)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.prodMk_nhds tendsto_const_nhds,
      Eventually.of_forall fun _ => ⟨mem_univ _,hs⟩⟩
  have hj := ht.eventually (((hf.of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)).filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
  have hd := hj.mono fun v h => commute_partials hb hs h
  have h0 := dv_smooth hb hs hf
  have hu := uniqueDiffOn_Icc hb s hs
  refine ⟨hd.mono fun _ h => h.differentiableAt,hd.self_of_nhds.congr_deriv ?_,?_⟩
  · exact (dr_derivative hs h0).derivWithin hu |>.symm.trans (h₁.derivWithin hu)
  have he := (dr_derivative hs (dv_smooth hb hs h0)).derivWithin hu
  exact ((commute_partials hb hs (h0.of_le (by simp))).congr_deriv (he.symm.trans (h₂.derivWithin hu))).congr_of_eventuallyEq
    (hd.mono fun _ h => h.deriv)

section Slice
variable {b v s : ℝ} {F : ℝ × ℝ → ℝ}

theorem slice_tendsto (hs : s ∈ Icc 0 b) :
    Tendsto (fun u : ℝ => (u,s)) (𝓝 v) (𝓝[strip b] (v,s)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_id.prodMk_nhds tendsto_const_nhds,
    Eventually.of_forall fun _ => ⟨mem_univ _,hs⟩⟩

theorem dv_derivative (hs : s ∈ Icc 0 b)
    (hf : ContDiffWithinAt ℝ 1 F (strip b) (v,s)) :
    HasDerivAt (fun u => F (u,s)) (dv b F (v,s)) v :=
  (hf.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivAt v
    ((hasDerivAt_id' v).prodMk (hasDerivAt_const v s))
    (by filter_upwards with u; exact ⟨mem_univ _,hs⟩)

theorem dv_twice (hb : 0 < b) (hs : s ∈ Icc 0 b)
    (hf : ContDiffWithinAt ℝ 2 F (strip b) (v,s)) :
    HasDerivAt (fun u => F (u,s)) (dv b F (v,s)) v ∧
    HasDerivAt (deriv (fun u => F (u,s))) (dv b (dv b F) (v,s)) v ∧
    ContinuousWithinAt (dv b F) (strip b) (v,s) ∧
    ContinuousWithinAt (dv b (dv b F)) (strip b) (v,s) := by
  have hd : ContDiffWithinAt ℝ 1 (dv b F) (strip b) (v,s) :=
    (hf.fderivWithin_right (m := 1) (strip_unique hb) (by norm_num)
      ⟨mem_univ _,hs⟩).clm_apply contDiffWithinAt_const
  have hd' : ContDiffWithinAt ℝ 0 (dv b (dv b F)) (strip b) (v,s) :=
    (hd.fderivWithin_right (m := 0) (strip_unique hb) (by simp)
      ⟨mem_univ _,hs⟩).clm_apply contDiffWithinAt_const
  have h1 := hf.of_le (show (1 : ℕ∞ω) ≤ 2 by norm_num)
  refine ⟨dv_derivative hs h1,?_,hd.continuousWithinAt,hd'.continuousWithinAt⟩
  apply (dv_derivative hs hd).congr_of_eventuallyEq
  filter_upwards [(slice_tendsto (v := v) hs).eventually ((h1.eventually (by simp)).filter_mono (nhdsWithin_mono _ (subset_insert _ _)))] with u hu
  exact (dv_derivative hs hu).deriv

end Slice

open IndexGeometry.GEO12.LengthAddition (RadialJet)

set_option backward.isDefEq.respectTransparency false in
theorem straight_of_jet {h : RiemannianMetric M} {w : Tangent M x}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) M.model ∞ c 0)
    (he : c 0 = x) (hj : RadialJet h x w c) :
    StraightAt h c ∧ (he ▸ velocity c univ 0 : Tangent M x) = w := by
  subst x
  let y := c 0
  let e := extChartAt M.model y
  have hy : c 0 ∈ e.source := mem_extChartAt_source _
  have hd : ∀ᶠ v in 𝓝 (0:ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) M.model c v :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp
      (hc.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp))).mono fun v hv => hv.mdifferentiableAt (by simp)
  have hq : (fun v => components y (c v) (velocity c univ v)) =ᶠ[𝓝 0] deriv (e ∘ c) := by
    filter_upwards [hd,hc.continuousAt ((isOpen_extChartAt_source y).mem_nhds hy)] with v hv he
    have h₁ : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (c v) :=
      mdifferentiableAt_extChartAt (by simpa using he)
    have eq := mfderiv_comp v h₁ hv
    rw [mfderiv_eq_fderiv] at eq
    unfold velocity components
    rw [mfderivWithin_univ]
    exact congrArg (fun L => L (1:ℝ)) eq.symm
  obtain ⟨h₁,h₂⟩ := hj y hy
  have hw : velocity c univ 0 = w := by
    have eq : components y y (velocity c univ 0) = components y y w :=
      hq.self_of_nhds.trans h₁.deriv
    exact (extend_self y _).symm.trans ((congrArg
      (mfderiv M.model 𝓘(ℝ, Model M) e y).inverse eq).trans (extend_self y _))
  refine ⟨⟨hd,?_⟩,hw⟩
  apply (h₂.congr_of_eventuallyEq hq).congr_deriv
  rw [hw]
  change _ = (mfderiv M.model 𝓘(ℝ, Model M) e y) (-_)
  rw [map_neg]
  congr 1
  funext k
  have hh := chartSymbol_eval h y y hy k w w
  rw [nabla,extend_self] at hh
  exact hh

theorem radial_coordinate {h : RiemannianMetric M} {w : Tangent M x}
    (hc : ContMDiffAt 𝓘(ℝ, ℝ) M.model ∞ c 0) (he : c 0 = x)
    (hj : RadialJet h x w c) {a : M} (ha : x ∈ (extChartAt M.model a).source) (k : Fin M.dim) :
    let F := fun v => extChartAt M.model a (c v) k
    HasDerivAt F (components a x w k) 0 ∧
      HasDerivAt (deriv F) (-(LengthAddition.gamma h a x (components a x w) k)) 0 := by
  intro F
  obtain ⟨h₁,h₂⟩ := hj a ha
  let L := (ContinuousLinearMap.proj k : Model M →L[ℝ] ℝ)
  refine ⟨L.hasFDerivAt.comp_hasDerivAt _ h₁,?_⟩
  have hd := L.hasFDerivAt.comp_hasDerivAt _ h₂
  have hq : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model a) (c 0) :=
    contMDiffAt_extChartAt' (by simpa [he] using ha)
  have hm : ContDiffAt ℝ 1 (extChartAt M.model a ∘ c) 0 :=
    (contMDiffAt_iff_contDiffAt.mp (hq.comp 0 hc)).of_le (by simp)
  apply hd.congr_of_eventuallyEq
  filter_upwards [hm.eventually (by simp)] with v hv
  exact (L.hasFDerivAt.comp_hasDerivAt v (hv.differentiableAt (by simp)).hasDerivAt).deriv

section Surface
variable {b s : ℝ} {a : ℝ → ℝ → M}

def coordSurface (a : ℝ → ℝ → M) (y : M) (k : Fin M.dim) (p : ℝ × ℝ) :=
  extChartAt M.model y (a p.1 p.2) k

def smoothSlice (a : ℝ → ℝ → M) (b : ℝ) : Prop :=
  ∀ r ∈ Icc 0 b, ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) M.model ∞
    (fun p : ℝ × ℝ => a p.1 p.2) (strip b) (0,r)

theorem smoothSlice.curve (ha : smoothSlice a b) (hs : s ∈ Icc 0 b) :
    ContMDiffAt 𝓘(ℝ, ℝ) M.model ∞ (fun v => a v s) 0 := by
  have h : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun v : ℝ => (v,s)) 0 :=
    (show ContDiffAt ℝ ∞ (fun v : ℝ => (v,s)) 0 by fun_prop).contMDiffAt
  exact ((ha s hs).comp (0:ℝ) (h.contMDiffWithinAt (s := univ))
    (by intro v _; exact ⟨mem_univ _,hs⟩)).contMDiffAt univ_mem

theorem smoothSlice.coord (ha : smoothSlice a b) (hs : s ∈ Icc 0 b)
    {y : M} (hy : a 0 s ∈ (extChartAt M.model y).source) (k : Fin M.dim) :
    ContDiffWithinAt ℝ ∞ (coordSurface a y k) (strip b) (0,s) := by
  have he : ContMDiffAt M.model 𝓘(ℝ, Model M) ∞ (extChartAt M.model y) (a 0 s) :=
    contMDiffAt_extChartAt' (by simpa using hy)
  exact contDiffWithinAt_pi.mp (contMDiffWithinAt_iff_contDiffWithinAt.mp
    (he.comp_contMDiffWithinAt (0,s) (ha s hs))) k

set_option backward.isDefEq.respectTransparency false in
theorem smoothSlice.velocity (ha : smoothSlice a b) (hb : 0 < b) (hs : s ∈ Icc 0 b)
    (hc : ∀ᶠ v in 𝓝 (0:ℝ), ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (a v) (Icc 0 b))
    (k : Fin M.dim) :
    let y := a 0 s
    (fun v => components y (a v s) (Geometry.velocity (a v) (Icc 0 b) s) k) =ᶠ[𝓝 0]
      fun v => dr b (coordSurface a y k) (v,s) := by
  intro y
  let F := coordSurface a y k
  let e := extChartAt M.model y
  have h0 : a 0 s ∈ e.source := mem_extChartAt_source y
  have hf : ContDiffWithinAt ℝ 1 F (strip b) (0,s) := (ha.coord hs h0 k).of_le (by simp)
  have h₁ := (slice_tendsto (v := 0) hs).eventually
    ((hf.eventually (by simp)).filter_mono (nhdsWithin_mono _ (subset_insert _ _)))
  have h₂ := (ha.curve hs).continuousAt ((isOpen_extChartAt_source y).mem_nhds h0)
  filter_upwards [h₁,h₂,hc] with v hv he hd
  have hq : MDifferentiableAt M.model 𝓘(ℝ, Model M) e (a v s) :=
    mdifferentiableAt_extChartAt (by simpa using he)
  have h₃ : HasDerivWithinAt (e ∘ a v)
      (components y (a v s) (Geometry.velocity (a v) (Icc 0 b) s)) (Icc 0 b) s :=
    (hq.hasMFDerivAt.comp_hasMFDerivWithinAt s
      ((hd.mdifferentiableOn (by simp) s hs).hasMFDerivWithinAt)).hasFDerivWithinAt.hasDerivWithinAt
  have h₄ : HasDerivWithinAt (fun r => F (v,r)) (dr b F (v,s)) (Icc 0 b) s :=
    (hv.differentiableWithinAt (by simp)).hasFDerivWithinAt.comp_hasDerivWithinAt s
      (((hasDerivAt_const s v).prodMk (hasDerivAt_id' s)).hasDerivWithinAt)
      (by intro r hr; exact ⟨mem_univ _,hr⟩)
  have hu := uniqueDiffOn_Icc hb s hs
  exact ((hasDerivWithinAt_pi.mp h₃ k).derivWithin hu).symm.trans (h₄.derivWithin hu)
end Surface

set_option maxHeartbeats 1600000 in
theorem surface_data {a : ℝ → ℝ → M} {b s : ℝ}
    (hg : IsFlow g (Ico 0 T)) (hb : 0 < b)
    (ht : ∀ r ∈ Icc 0 b, t₀-r^2 ∈ Ico 0 T)
    (ha : smoothSlice a b)
    (hc : ∀ᶠ v in 𝓝 (0:ℝ), ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (a v) (Icc 0 b))
    (he : a 0 = c) (V : ∀ r, Tangent M (c r))
    (hv : LengthFamily.Transport g t₀ b c V)
    (hj : ∀ r ∈ Icc 0 b, RadialJet (g (t₀-r^2)) (c r) ((r/b) • V r) (fun v => a v r))
    (hs : s ∈ Icc 0 b) :
    let y := fun v => a v s
    let W := fun v => velocity (a v) (Icc 0 b) s
    let h := g (t₀ - s^2)
    let Y := velocity y univ 0
    StraightAt h y ∧
    ∃ (U : Tangent M (y 0)) (e : y 0 = c s),
      FieldJet (c := y) W U (mixedAcceleration h (y 0) Y (W 0) U s) ∧
      (e ▸ Y : Tangent M (c s)) = (s/b) • V s ∧
      (e ▸ W 0 : Tangent M (c s)) = velocity c (Icc 0 b) s ∧
      (e ▸ (U + christoffelAt h (y 0) Y (W 0)) : Tangent M (c s)) =
        rootD h (c s) (V s) s b := by
  subst c
  intro y W h Y
  let x := a 0 s
  let Z := fun r => (r/b) • V r
  let U := rootD h x (V s) s b - christoffelAt h x (Z s) (W 0)
  obtain ⟨hy,hY⟩ := straight_of_jet (ha.curve hs) rfl (hj s hs)
  change Y = Z s at hY
  refine ⟨hy,U,rfl,?_,hY,rfl,?_⟩
  · rw [hY]
    intro k
    let F := coordSurface a x k
    have hm : a 0 s ∈ (extChartAt M.model x).source := mem_extChartAt_source x
    have hd : HasDerivWithinAt (fun r => components x (a 0 r) (Z r))
        (components x x U) (Icc 0 b) s :=
      scaled_transport_deriv (g := g) (t₀ := t₀) (c := a 0) hs V hv
    have hd' := acceleration_deriv hg hc.self_of_nhds hb hs ht Z U hd k
    have eq : ∀ᶠ r in 𝓝[Icc 0 b] s, dv b F (0,r) = components x (a 0 r) (Z r) k ∧
        dv b (dv b F) (0,r) =
          -(LengthAddition.gamma (g (t₀-r^2)) x (a 0 r) (components x (a 0 r) (Z r)) k) := by
      filter_upwards [self_mem_nhdsWithin, hc.self_of_nhds.continuousOn s hs
        ((isOpen_extChartAt_source x).mem_nhds hm)] with r hr hx
      have hf : ContDiffWithinAt ℝ 2 F (strip b) (0,r) :=
        (ha.coord hr hx k).of_le (by simp)
      obtain ⟨d₁,d₂,_⟩ := dv_twice hb hr hf
      obtain ⟨p₁,p₂⟩ := radial_coordinate (ha.curve hr) rfl (hj r hr) hx k
      exact ⟨d₁.unique p₁,d₂.unique p₂⟩
    have h₁ := (hasDerivWithinAt_pi.mp hd k).congr_of_eventuallyEq_of_mem
      (eq.mono fun _ e => e.1) hs
    have h₂ := hd'.congr_of_eventuallyEq_of_mem
      (show (fun r => dv b (dv b F) (0,r)) =ᶠ[𝓝[Icc 0 b] s] _ from eq.mono fun _ e => e.2) hs
    exact (mixed_jet hb hs (ha.coord hs hm k) h₁ h₂).congr (ha.velocity hb hs hc k)
  · change U + christoffelAt h x Y (W 0) = rootD h x (V s) s b
    rw [hY]; exact sub_add_cancel _ _

section FamilySmooth
variable {b v s : ℝ} {z : ℝ → M} {U : Set M}

theorem parameter_smooth {n : ℕ∞ω} (hz : ContMDiffAt 𝓘(ℝ, ℝ) M.model n z v) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (M.model.prod 𝓘(ℝ, ℝ)) n
      (fun q : ℝ × ℝ => (z q.1,q.2)) ((z ⁻¹' U) ×ˢ Icc 0 b) (v,s) := by
  have h₁ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) n Prod.fst (v,s) :=
    (show ContDiffAt ℝ n Prod.fst (v,s) by fun_prop).contMDiffAt
  have h₂ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) n Prod.snd (v,s) :=
    (show ContDiffAt ℝ n Prod.snd (v,s) by fun_prop).contMDiffAt
  exact ((hz.comp (v,s) h₁).prodMk h₂).contMDiffWithinAt

theorem parameter_mem (hu : IsOpen U) (hz : ContinuousAt z v) (hv : z v ∈ U) :
    ((z ⁻¹' U) ×ˢ Icc 0 b) ∈ 𝓝[strip b] (v,s) := by
  have h : ∀ᶠ q : ℝ × ℝ in 𝓝 (v,s), z q.1 ∈ U :=
    (hz.comp (continuousAt_fst (p := (v,s)))) (hu.mem_nhds hv)
  filter_upwards [mem_nhdsWithin_of_mem_nhds h,self_mem_nhdsWithin] with q hq hq'
  exact ⟨hq,hq'.2⟩

theorem slice_family {a : M → ℝ → M} (hu : IsOpen U)
    (ha : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞
      (fun q : M × ℝ => a q.1 q.2) (U ×ˢ Icc 0 b))
    (hz : ContMDiffAt 𝓘(ℝ, ℝ) M.model ∞ z 0) (hy : z 0 ∈ U) :
    smoothSlice (fun v => a (z v)) b := by
  intro r hr
  have h := (ha (z 0,r) ⟨hy,hr⟩).comp (0,r)
    (parameter_smooth (s := r) (U := U) (b := b) hz) (by intro q hq; exact ⟨hq.1,hq.2⟩)
  exact h.mono_of_mem_nhdsWithin (parameter_mem hu hz.continuousAt hy)

theorem family_curve {a : M → ℝ → M}
    (ha : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) M.model ∞
      (fun q : M × ℝ => a q.1 q.2) (U ×ˢ Icc 0 b)) {y : M} (hy : y ∈ U) :
    ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (a y) (Icc 0 b) :=
  ha.comp (contMDiffOn_const.prodMk contMDiffOn_id) (by intro r hr; exact ⟨hy,hr⟩)
end FamilySmooth

set_option maxHeartbeats 1000000 in
theorem density_rectangle {U : Set M} {z : ℝ → M} {F : M → ℝ → ℝ} {b : ℝ}
    (hb : 0 < b) (hu : IsOpen U) (hz : ContMDiffAt 𝓘(ℝ, ℝ) M.model ∞ z 0) (hy : z 0 ∈ U)
    (hf : ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : M × ℝ => F q.1 q.2) (U ×ˢ Icc 0 b)) :
    let J := Icc 0 b
    let P := fun v r => deriv (fun w => F (z w) r) v
    let Q := fun v r => deriv (fun w => P w r) v
    ∃ l u, (0:ℝ) ∈ Ioo l u ∧
      (∀ v ∈ Icc l u, ContinuousOn (F (z v)) J) ∧
      ContinuousOn (fun w : ℝ × ℝ => P w.1 w.2) (Icc l u ×ˢ J) ∧
      ContinuousOn (fun w : ℝ × ℝ => Q w.1 w.2) (Icc l u ×ˢ J) ∧
      ∀ r ∈ J, ∀ v ∈ Icc l u, DifferentiableAt ℝ (fun w => F (z w) r) v ∧
        DifferentiableAt ℝ (fun w => P w r) v := by
  intro J P Q
  let G := fun q : ℝ × ℝ => F (z q.1) q.2
  have he : ∀ᶠ v in 𝓝 (0:ℝ), z v ∈ U ∧ ContMDiffAt 𝓘(ℝ, ℝ) M.model 2 z v :=
    Eventually.and (hz.continuousAt (hu.mem_nhds hy) : ∀ᶠ v in 𝓝 (0:ℝ), z v ∈ U)
      ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).mp (hz.of_le (by simp)))
  obtain ⟨l,u,_,hm,hsub⟩ := exists_Icc_mem_subset_of_mem_nhds he
  have h0 : (0:ℝ) ∈ Ioo l u := by
    rw [← interior_Icc]
    exact mem_interior_iff_mem_nhds.mpr hm
  have hd (v : ℝ) (hv : v ∈ Icc l u) (r : ℝ) (hr : r ∈ J) :
      ContDiffWithinAt ℝ 2 G (strip b) (v,r) := by
    obtain ⟨hw,hs⟩ := hsub hv
    have hg := ((hf (z v,r) ⟨hw,hr⟩).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)).comp (v,r)
      (parameter_smooth (s := r) (U := U) (b := b) hs)
      (by intro q hq; exact ⟨hq.1,hq.2⟩)
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp
      (hg.mono_of_mem_nhdsWithin (parameter_mem hu hs.continuousAt hw))
  have hh (v : ℝ) (hv : v ∈ Icc l u) (r : ℝ) (hr : r ∈ J) :=
    dv_twice hb hr (hd v hv r hr)
  have hJ : Icc l u ×ˢ J ⊆ strip b := prod_mono (subset_univ _) Subset.rfl
  refine ⟨l,u,h0,?_,?_,?_,?_⟩
  · intro v hv
    exact hf.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
      (by intro r hr; exact ⟨(hsub hv).1,hr⟩)
  · have hc : ContinuousOn (dv b G) (Icc l u ×ˢ J) :=
      fun q hq => (hh _ hq.1 _ hq.2).2.2.1.mono hJ
    exact hc.congr fun q hq => (hh _ hq.1 _ hq.2).1.deriv
  · have hc : ContinuousOn (dv b (dv b G)) (Icc l u ×ˢ J) :=
      fun q hq => (hh _ hq.1 _ hq.2).2.2.2.mono hJ
    exact hc.congr fun q hq => (hh _ hq.1 _ hq.2).2.1.deriv
  · intro r hr v hv
    exact ⟨(hh v hv r hr).1.differentiableAt,(hh v hv r hr).2.1.differentiableAt⟩

theorem root_time (hd : RegularDomain T t₀ p t x) :
    ∀ r ∈ Icc 0 (Real.sqrt (backwardTime t₀ t)), t₀-r^2 ∈ Ico 0 T := by
  intro r hr
  have ht : 0 < backwardTime t₀ t := sub_pos.mpr hd.2.1
  exact slab_time hd (show r^2 ∈ Icc 0 (backwardTime t₀ t) from
    ⟨sq_nonneg _, (pow_le_pow_left₀ hr.1 hr.2 2).trans_eq (Real.sq_sqrt ht.le)⟩)

set_option maxHeartbeats 1200000 in
theorem variation_of_family (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    {U : Set M} (ho : IsOpen U) (hx : x ∈ U) {a : M → ℝ → M} (E : ∀ s, Tangent M (γ s))
    (V : Fin M.dim → ∀ r : ℝ, Tangent M (γ (r^2))) (i : Fin M.dim) :
    let τ := backwardTime t₀ t
    let b := Real.sqrt τ
    let c := fun r : ℝ => γ (r^2)
    LengthFamily.Transport g t₀ b c (V i) →
    (∀ r ∈ Ioc 0 b, E (r^2) = V i r) →
    LengthFamily.Family g t₀ t b p x U c V a →
    ContMDiffOn (M.model.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : M × ℝ => LengthFamily.densityAt g t₀ b a q.1 q.2) (U ×ˢ Icc 0 b) →
    ∃ z, VariationAlong g t₀ t γ E a z := by
  intro τ b c hv he ha hf
  have ht : 0 < τ := sub_pos.mpr hd.2.1
  have hb : 0 < b := Real.sqrt_pos.mpr ht
  have hsq : b^2 = τ := Real.sq_sqrt ht.le
  obtain ⟨z,hz,hz₀,hj,hjr⟩ := ha.jets i
  have hzU : z 0 ∈ U := hz₀.symm ▸ hx
  have heq : z 0 = γ τ :=
    hz₀.trans ((ha.finish x hx).symm.trans
      ((congrFun ha.center b).trans (congrArg γ hsq)))
  have hje : RadialJet (g t) (γ τ) (E τ) z := by
    rw [← hsq,he b ⟨hb,le_rfl⟩]
    exact hj
  obtain ⟨h₁,h₂⟩ := straight_of_jet hz heq hje
  refine ⟨z,h₁,⟨heq,h₂⟩,density_rectangle (F := LengthFamily.densityAt g t₀ b a)
    hb ho hz hzU hf,?_⟩
  intro r hr
  have hs := slice_family ho ha.smooth hz hzU
  have hc : ∀ᶠ v in 𝓝 (0:ℝ), ContMDiffOn 𝓘(ℝ, ℝ) M.model ∞ (a (z v)) (Icc 0 b) := by
    filter_upwards [hz.continuousAt (ho.mem_nhds hzU)] with v h
    exact family_curve ha.smooth h
  have hbase : a (z 0) = c := by rw [hz₀]; exact ha.center
  dsimp only
  rw [he r hr]
  exact surface_data (a := fun v => a (z v)) hg hb (root_time hd)
    hs hc hbase (V i) hv hjr ⟨hr.1.le,hr.2⟩

theorem frames_from_root (hg : IsFlow g (Ico 0 T)) (hd : RegularDomain T t₀ p t x)
    (hc : SmoothRoot t₀ t γ)
    (V : Fin M.dim → ∀ r : ℝ, Tangent M (γ (r^2))) :
    let τ := backwardTime t₀ t
    let b := Real.sqrt τ
    let c := fun r : ℝ => γ (r^2)
    (∀ i, LengthFamily.Transport g t₀ b c (V i)) →
    (∀ i j, (g t).g (c b) (V i b) (V j b) = if i = j then 1 else 0) →
    ∃ E : ∀ s, Frame M (γ s), (∀ i, Transported g t₀ t γ (fun s => E s i)) ∧
      orthonormal (g t) (γ τ) (E τ) ∧
      ∀ i, ∀ r ∈ Ioc 0 b, E (r^2) i = V i r := by
  intro τ b c hv hB
  have ht : 0 < τ := sub_pos.mpr hd.2.1
  have hsq : b^2 = τ := Real.sq_sqrt ht.le
  have hu (i) := transported_of_root (g := g) (γ := γ) ht (V i) (hv i)
  have hp (i j) : (g t).g (γ τ) (unsquare γ (V i) τ) (unsquare γ (V j) τ) =
      if i = j then 1 else 0 := by
    have hb : 0 ≤ b := Real.sqrt_nonneg _
    rw [← hsq,unsquare_sq _ hb,unsquare_sq _ hb]
    exact hB i j
  obtain ⟨E,he,ho,hE⟩ := frame_of_transported_fields hg hd hc (fun i => unsquare γ (V i)) hu hp
  refine ⟨E,he,ho,fun i r hr => ?_⟩
  have hr' : r^2 ∈ Ioc 0 τ := ⟨pow_pos hr.1 _,(pow_le_pow_left₀ hr.1.le hr.2 2).trans_eq hsq⟩
  exact (hE _ hr' i).trans (unsquare_sq _ hr.1.le)

/- The same transported frame is used in the competitor family and in
the trace identity. All competitors live on the common endpoint domain. -/
set_option maxHeartbeats 1800000 in
theorem support : Specs.IndexGeometry.GEO12.LengthTrace.support := by
  intro M g T t₀ p hm hg t x hd
  obtain ⟨J,U,C,hJ,ht,ho,hx,hC,hf⟩ :=
    LengthFamily.uniformFamily M g T t₀ p t x hm hg hd
  refine ⟨J,U,C,hJ,ht,ho,hx,hC,?_⟩
  intro u hu y hy hd' γ ha hmin τ I
  let b := Real.sqrt τ
  let c := fun r : ℝ => γ (r^2)
  have hτ : 0 < τ := sub_pos.mpr hd'.2.1
  have hb : 0 < b := Real.sqrt_pos.mpr hτ
  have hn : (Ico 0 T).Nontrivial :=
    ⟨u, ⟨hd'.1,hd'.2.1.trans hd'.2.2.1⟩, t₀, ⟨hd'.1.trans hd'.2.1.le,hd'.2.2.1⟩,hd'.2.1.ne⟩
  have hc := (regularity M g T t₀ p u y hm hg hd' γ ha hmin).1
  obtain ⟨B,hB⟩ := exists_on_frame (g u) (c b)
  have hs := root_transport (c := c) (t₀ := t₀) hg hn hb hc
    (show MapsTo (fun r : ℝ => t₀-r^2) (Icc 0 b) (Ico 0 T) from fun _ hr => root_time hd' _ hr)
  choose V hvb hv using fun i => hs (B i)
  have hV (i) : LengthFamily.Transport g t₀ b c (V i) := hv i
  have hpair (i j) : (g u).g (c b) (V i b) (V j b) = if i = j then 1 else 0 := by
    rw [hvb,hvb]
    have e := congrArg (fun A : Matrix (Fin M.dim) (Fin M.dim) ℝ => A i j) hB
    simpa only [gram, Matrix.of_apply, Matrix.one_apply] using e
  obtain ⟨E,he,horth,heq⟩ := frames_from_root hg hd' hc V hV hpair
  obtain ⟨a,ha',hden,hsmooth,hbound⟩ := hf u hu y hy hd' γ ha hmin B hB V hvb hV
  refine support_at_of_family hm hg hd' ha hmin ho hy a E ha'.center he
    (fun z hz => ⟨family_curve ha'.smooth hz,ha'.start z hz,ha'.finish z hz⟩)
    horth hsmooth hbound ?_
  intro i
  exact variation_of_family (γ := γ) hg hd' ho hy (fun s => E s i) V i (hV i) (heq i)
    ha' hden.smooth
end IndexGeometry.GEO12.Support.LengthTrace
