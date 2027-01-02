import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DiskDirichlet
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Isothermal
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.MetricTransport

noncomputable section
open scoped Manifold ContDiff Topology
open MeasureTheory Filter
namespace IndexGeometry.GEO12.Support.Isothermal
open Geometry MapEnergy _root_.IndexGeometry.GEO12.Isothermal Transport.Native
variable {M N : Manifold} {g G : RiemannianMetric M} {U : Set M} {r : M → ℝ}
variable (H : ConformalOn g G U r) {x : M}

include H in
lemma invGram (hx : x ∈ U) :
    (gram G x (basis x))⁻¹ = (r x)⁻¹ • (gram g x (basis x))⁻¹ := by
  have e : gram G x (basis x) = r x • gram g x (basis x) := by
    ext i j
    exact (H.2.2 x hx).2 _ _
  let := invertibleOfNonzero (H.2.2 x hx).1.ne'
  rw [e, Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr (gramPositive g x (basis x)).det_pos.ne'),
    invOf_eq_inv]

include H in
lemma density_eq (n : M.dim = 2) (hx : x ∈ U) (h : RiemannianMetric N)
    (u : M → N) (b : Fin M.dim → Tangent M x) :
    energyDensity G h u x * Real.sqrt (Matrix.of fun i j => G.g x (b i) (b j)).det =
    energyDensity g h u x * Real.sqrt (Matrix.of fun i j => g.g x (b i) (b j)).det := by
  have hp := (H.2.2 x hx).1
  have e : (Matrix.of fun i j => G.g x (b i) (b j)) =
      r x • (Matrix.of fun i j => g.g x (b i) (b j)) := by
    ext i j
    exact (H.2.2 x hx).2 _ _
  have t (B : Tangent M x → Tangent M x → ℝ) :
      traceMetric G x B = (r x)⁻¹ * traceMetric g x B := by
    simp only [traceMetric, invGram H hx, Matrix.smul_apply, smul_eq_mul,
      mul_assoc, Finset.mul_sum]
  rw [e, Matrix.det_smul, Fintype.card_fin, congrArg (fun k : ℕ => r x ^ k) n, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hp.le]
  unfold energyDensity Geometry.hilbertSchmidt
  rw [t, Real.sqrt_mul (inv_nonneg.mpr hp.le), mul_pow, Real.sq_sqrt (inv_nonneg.mpr hp.le)]
  field_simp

theorem energy_eq : energyType := by
  intro M N n g G U r H h u P V hV
  unfold energyIntegral integrateDensity
  apply tsum_congr
  intro i
  let e := extChartAt M.model (P.center i)
  have hs : e '' (P.piece i ∩ V) ⊆ interior (e.symm ⁻¹' U) := by
    rintro _ ⟨y, ⟨hy, hv⟩, rfl⟩
    apply mem_interior_iff_mem_nhds.mpr
    exact (continuousAt_extChartAt_symm' (I := M.model) (P.subordinate i hy)).preimage_mem_nhds
      (H.1.mem_nhds (by rw [e.left_inv (P.subordinate i hy)]; exact hV hv))
  apply lintegral_congr_ae
  apply ae_restrict_of_ae_restrict_of_subset hs
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with z hz
  exact congrArg ENNReal.ofReal (density_eq H n (show e.symm z ∈ U from (interior_subset hz : z ∈ e.symm ⁻¹' U)) h u _)

include H in
lemma metric_deriv (hx : x ∈ U) (v w z : Tangent M x) :
    d (fun y => G.g y (extend x w y) (extend x z y)) x v =
    r x * d (fun y => g.g y (extend x w y) (extend x z y)) x v +
    g.g x w z * d r x v := by
  let f := fun y => g.g y (extend x w y) (extend x z y)
  have he : (fun y => G.g y (extend x w y) (extend x z y)) =ᶠ[𝓝 x] r * f := by
    filter_upwards [H.1.mem_nhds hx] with y hy
    exact (H.2.2 y hy).2 _ _
  have hf : MDifferentiableAt M.model 𝓘(ℝ, ℝ) f x :=
    ((g.smooth _ (isOpen_extChartAt_source x) _ _ (extend_smooth x w) (extend_smooth x z)).contMDiffAt
      ((isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x))).mdifferentiableAt (by simp)
  have hr := (H.2.1.contMDiffAt (H.1.mem_nhds hx)).mdifferentiableAt (by simp)
  have a : d (r * f) x v = r x * d f x v + f x * d r x v :=
    congrArg (fun l : Tangent M x →L[ℝ] ℝ => l v) (mvfderiv_mul hr hf)
  have b : f x = g.g x w z := by simp [f, extend_self]
  rw [b] at a
  unfold d
  rw [he.mfderiv_eq]
  exact a

set_option maxHeartbeats 800000
include H in
lemma koszul_change (hx : x ∈ U) (v w z : Tangent M x) :
    koszul G (extend x w) x v z =
    r x * koszul g (extend x w) x v z +
      (d r x v * g.g x w z + d r x w * g.g x z v - d r x z * g.g x v w) / 2 := by
  simp only [koszul, extend_self, metric_deriv H hx, (H.2.2 x hx).2]
  ring

/-- The trace of the correction to the Koszul formula vanishes in dimension two. -/
lemma cancellation {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (ha : IsUnit A.det) (n : Fintype.card ι = 2) (f : ι → ℝ) (k : ι) :
    (∑ i, ∑ j, A⁻¹ i j * ((f i * A j k + f j * A k i - f k * A j i) / 2)) = 0
    := by
  have a (i l : ι) : ∑ j, A⁻¹ i j * A j l = if i = l then 1 else 0 := by
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ ha, Matrix.one_apply]
  have b (j : ι) : ∑ i, A k i * A⁻¹ i j = if k = j then 1 else 0 := by
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ ha, Matrix.one_apply]
  have c : (∑ i, ∑ j, f j * (A k i * A⁻¹ i j)) = f k := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, b]
  simp_rw [show ∀ i j, A⁻¹ i j * ((f i * A j k + f j * A k i - f k * A j i) / 2) =
    (f i * (A⁻¹ i j * A j k) + f j * (A k i * A⁻¹ i j) - f k * (A⁻¹ i j * A j i)) / 2
    from fun i j => by ring, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [c]
  simp [← Finset.mul_sum, a, n]
  ring

include H in
lemma connection_trace (n : M.dim = 2) (hx : x ∈ U) :
    (∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
      Geometry.leviCivita G (extend x (basis x j)) x (basis x i)) =
    ∑ i, ∑ j, (gram g x (basis x))⁻¹ i j •
      Geometry.leviCivita g (extend x (basis x j)) x (basis x i) := by
  apply metric_ext G x
  intro k
  let b := basis x
  let A := gram g x b
  have c := cancellation A (isUnit_iff_ne_zero.mpr (gramPositive g x b).det_pos.ne')
    ((Fintype.card_fin _).trans n) (fun i => d r x (b i)) k
  have aux (i j : Fin M.dim) :
      G.g x (b k) (Geometry.leviCivita G (extend x (b j)) x (b i)) =
      G.g x (b k) (Geometry.leviCivita g (extend x (b j)) x (b i)) +
      (d r x (b i) * A j k + d r x (b j) * A k i - d r x (b k) * A j i) / 2 := by
    unfold Geometry.leviCivita
    rw [sharp_basis G x _ k, (H.2.2 x hx).2, sharp_basis g x _ k, koszul_change H hx,
      g.symm x (b i) (b j)]
    rfl
  dsimp only [b] at aux
  simp only [map_sum, map_smul, smul_eq_mul, aux, mul_add, Finset.sum_add_distrib]
  exact add_eq_left.mpr c

theorem tension_eq : tensionType := by
  intro M N n g G U r H h u x hx
  have e := congrArg (differential u x) (connection_trace H n hx)
  simp only [map_sum, map_smul] at e
  unfold tension mapHessian
  simp only [invGram H hx, Matrix.smul_apply, smul_eq_mul, mul_smul, smul_sub,
    Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [e]

end IndexGeometry.GEO12.Support.Isothermal
namespace IndexGeometry.GEO12.DiskDirichlet
open P201Specs P201Specs.Elliptic P201Specs.Elliptic.NewtonHessian
open P201.Elliptic.BallSchauderSolvability
open scoped NNReal
open Metric Set

/-- A smooth germ vanishing at zero has extensions of arbitrarily small half-Hölder norm.
Clip the values at scale t using a smooth function equal to the identity near zero.
The Lipschitz bound stays fixed, while the uniform bound tends to zero. -/
lemma small_germ {f : Scalar} (hf : ContDiffOn ℝ ∞ f D) (hz : f 0 = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Scalar, ContDiffOn ℝ ∞ F D ∧ F =ᶠ[𝓝 0] f ∧ holderNormOn (1/2) F D < ε := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ : ℝ → ℝ := fun t => b t * t
  have hs : ContDiff ℝ ∞ φ := b.contDiff.mul contDiff_id
  have hk : HasCompactSupport φ := b.hasCompactSupport.mul_right
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hs.continuous
  have hb := (norm_nonneg _).trans (hB 0)
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hk hs (by simp)
  obtain ⟨J,hJ⟩ := hf.exists_lipschitzOnWith (by simp) (convex_closedBall 0 1)
    (isCompact_closedBall 0 1)
  let L : ℝ := K * (J : ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  have hc : Continuous (fun t : ℝ => t * B + Real.sqrt (2 * (t * B) * L)) := by fun_prop
  have ha := hc.continuousAt (x := 0) |>.eventually (gt_mem_nhds
    (show 0 * B + Real.sqrt (2 * (0 * B) * L) < ε by simpa using hε))
  obtain ⟨t,ht,he⟩ := (eventually_mem_nhdsWithin.and
    (ha.filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).exists
  change 0 < t at ht
  let F : Scalar := fun x => t * φ (f x / t)
  refine ⟨F, contDiffOn_const.mul (hs.comp_contDiffOn (hf.div_const t)), ?_, ?_⟩
  ·
    have h : ContinuousAt (fun x => f x / t) 0 :=
      (hf.continuousOn.continuousAt (closedBall_mem_nhds _ zero_lt_one)).div_const _
    filter_upwards [h.preimage_mem_nhds (show closedBall (0 : ℝ) b.rIn ∈ 𝓝 (f 0 / t) by
      rw [hz, zero_div]; exact closedBall_mem_nhds _ b.rIn_pos)] with x hx
    simp only [F, φ, b.one_of_mem_closedBall (show f x / t ∈ closedBall _ _ from hx), one_mul]
    field_simp
  have hF (x : Plane) : ‖F x‖ ≤ t * B := by
    unfold F
    rw [norm_mul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left (hB _) ht.le
  refine lt_of_le_of_lt (holderNormOn_le_of_bounds (mul_nonneg ht.le hb)
    (Real.sqrt_nonneg (2 * (t * B) * L)) (fun x _ => hF x) ?_) he
  intro x hx y hy
  have hu : ‖F x - F y‖ ≤ 2 * (t * B) :=
    (norm_sub_le _ _).trans (by linarith [hF x, hF y])
  have hv : ‖F x - F y‖ ≤ L * dist x y := by
    unfold F L
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg ht.le, dist_eq_norm]
    apply le_trans (mul_le_mul_of_nonneg_left (hK.norm_sub_le _ _) ht.le)
    rw [← sub_div, norm_div, Real.norm_of_nonneg ht.le]
    field_simp
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hJ.norm_sub_le hx hy) K.coe_nonneg
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity), mul_assoc]
  apply Real.le_sqrt_of_sq_le
  rw [sq]
  exact mul_le_mul hu hv (norm_nonneg _) (by positivity)

lemma center_mem : (0 : Plane) ∈ disk := mem_ball_self zero_lt_one

/-- Cancel the drift of the first coordinate at zero by a quadratic correction. -/
lemma harmonic_jet (g : MetricData) :
    ∃ f : Scalar, ContDiffOn ℝ ∞ f D ∧ d 0 f 0 = 1 ∧ L g f 0 = 0 := by
  let c := B g 0 0 / (2 * A g 0 0 0)
  let f : Scalar := fun y => X 0 y - c * (X 0 y * X 0 y)
  have hc : IntSmooth (fun _ => c) := contDiffOn_const
  have hd (x : Plane) (hx : x ∈ disk) (i : I) (t : ℝ) : d i (fun _ => t) x = 0 := by
    simp [d_interior hx, firstPartial]
  have hf (j : I) : EqOn (d j f) (fun x => coordinate 2 j 0 -
      (2*c*coordinate 2 j 0) * X 0 x) disk := by
    intro x hx
    unfold f
    rw [d_sub hx (smX 0) (hc.mul ((smX 0).mul (smX 0))),
      d_mul hx hc ((smX 0).mul (smX 0)), d_mul hx (smX 0) (smX 0), hd x hx, d_X hx]
    ring
  have hh (i j : I) : d i (d j f) 0 = -(2*c*coordinate 2 j 0) * coordinate 2 i 0 := by
    rw [d_congr (hf j) center_mem, d_sub center_mem contDiffOn_const
      (contDiffOn_const.mul (smX 0)), d_mul center_mem contDiffOn_const (smX 0),
      hd _ center_mem, hd _ center_mem, d_X center_mem]
    ring
  refine ⟨f, (coord_smooth 0).sub (contDiffOn_const.mul
    ((coord_smooth 0).mul (coord_smooth 0))), ?_, ?_⟩
  · rw [hf 0 center_mem]
    simp [X, P102.U4.coordinateVector, coordinate]
  have hp : 0 < A g 0 0 0 := (g.positive 0 (disk_subset center_mem)).diag_pos
  simp only [L, Fin.sum_univ_two, hh, hf 0 center_mem, hf 1 center_mem]
  simp [X, P102.U4.coordinateVector, coordinate, c]
  field_simp
  ring

lemma L_sub (g : MetricData) {f u : Scalar} (hf : IntSmooth f) (hu : IntSmooth u)
    {x : Plane} (hx : x ∈ disk) : L g (f - u) x = L g f x - L g u x := by
  have a (j : I) : EqOn (d j (f-u)) (fun y => d j f y - d j u y) disk :=
    fun _ hy => d_sub hy hf hu j
  have b (i j : I) : d i (d j (f-u)) x = d i (d j f) x - d i (d j u) x := by
    rw [d_congr (a j) hx, d_sub hx (hf.dif j) (hu.dif j)]
  simp only [L, b, fun j => a j hx, mul_sub, Finset.sum_sub_distrib]
  ring

/-- Solve on a fixed disk so that the Schauder constant is independent of the clipping scale.
Subtract the zero-trace solution without killing the first derivative. -/
theorem local_harmonic (g : MetricData) :
    ∃ h : Scalar, ContDiffOn ℝ ∞ h D ∧ d 0 h 0 ≠ 0 ∧ ∀ᶠ x in 𝓝 0, L g h x = 0 := by
  obtain ⟨f,hf,hd,hz⟩ := harmonic_jet g
  have hl : ContDiffOn ℝ ∞ (L g f) D := by
    apply ContDiffOn.add
    · exact ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
        (g.smooth i j).mul (d_smooth (d_smooth hf j) i)
    · exact ContDiffOn.sum fun i _ => (drift_smooth g i).mul (d_smooth hf i)
  have ha : (0:ℝ) < 1/2 := by norm_num
  have hb : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨C,hC,hs⟩ := solvability g _ ha hb
  obtain ⟨F,hF,he,hn⟩ := small_germ hl hz (inv_pos.mpr hC)
  obtain ⟨u,hu,he',_⟩ := hs F (holder_of_smooth ha hb hF)
  have hU := smoothness g _ ha hb F u hF hu
  have h2 := hu.1
  rw [disk_closure] at h2
  have ht := norm_fderivWithin_le_c2HolderUpToNormOn h2 (disk_subset center_mem)
  have ht' : ‖fderivWithin ℝ u D 0‖ < 1 :=
    (ht.trans he').trans_lt ((mul_lt_mul_of_pos_left hn hC).trans_eq (mul_inv_cancel₀ hC.ne'))
  have hu0 : ‖d 0 u 0‖ < 1 := by
    apply lt_of_le_of_lt ((fderivWithin ℝ u D 0).le_opNorm (coordinate 2 0))
    simpa [coordinate, P102.U4.coordinateVector] using ht'
  refine ⟨f-u, hf.sub hU, ?_, ?_⟩
  · change d 0 (fun x => f x - u x) 0 ≠ 0
    rw [d_sub center_mem (hf.mono disk_subset) (hU.mono disk_subset), hd]
    intro h
    rw [← sub_eq_zero.mp h, norm_one] at hu0
    exact lt_irrefl _ hu0
  · filter_upwards [he, disk.isOpen.mem_nhds center_mem] with x hx hy
    rw [L_sub g (hf.mono disk_subset) (hU.mono disk_subset) hy, L_eq g hy u,
      hu.2.1 x hy, hx, sub_self]

def flux (g : MetricData) (h : Scalar) (i : I) : Scalar := fun x =>
  density g x * A g i 0 x * d 0 h x + density g x * A g i 1 x * d 1 h x

lemma flux_smooth (g : MetricData) {h : Scalar} (hh : IntSmooth h) (i : I) :
    IntSmooth (flux g h i) := by
  have hr := (density_smooth g).mono disk_subset
  exact ((hr.mul (smA g i 0)).mul (hh.dif 0)).add ((hr.mul (smA g i 1)).mul (hh.dif 1))

/-- The exterior derivative of the rotated flux equals the metric Laplacian times density. -/
lemma divergence_flux (g : MetricData) {h : Scalar} (hh : IntSmooth h)
    {x : Plane} (hx : x ∈ disk) :
    d 0 (flux g h 0) x + d 1 (flux g h 1) x = density g x * L g h x := by
  have hr := (density_smooth g).mono disk_subset
  have hp := density_pos g (disk_subset hx)
  let R := fun i j y => density g y * A g i j y
  have hs (i j) : IntSmooth (R i j) := hr.mul (smA g i j)
  have hb (j : I) : B g j x = (density g x)⁻¹ * (d 0 (R 0 j) x + d 1 (R 1 j) x) := by
    simp only [B, drift, WithLp.ofLp_toLp, Fin.sum_univ_two]
    rfl
  have ha (i : I) : d i (flux g h i) x =
      (R i 0 x * d i (d 0 h) x + d 0 h x * d i (R i 0) x) +
      (R i 1 x * d i (d 1 h) x + d 1 h x * d i (R i 1) x) := by
    unfold flux
    rw [d_add hx ((hs i 0).mul (hh.dif 0)) ((hs i 1).mul (hh.dif 1)),
      d_mul hx (hs i 0) (hh.dif 0), d_mul hx (hs i 1) (hh.dif 1)]
  simp only [ha, L, Fin.sum_univ_two, hb, R]
  field_simp
  ring

def conjugateForm (g : MetricData) (h : Scalar) (x : Plane) : Plane →L[ℝ] ℝ :=
  flux g h 0 x • EuclideanSpace.proj 1 - flux g h 1 x • EuclideanSpace.proj 0

lemma conjugate_smooth (g : MetricData) {h : Scalar} (hh : IntSmooth h) :
    ContDiffOn ℝ ∞ (conjugateForm g h) disk :=
  ((flux_smooth g hh 0).smul contDiffOn_const).sub
    ((flux_smooth g hh 1).smul contDiffOn_const)

lemma conjugate_closed (g : MetricData) {h : Scalar} (hh : IntSmooth h)
    {x : Plane} (hx : x ∈ disk) (hl : L g h x = 0) (v w : Plane) :
    fderiv ℝ (conjugateForm g h) x v w = fderiv ℝ (conjugateForm g h) x w v := by
  have he := divergence_flux g hh hx
  rw [hl, mul_zero] at he
  have hd (i : I) (v : Plane) : fderiv ℝ (flux g h i) x v =
      v 0 * d 0 (flux g h i) x + v 1 * d 1 (flux g h i) x := by
    rw [HolderComposition.clm_apply_eq_sum_coordinates, Fin.sum_univ_two]
    simp [d_interior hx, firstPartial, mul_comm]
  have ha := (flux_smooth g hh 0).da hx
  have hb := (flux_smooth g hh 1).da hx
  unfold conjugateForm
  rw [fderiv_fun_sub (ha.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := I) 1)) (hb.smul_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := I) 0)),
      fderiv_smul_const ha, fderiv_smul_const hb]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, (show ∀ (i : I) (u : Plane), EuclideanSpace.proj (𝕜 := ℝ) i u = u i from fun _ _ => rfl), hd]
  linear_combination (v 0 * w 1 - v 1 * w 0) * he

theorem local_pair (g : MetricData) :
    ∃ h b : Scalar, ContDiffOn ℝ ∞ h D ∧ d 0 h 0 ≠ 0 ∧
      ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ b x ∧ HasFDerivAt b (conjugateForm g h x) x := by
  obtain ⟨h,hh,hd,hl⟩ := local_harmonic g
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem
    (disk.isOpen.mem_nhds center_mem) hl)
  have hω := (conjugate_smooth g (hh.mono disk_subset)).mono (hs.trans inter_subset_left)
  obtain ⟨b,hb⟩ := (convex_ball (0:Plane) r).exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_ball (hω.differentiableOn (by simp))
    (fun x hx => conjugate_closed g (hh.mono disk_subset) (hs hx).1 (hs hx).2)
  have hm : ContDiffOn ℝ ∞ b (ball 0 r) :=
    (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball).mpr
      ⟨fun x hx => (hb x hx).differentiableAt.differentiableWithinAt,
       hω.congr (fun x hx => (hb x hx).fderiv)⟩
  refine ⟨h,b,hh,hd,?_⟩
  filter_upwards [ball_mem_nhds (0:Plane) hr] with x hx
  exact ⟨hm.contDiffAt (isOpen_ball.mem_nhds hx), hb x hx⟩

def speedSq (g : MetricData) (h : Scalar) (x : Plane) :=
  ∑ i, ∑ j, g.a x i j * d i h x * d j h x

lemma speed_pos (g : MetricData) {h : Scalar} {x : Plane} (hx : x ∈ D)
    (hd : d 0 h x ≠ 0) : 0 < speedSq g h x := by
  have hne : (fun i => d i h x) ≠ 0 := fun e => hd (congrFun e 0)
  simpa only [speedSq, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
    Finset.mul_sum, mul_comm, mul_left_comm, mul_assoc] using
    (g.positive x hx).dotProduct_mulVec_pos hne

lemma speed_smooth (g : MetricData) {h : Scalar} (hh : ContDiffOn ℝ ∞ h D) :
    ContDiffOn ℝ ∞ (speedSq g h) D :=
  ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
    ((g.smooth i j).mul (d_smooth hh i)).mul (d_smooth hh j)


set_option maxHeartbeats 1200000
lemma conjugate_metric (g : MetricData) (h : Scalar) {x : Plane} (hx : x ∈ disk)
    (v w : Plane) :
    fderiv ℝ h x v * fderiv ℝ h x w + conjugateForm g h x v * conjugateForm g h x w =
      speedSq g h x * (∑ i, ∑ j, (g.a x)⁻¹ i j * v i * w j) := by
  have hp := (g.positive x (disk_subset hx)).det_pos
  have hs : g.a x 1 0 = g.a x 0 1 := by
    simpa using (g.positive x (disk_subset hx)).isHermitian.apply 0 1
  have hd (v : Plane) : fderiv ℝ h x v = v 0 * d 0 h x + v 1 * d 1 h x := by
    rw [HolderComposition.clm_apply_eq_sum_coordinates, Fin.sum_univ_two]
    simp [d_interior hx, firstPartial, mul_comm]
  have hc (v : Plane) : conjugateForm g h x v =
      density g x * ((g.a x 0 0 * d 0 h x + g.a x 0 1 * d 1 h x) * v 1 -
        (g.a x 1 0 * d 0 h x + g.a x 1 1 * d 1 h x) * v 0) := by
    change flux g h 0 x * v 1 - flux g h 1 x * v 0 = _
    unfold flux A
    ring
  rw [hd, hd, hc, hc, mul_mul_mul_comm (density g x), ← sq, density, inv_pow,
    Real.sq_sqrt hp.le, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
  simp [speedSq, Fin.sum_univ_two, hs]
  field_simp
  simp only [Matrix.det_fin_two, hs]
  ring

def pairMap (h b : Scalar) (s : ℝ) (x : Plane) : Fin 2 → ℝ :=
  ![h x - h 0, s * (b x - b 0)]

lemma pair_diff {g : MetricData} {h b : Scalar} {x : Plane} (hh : IntSmooth h)
    (hx : x ∈ disk) (hb : HasFDerivAt b (conjugateForm g h x) x) (s : ℝ) :
    HasFDerivAt (pairMap h b s)
      (ContinuousLinearMap.pi ![fderiv ℝ h x, s • conjugateForm g h x]) x := by
  apply hasFDerivAt_pi.mpr
  intro i
  fin_cases i
  · exact (hh.da hx).hasFDerivAt.sub_const _
  · exact (hb.sub_const _).const_mul s

lemma pair_metric {g : MetricData} {h b : Scalar} {x : Plane} (hh : IntSmooth h)
    (hx : x ∈ disk) (hb : HasFDerivAt b (conjugateForm g h x) x)
    {s : ℝ} (hs : s^2 = 1) (v w : Plane) :
    (∑ i, fderiv ℝ (pairMap h b s) x v i * fderiv ℝ (pairMap h b s) x w i) =
      speedSq g h x * (∑ i, ∑ j, (g.a x)⁻¹ i j * v i * w j) := by
  rw [← conjugate_metric g h hx, (pair_diff hh hx hb s).fderiv, Fin.sum_univ_two]
  change _ + s * conjugateForm g h x v * (s * conjugateForm g h x w) = _
  rw [mul_mul_mul_comm s, ← sq, hs, one_mul]
  rfl

open Geometry
variable {M : Manifold}
abbrev Param (M : Manifold) := PartialDiffeomorph M.model 𝓘(ℝ, Plane) M Plane ∞

/-- Normalize an interior chart to contain the closed unit disk in its image. -/
lemma parametrization (n : M.dim = 2) (p : M) (hp : p ∈ M.model.interior M) :
    ∃ e : Param M, p ∈ e.source ∧ e p = 0 ∧ D ⊆ e.target := by
  let c := extChartAt M.model p
  let T : Model M ≃L[ℝ] Plane := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Model, Plane, Space, n])
  let a : Model M → Plane := fun y => T (y - c p)
  let b : Plane → Model M := fun y => T.symm y + c p
  have hb : Continuous b := by unfold b; fun_prop
  have ht : c.target ∈ 𝓝 (b 0) := by
    simp only [b, map_zero, zero_add]
    exact mem_interior_iff_mem_nhds.mp (M.model.isInteriorPoint_iff.mp hp)
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp (hb.continuousAt.preimage_mem_nhds ht)
  obtain ⟨r,hr,hrR⟩ := exists_between hR
  let f : Model M → Plane := fun y => r⁻¹ • a y
  let q : Plane → Model M := fun y => b (r • y)
  have hf : ContDiff ℝ ∞ f := by unfold f a; fun_prop
  have hq : ContDiff ℝ ∞ q := by unfold q b; fun_prop
  have h1 (y : Model M) : q (f y) = y := by simp [q,f,a,b,smul_inv_smul₀ hr.ne']
  have h2 (z : Plane) : f (q z) = z := by simp [q,f,a,b,inv_smul_smul₀ hr.ne']
  let V := q ⁻¹' interior c.target
  have ho : IsOpen V := isOpen_interior.preimage hq.continuous
  have hV : D ⊆ V := by
    intro z hz
    apply interior_mono (show b '' ball 0 R ⊆ c.target from image_subset_iff.mpr hs)
    have hop : IsOpen (b '' ball 0 R) :=
      (isOpenMap_add_right (c p) |>.comp T.symm.isOpenMap) _ isOpen_ball
    rw [hop.interior_eq]
    exact ⟨r • z, by
      rw [mem_ball_zero_iff, norm_smul_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.mp hz)).trans_lt hrR, rfl⟩
  have hc : ContMDiffOn M.model 𝓘(ℝ, Model M) ∞ c c.source := by
    simpa only [c, extChartAt_source] using (contMDiffOn_extChartAt (I := M.model) (x := p) (n := ∞))
  let U := c.source ∩ (f ∘ c) ⁻¹' V
  have hF := (contMDiff_iff_contDiff.mpr hf).comp_contMDiffOn hc
  have hQ : MapsTo q V c.target := fun _ hz => interior_subset hz
  let e : Param M := {
    toFun := f ∘ c
    invFun := c.symm ∘ q
    source := U
    target := V
    map_source' := fun _ hy => hy.2
    map_target' := fun z hz => ⟨c.map_target (hQ hz), by
      change f (c (c.symm (q z))) ∈ V
      rwa [c.right_inv (hQ hz), h2]⟩
    left_inv' := fun y hy => by simp only [Function.comp_apply,h1,c.left_inv hy.1]
    right_inv' := fun z hz => by simp only [Function.comp_apply,c.right_inv (hQ hz),h2]
    open_source := hF.continuousOn.isOpen_inter_preimage (isOpen_extChartAt_source p) ho
    open_target := ho
    contMDiffOn_toFun := hF.mono inter_subset_left
    contMDiffOn_invFun := (contMDiffOn_extChartAt_symm p).comp
      (contMDiff_iff_contDiff.mpr hq).contMDiffOn hQ }
  have he : f (c p) = 0 := by simp [f,a]
  exact ⟨e, ⟨mem_extChartAt_source p, show f (c p) ∈ V from he.symm ▸ hV (mem_closedBall_self zero_le_one)⟩,he,hV⟩

def de (e : Param M) (x : M) : Tangent M x →L[ℝ] Plane :=
  mfderiv M.model 𝓘(ℝ, Plane) e x
def axes (e : Param M) (i : I) : TangentField M := fun x => (de e x).inverse (coordinate 2 i)

lemma de_inv (e : Param M) {x : M} (hx : x ∈ e.source) : (de e x).IsInvertible :=
  (e.isLocalDiffeomorphAt M.model 𝓘(ℝ, Plane) ∞ hx).isInvertible_mfderiv (by simp)

lemma axes_smooth (e : Param M) (i : I) : VectorFieldOn M e.source (axes e i) := by
  intro x hx
  let V : ∀ y : Plane, TangentSpace 𝓘(ℝ, Plane) y := fun _ => coordinate 2 i
  have hv : ContMDiffAt 𝓘(ℝ, Plane) (𝓘(ℝ, Plane).prod 𝓘(ℝ, Plane)) ∞
      (fun y => (⟨y,V y⟩ : TangentBundle 𝓘(ℝ, Plane) Plane)) (e x) :=
    contMDiffAt_vectorSpace_iff_contDiffAt.mpr contDiffAt_const
  exact (hv.mpullback_vectorField_preimage
    (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hx))
    (de_inv e hx) (by simp)).contMDiffWithinAt

lemma axis_basis (e : Param M) {x : M} (hx : x ∈ e.source) :
    ∃ b : Module.Basis I ℝ (Tangent M x), ∀ i, b i = axes e i x := by
  obtain ⟨T,hT⟩ := de_inv e hx
  refine ⟨(EuclideanSpace.basisFun I ℝ).toBasis.map T.symm.toLinearEquiv, fun i => ?_⟩
  unfold axes
  rw [← hT, ContinuousLinearMap.inverse_equiv]
  simp [coordinate, P102.U4.coordinateVector]

lemma expansion (e : Param M) {x : M} (hx : x ∈ e.source) (v : Tangent M x) :
    (∑ i, de e x v i • axes e i x) = v := by
  unfold axes
  simp only [← map_smul, ← map_sum]
  exact (de_inv e hx).inverse_apply_eq.mpr (by
    ext i
    fin_cases i <;> simp [coordinate, P102.U4.coordinateVector])

def chartGram (e : Param M) (g : RiemannianMetric M) (z : Plane) : Matrix I I ℝ :=
  Matrix.of fun i j => g.g (e.invFun z) (axes e i (e.invFun z)) (axes e j (e.invFun z))

lemma chartGram_pos (n : M.dim = 2) (e : Param M) (g : RiemannianMetric M)
    {z : Plane} (hz : z ∈ e.target) : (chartGram e g z).PosDef := by
  obtain ⟨b,hb⟩ := axis_basis e (e.map_target hz)
  let t := finCongr n.symm
  have hp := (Transport.Native.gramPositive g _ (b.reindex t)).submatrix t.injective
  convert hp using 1
  ext i j
  simp only [chartGram, gram, Matrix.submatrix_apply, Matrix.of_apply, Module.Basis.reindex_apply,
    Equiv.symm_apply_apply, hb]
  rfl

def dualDisk (n : M.dim = 2) (e : Param M) (g : RiemannianMetric M)
    (he : D ⊆ e.target) : MetricData where
  a z := (chartGram e g z)⁻¹
  positive _ hz := (chartGram_pos n e g (he hz)).inv
  smooth := by
    have hs (i j : I) : ContDiffOn ℝ ∞ (fun z => chartGram e g z i j) D := by
      apply contMDiffOn_iff_contDiffOn.mp
      exact (g.smooth _ e.open_source _ _ (axes_smooth e i) (axes_smooth e j)).comp
        (e.contMDiffOn_invFun.mono he) (fun _ hz => e.map_target (he hz))
    have hd : ContDiffOn ℝ ∞ (fun z => (chartGram e g z).det) D := by
      simp only [Matrix.det_fin_two]
      exact ((hs 0 0).mul (hs 1 1)).sub ((hs 0 1).mul (hs 1 0))
    have hi := hd.inv (fun _ hz => (chartGram_pos n e g (he hz)).det_pos.ne')
    intro i j
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
    apply hi.mul
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
      first | exact hs _ _ | exact (hs _ _).neg

lemma pull_metric (n : M.dim = 2) (e : Param M) (g : RiemannianMetric M)
    (he : D ⊆ e.target) {x : M} (hx : x ∈ e.source) (v w : Tangent M x) :
    (∑ i, ∑ j, ((dualDisk n e g he).a (e x))⁻¹ i j * de e x v i * de e x w j) =
    g.g x v w := by
  let := Matrix.invertibleOfIsUnitDet (chartGram e g (e x))
    (isUnit_iff_ne_zero.mpr (chartGram_pos n e g (e.map_source hx)).det_pos.ne')
  have a : ((dualDisk n e g he).a (e x))⁻¹ = chartGram e g (e x) :=
    Matrix.inv_inv_of_invertible _
  have b (i j : I) : chartGram e g (e x) i j = g.g x (axes e i x) (axes e j x) := by
    exact congrArg (fun y => g.g y (axes e i y) (axes e j y)) (e.left_inv hx)
  simp only [a, b]
  conv => rhs; rw [← expansion e hx v, ← expansion e hx w]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_comm, mul_left_comm]
  rw [Finset.sum_comm]

lemma axes_frame (n : M.dim = 2) (e : Param M) :
    ∃ B : ∀ x, Frame M x, FrameOn M e.source B ∧
      ∀ x ∈ e.source, ∀ i : I, B x (Fin.cast n.symm i) = axes e i x := by
  classical
  have a (x : M) : ∃ b : Frame M x, x ∈ e.source →
      ∀ i : I, b (Fin.cast n.symm i) = axes e i x := by
    by_cases hx : x ∈ e.source
    · obtain ⟨b,hb⟩ := axis_basis e hx
      refine ⟨b.reindex (finCongr n.symm), fun _ i => ?_⟩
      change (b.reindex (finCongr n.symm)) (finCongr n.symm i) = _
      rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, hb]
    · exact ⟨basis x, fun h => (hx h).elim⟩
  choose B hB using a
  refine ⟨B, ?_, hB⟩
  intro i
  obtain ⟨j,rfl⟩ := (finCongr n.symm).surjective i
  apply ContMDiffOn.congr (axes_smooth e j)
  intro y hy
  exact congrArg (fun v => (⟨y,v⟩ : TangentBundle M.model M)) (hB y hy j)

abbrev Flat := Fin 2 → ℝ
def jac (n : M.dim = 2) {x : M} (T : Tangent M x →L[ℝ] Flat) (b : Frame M x) :
    Matrix I I ℝ := Matrix.of fun i j => T (b (Fin.cast n.symm j)) i

lemma orientation_transfer (n : M.dim = 2) {x : M} (O : Orientation M)
    (T : Tangent M x →L[ℝ] Flat) (b c : Frame M x)
    (h : 0 < O.sign x b * (jac n T b).det) :
    0 < O.sign x c * (jac n T c).det := by
  let t := finCongr n.symm
  have hmat : jac n T c = jac n T b * (b.toMatrix c).submatrix t t := by
    ext i j
    have he := congrArg (fun v => T v i) (b.sum_repr (c (t j)))
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    rw [← t.sum_comp] at he
    rw [Matrix.mul_apply]
    exact he.symm.trans (Finset.sum_congr rfl (fun k _ => mul_comm _ _))
  rw [hmat, Matrix.det_mul, Matrix.det_submatrix_equiv_self, O.change x b c]
  have hn : (b.toMatrix c).det ≠ 0 := (b.isUnit_det c).ne_zero
  split_ifs with hd
  · rw [one_mul, ← mul_assoc]
    exact mul_pos h hd
  · rw [neg_one_mul, neg_mul, ← mul_assoc, ← neg_mul]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos h) (lt_of_le_of_ne (not_lt.mp hd) hn)

lemma pair_jac {g : MetricData} {h b : Scalar} {x : Plane} (hh : IntSmooth h)
    (hx : x ∈ disk) (hb : HasFDerivAt b (conjugateForm g h x) x) (s : ℝ) :
    (Matrix.of fun i j : I => fderiv ℝ (pairMap h b s) x (coordinate 2 j) i).det =
      s * (density g x * speedSq g h x) := by
  have hd (i : I) : fderiv ℝ h x (coordinate 2 i) = d i h x := (d_interior hx i h).symm
  rw [Matrix.det_fin_two, (pair_diff hh hx hb s).fderiv]
  change fderiv ℝ h x (coordinate 2 0) * (s * conjugateForm g h x (coordinate 2 1)) -
    fderiv ℝ h x (coordinate 2 1) * (s * conjugateForm g h x (coordinate 2 0)) = _
  rw [hd,hd]
  have hc (i : I) : conjugateForm g h x (coordinate 2 i) =
      flux g h 0 x * coordinate 2 i 1 - flux g h 1 x * coordinate 2 i 0 := rfl
  rw [hc,hc]
  simp [coordinate, P102.U4.coordinateVector, speedSq, flux, A, Fin.sum_univ_two]
  ring

lemma pair_regular {g : MetricData} {h b : Scalar} {x : Plane} (hh : IntSmooth h)
    (hx : x ∈ disk) (hb : HasFDerivAt b (conjugateForm g h x) x)
    {s : ℝ} (hs : s^2 = 1) (hd : d 0 h x ≠ 0) :
    ∃ T : Plane ≃L[ℝ] Flat, HasFDerivAt (pairMap h b s) (T : Plane →L[ℝ] Flat) x := by
  let F := fderiv ℝ (pairMap h b s) x
  have hk : F.toLinearMap.ker = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    change F v = 0 at hv
    change v = 0
    by_contra hn
    have hne : v.ofLp ≠ 0 := fun e => hn (congrArg (WithLp.toLp 2) e)
    have hp := (g.positive x (disk_subset hx)).inv.dotProduct_mulVec_pos hne
    have ha : 0 < ∑ i, ∑ j, (g.a x)⁻¹ i j * v i * v j := by
      simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum,
        mul_comm, mul_left_comm, mul_assoc] using hp
    have he := mul_pos (speed_pos g (disk_subset hx) hd) ha
    rw [← pair_metric hh hx hb hs] at he
    simp [← show F = fderiv ℝ (pairMap h b s) x from rfl, hv] at he
  have hr : F.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by simp [Plane, Space])).mp (LinearMap.ker_eq_bot.mp hk))
  exact ⟨ContinuousLinearEquiv.ofBijective F hk hr,
    (pair_diff hh hx hb s).differentiableAt.hasFDerivAt⟩

lemma pair_chart (g : MetricData) {s : ℝ} (hs : s^2 = 1) :
    ∃ (E : OpenPartialHomeomorph Plane Flat) (r : Plane → ℝ),
    0 ∈ E.source ∧ E 0 = 0 ∧ ContDiffOn ℝ ∞ E E.source ∧
    ContDiffOn ℝ ∞ E.symm E.target ∧ ContDiffOn ℝ ∞ r E.source ∧
    ∀ x ∈ E.source, x ∈ disk ∧ 0 < r x ∧
      0 < s * (Matrix.of fun i j : I => fderiv ℝ E x (coordinate 2 j) i).det ∧
      ∀ v w : Plane, (∑ i, ∑ j, (g.a x)⁻¹ i j * v i * w j) =
        r x * ∑ i, fderiv ℝ E x v i * fderiv ℝ E x w i := by
  obtain ⟨h,b,hh,hd,hb⟩ := local_pair g
  have hi := hh.mono disk_subset
  have ha := ((d_smooth hh 0).continuousOn.continuousAt
    (closedBall_mem_nhds (0 : Plane) zero_lt_one)).eventually_ne hd
  let F := pairMap h b s
  obtain ⟨U,hU,ho,h0⟩ := _root_.mem_nhds_iff.mp (inter_mem (disk.isOpen.mem_nhds center_mem)
    (inter_mem ha hb))
  have hsm (x : Plane) (hx : x ∈ U) : ContDiffAt ℝ ∞ F x := by
    apply contDiffAt_pi.mpr
    have hh' := hi.contDiffAt (disk.isOpen.mem_nhds (hU hx).1)
    intro i
    fin_cases i
    · exact hh'.sub contDiffAt_const
    · exact contDiffAt_const.mul ((hU hx).2.2.1.sub contDiffAt_const)
  have hi' (x : Plane) (hx : x ∈ U) :=
    pair_regular hi (hU hx).1 (hU hx).2.2.2 hs (hU hx).2.1
  obtain ⟨T,hT⟩ := hi' 0 h0
  let A := (hsm 0 h0).toOpenPartialHomeomorph F hT (by simp)
  let E := A.restrOpen U ho
  have hu : E.source ⊆ U := inter_subset_right
  have hv : E.source ⊆ D := fun _ hx => disk_subset (hU (hu hx)).1
  refine ⟨E, fun y => (speedSq g h y)⁻¹,
    ⟨(hsm 0 h0).mem_toOpenPartialHomeomorph_source hT (by simp), h0⟩, ?_,
    fun x hx => (hsm x (hu hx)).contDiffWithinAt, ?_,
    ((speed_smooth g hh).mono hv).inv (fun x hx =>
      (speed_pos g (hv hx) (hU (hu hx)).2.1).ne'), ?_⟩
  · change pairMap h b s 0 = 0
    ext i
    fin_cases i <;> simp [pairMap]
  · intro y hy
    have hx := hu (E.map_target hy)
    obtain ⟨S,hS⟩ := hi' _ hx
    exact (E.contDiffAt_symm hy hS (hsm _ hx)).contDiffWithinAt
  intro x hx
  obtain ⟨hx',hn,_,hbx⟩ := hU (hu hx)
  have hp := speed_pos g (hv hx) hn
  refine ⟨hx', inv_pos.mpr hp, ?_, fun v w => ?_⟩
  · rw [show ⇑E = pairMap h b s from rfl, pair_jac hi hx' hbx, ← mul_assoc, ← sq, hs, one_mul]
    exact mul_pos (density_pos g (hv hx)) hp
  · rw [show ⇑E = pairMap h b s from rfl, pair_metric hi hx' hbx hs, inv_mul_cancel_left₀ hp.ne']

lemma choose_sign (o : Option (Orientation M)) (p : M) (e : Param M)
    (hp : p ∈ e.source) {B : ∀ x, Frame M x} (hB : FrameOn M e.source B) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ᶠ x in 𝓝 p, ∀ O, o = some O → 0 < O.sign x (B x) * s := by
  cases o with
  | none => exact ⟨1, by norm_num, Eventually.of_forall fun _ _ h => by cases h⟩
  | some O =>
    let s := O.sign p (B p)
    have h : s^2 = 1 := by rw [← sq_abs, show |s| = 1 from O.unit _ _, one_pow]
    refine ⟨s,h,?_⟩
    have hc := (O.continuous _ e.open_source B hB).continuousAt (e.open_source.mem_nhds hp)
    have ht : ContinuousAt (fun y => O.sign y (B y) * s) p := hc.mul continuousAt_const
    filter_upwards [ht.eventually (lt_mem_nhds (show 0 < O.sign p (B p) * s by
      change 0 < s * s
      rw [← sq,h]; norm_num))] with y hy O' he
    cases he
    exact hy

end IndexGeometry.GEO12.DiskDirichlet

namespace IndexGeometry.GEO12.Support.Isothermal
open Geometry DiskDirichlet
open P201Specs (coordinate)

set_option maxHeartbeats 1600000
theorem exists_coordinates : _root_.IndexGeometry.GEO12.Isothermal.localType := by
  intro M n g o p hp
  obtain ⟨e,he,he0,hD⟩ := parametrization n p hp
  obtain ⟨B,hB,hab⟩ := axes_frame n e
  obtain ⟨s,hs,hO⟩ := choose_sign o p e he hB
  obtain ⟨U,hU,ho,hpU⟩ := _root_.mem_nhds_iff.mp hO
  obtain ⟨E,r,h0,hz,hf,hi,hr,hmetric⟩ := pair_chart (dualDisk n e g hD) hs
  let C := e.toOpenPartialHomeomorph.trans E
  let F := C.restrOpen U ho
  have hsource (x : M) (hx : x ∈ F.source) : x ∈ e.source ∧ e x ∈ E.source := hx.1
  have htarget (y : Flat) (hy : y ∈ F.target) : y ∈ E.target ∧ E.symm y ∈ e.target := hy.1
  have hc : ContMDiffOn M.model 𝓘(ℝ, DiskDirichlet.Plane) ∞ e F.source :=
    e.contMDiffOn_toFun.mono fun x hx => (hsource x hx).1
  have hmaps : Set.MapsTo e F.source E.source := fun x hx => (hsource x hx).2
  refine ⟨F, ⟨⟨he, show e p ∈ E.source by rwa [he0]⟩,hpU⟩, ?_,
    (contMDiffOn_iff_contDiffOn.mpr hf).comp hc hmaps,
    e.contMDiffOn_invFun.comp ((contMDiffOn_iff_contDiffOn.mpr hi).mono
      (fun y hy => (htarget y hy).1)) (fun y hy => (htarget y hy).2),
    r ∘ e, (contMDiffOn_iff_contDiffOn.mpr hr).comp hc hmaps, ?_⟩
  · change E (e p) = 0
    rw [he0,hz]
  intro x hx
  obtain ⟨hx1,hx2⟩ := hsource x hx
  obtain ⟨_,hpos,hdet,hg⟩ := hmetric _ hx2
  have hchain (v : Tangent M x) :
      mfderiv M.model 𝓘(ℝ, Flat) F x v = fderiv ℝ E (e x) (de e x v) := by
    have a := (hc.contMDiffAt (F.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
    have b := ((contMDiffOn_iff_contDiffOn.mpr hf).contMDiffAt
      (E.open_source.mem_nhds hx2)).mdifferentiableAt (by simp)
    change mfderiv M.model 𝓘(ℝ, Flat) (E ∘ e) x v = _
    rw [mfderiv_comp_apply x b a, mfderiv_eq_fderiv]
    rfl
  refine ⟨hpos, ?_, ?_⟩
  · intro v w
    rw [← pull_metric n e g hD hx1 v w, hg]
    simp only [Function.comp_apply,hchain]
  intro O hO'
  apply orientation_transfer n O (mfderiv M.model 𝓘(ℝ, Flat) F x) (B x) (basis x)
  have hj : jac n (mfderiv M.model 𝓘(ℝ, Flat) F x) (B x) =
      Matrix.of fun i j : I => fderiv ℝ E (e x) (coordinate 2 j) i := by
    ext i j
    have ha : de e x (axes e j x) = coordinate 2 j :=
      ((de_inv e hx1).inverse_apply_eq.mp (show (de e x).inverse (coordinate 2 j) =
        axes e j x from rfl)).symm
    change mfderiv M.model 𝓘(ℝ, Flat) F x (B x (Fin.cast n.symm j)) i =
      fderiv ℝ E (e x) (coordinate 2 j) i
    rw [hab x hx1 j, hchain, ha]
  rw [hj]
  have h := mul_pos (hU hx.2 O hO') hdet
  rwa [mul_assoc, ← mul_assoc s s, ← sq, hs, one_mul] at h

end IndexGeometry.GEO12.Support.Isothermal
