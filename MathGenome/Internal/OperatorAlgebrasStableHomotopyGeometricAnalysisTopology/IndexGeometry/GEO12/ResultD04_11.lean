import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.LocalCurveTrapping
import MathGenome.Internal.LinearPDE.P201.Elliptic.VariableSchauder
import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.Geodesics
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeIdentities
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeExpFamily
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeNormalCoefficients
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeNormalDensity
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import MathGenome.Internal.LinearPDE.P201.Elliptic.BallSchauderSolvability
import MathGenome.Internal.LinearPDE.P201.Elliptic.SchauderRegularity
import MathGenome.Internal.LinearPDE.P201.Elliptic.StrongMaximum
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultD04_11
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeRadial
import MathGenome.Internal.RiemannianGeometry01.Geo0701.C0106
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Euclidean rescaling of normalized Yamabe time slices

The proof first establishes the limiting equation and mass bound for a locally
converging subsequence. To obtain this convergence, it controls the gradient
on small balls by the scaled Schauder estimate, then extracts a subsequence of
the functions and their first two derivatives together. The last sections
verify the uniform estimates and the change of variables in moving normal
coordinates, after taking a subsequence of the centers and orthonormal frames.
-/

noncomputable section
open scoped Topology ENNReal
open Filter MeasureTheory
namespace IndexGeometry.GEO12.Yamabe
open _root_.IndexGeometry.GEO12.Geometry
set_option maxHeartbeats 900000

/-- The normal-coordinate data in `Slices` can be chosen for any closed reference
manifold. The convergence result below allows arbitrary such choices. -/
theorem normalData_exists {M : Manifold} (g₀ : RiemannianMetric M) (hM : Closed M) :
    ∃ D : NormalData g₀, ∀ x : M, ∃ E : SmoothManifolds.TangentData.TangentSpace D.S x ≃ₗ[ℝ]
      SmoothManifolds.ModelData.Euclidean M.dim, P202.ExponentialData.IsOrthonormalCoordinates D.m x E := by
  obtain ⟨S,m,C,_,F,e,hf,hb,hd,hm,hC,_,hF⟩ := Support.Geodesics.boundaryless M g₀ hM.2
  let D : NormalData g₀ := ⟨S,m,C,F,e,hf,hb,hd,hm,hC,hF⟩
  exact ⟨D,P202.Geometry.ExponentialNormalCoordinates.orthonormal_coordinates_exist D.m⟩

/-- The explicit radial profile has finite critical mass for every positive
curvature constant, irrespective of which profiles arise from time slices. -/
lemma bubble_integrable {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R) :
    Integrable (fun y => bubble n R y ^ q n) := by
  have hn2 : (2 : ℝ) < n := by exact_mod_cast hn
  let k := R / (4 * (n : ℝ) * (n - 1))
  have hn1 : 0 < (n : ℝ) - 1 := by linarith
  have hn0 : 0 < (n : ℝ) := by linarith
  have hk : 0 < k := by unfold k; positivity
  have he : -((n : ℝ) - 2) / 2 * q n = -(2 * (n : ℝ)) / 2 := by
    have hd := sub_pos.mpr hn2
    unfold q p
    field_simp
    ring
  have hi : Integrable (fun y : Flat n => (1 + ‖y‖ ^ 2) ^ (-(2 * (n : ℝ)) / 2)) :=
    integrable_rpow_neg_one_add_norm_sq (by simp only [Flat, finrank_euclideanSpace_fin]; linarith)
  apply (hi.comp_smul (Real.sqrt_pos.mpr hk).ne').congr
  filter_upwards with y
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hk.le,
    bubble, ← div_mul_eq_mul_div]
  change (1 + k * ‖y‖ ^ 2) ^ _ = ((1 + k * ‖y‖ ^ 2) ^ _) ^ q n
  rw [← Real.rpow_mul (by positivity), he]

lemma scale_identities {n : ℕ} (hn : 3 ≤ n) {U : ℝ} (hU : 0 < U) :
    U ^ (p n - 1) * scale n U ^ 2 = 1 ∧ U ^ q n * scale n U ^ n = 1 := by
  have hd : (n : ℝ) - 2 ≠ 0 := (sub_pos.mpr (show (2:ℝ) < n by exact_mod_cast hn)).ne'
  unfold scale q p
  constructor <;> rw [← Real.rpow_mul_natCast hU.le, ← Real.rpow_add hU] <;>
    conv_rhs => rw [← Real.rpow_zero U]
  all_goals
    congr 1
    push_cast
    field_simp
    ring

namespace Slices
variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)

include s in
lemma dim_ge : 3 ≤ M.dim := (s.normalized 0).2.1
lemma positive (j : ℕ) (z : M) : 0 < s.u j (s.t j) z :=
  ((s.factors j).2.2 _ (s.time j) z).1

lemma U_pos (j : ℕ) : 0 < s.U j := s.positive j _

lemma shrinking : Tendsto (fun j => scale M.dim (s.U j)) atTop (𝓝 0) := by
  have hd : (2:ℝ) < M.dim := by exact_mod_cast s.dim_ge
  simpa only [scale, neg_div, Function.comp_def, U] using
    (tendsto_rpow_neg_atTop (div_pos (by norm_num : (0:ℝ) < 2) (sub_pos.mpr hd))).comp s.divergent

lemma normalized_value (j : ℕ) : s.v j 0 = 1 := by
  have hz := (Geo0701.C0106.zero_section s.normal.S s.normal.C s.normal.F s.normal.maximal (s.x j)).2
  have he : s.point j 0 = s.x j := by simp [point, hz]
  unfold v
  rw [he]
  exact inv_mul_cancel₀ (s.U_pos j).ne'

lemma bounds (j : ℕ) (y : Flat M.dim) : 0 < s.v j y ∧ s.v j y ≤ 1 := by
  unfold v
  exact ⟨mul_pos (inv_pos.mpr (s.U_pos j)) (s.positive j _),
    (inv_mul_le_iff₀ (s.U_pos j)).mpr (by rw [mul_one]; exact s.maximum j _)⟩

end Slices

lemma localC2.pointwise {n : ℕ} {f : ℕ → Flat n → ℝ} {w : Flat n → ℝ}
    (h : localC2 f w) (y : Flat n) : Tendsto (fun j => f j y) atTop (𝓝 (w y)) := by
  have hy : y ∈ Metric.closedBall (0 : Flat n) (‖y‖ + 1) := by
    simp [Metric.mem_closedBall]
  have ht := ((h _ (by positivity : 0 < ‖y‖ + 1)).2 0 (by decide)).tendsto_at hy
  let E := (Flat n [×0]→L[ℝ] ℝ)
  have he : Continuous (fun A : E => A 0) := by fun_prop
  exact (he.tendsto _).comp ht

lemma Slices.limit_bounds {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M}
    (s : Slices P g₀) {φ : ℕ → ℕ} {w : Flat M.dim → ℝ} (h : localC2 (s.v ∘ φ) w) :
    w 0 = 1 ∧ ∀ y, 0 ≤ w y ∧ w y ≤ 1 := by
  constructor
  · exact tendsto_nhds_unique (h.pointwise 0)
      (tendsto_const_nhds.congr (fun j => (s.normalized_value (φ j)).symm))
  intro y
  exact ⟨ge_of_tendsto (h.pointwise y) (.of_forall fun j => (s.bounds (φ j) y).1.le),
    le_of_tendsto (h.pointwise y) (.of_forall fun j => (s.bounds (φ j) y).2)⟩

/-- Densities J include the cutoff to the growing coordinate domains. -/
lemma mass_of_density_limit {n : ℕ} {f J : ℕ → Flat n → ℝ} {w : Flat n → ℝ} {V : ℝ}
    (h : localC2 f w) (hw : Continuous w) (hp : ∀ y, 0 < w y)
    (hJ : ∀ y, Tendsto (fun j => J j y) atTop (𝓝 1))
    (hm : ∀ j, AEMeasurable (fun y => ENNReal.ofReal (f j y ^ q n * J j y)) MeasureTheory.volume)
    (hb : ∀ j, (∫⁻ y, ENNReal.ofReal (f j y ^ q n * J j y)) ≤ ENNReal.ofReal V)
    (hV : 0 ≤ V) :
    Integrable (fun y => w y ^ q n) ∧ (∫ y, w y ^ q n) ≤ V := by
  have hlim : (∫⁻ y, ENNReal.ofReal (w y ^ q n)) ≤ ENNReal.ofReal V := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hm).trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently))
    apply lintegral_mono
    intro y
    have ht := ((h.pointwise y).rpow_const (p := q n) (.inl (hp y).ne')).mul (hJ y)
    rw [mul_one] at ht
    exact (ENNReal.tendsto_ofReal ht).liminf_eq.symm.le
  have hn : 0 ≤ᵐ[MeasureTheory.volume] (fun y => w y ^ q n) :=
    .of_forall fun y => (Real.rpow_pos_of_pos (hp y) _).le
  have hi : Integrable (fun y => w y ^ q n) :=
    ⟨(hw.rpow_const (fun y => .inl (hp y).ne')).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hn).2 (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn] at hlim
  exact ⟨hi, (ENNReal.ofReal_le_ofReal_iff hV).mp hlim⟩

open P201Specs P201Specs.Elliptic

lemma flatLap_eq_trace {n : ℕ} {w : Flat n → ℝ} (hw : ContDiff ℝ 2 w) (x : Flat n) :
    flatLap w x = ∑ i, secondPartial w i i x := by
  have hd := (contDiff_succ_iff_fderiv_apply (n := 1)).mp hw
  apply Finset.sum_congr rfl
  intro i _
  let e := EuclideanSpace.single i (1 : ℝ)
  have h : deriv (fun t : ℝ => w (x + t • e)) = fun t => fderiv ℝ w (x + t • e) e := by
    funext t
    have hline : HasDerivAt (fun u : ℝ => x + u • e) e t := by
      simpa using (((hasDerivAt_id' t).smul_const e).const_add x)
    exact ((hd.1 _).hasFDerivAt.comp_hasDerivAt t hline).deriv
  have he : coordinate n i = e := EuclideanSpace.basisFun_apply _ _ _
  unfold secondPartial firstPartial
  rw [he, h]
  exact (((hd.2.2 e).differentiable one_ne_zero) x).lineDeriv_eq_fderiv

lemma positive_limit {n : ℕ} (hn : 3 ≤ n) {w : Flat n → ℝ} (hw : ContDiff ℝ 2 w)
    (h0 : w 0 = 1) (hnn : ∀ x, 0 ≤ w x) {r : ℝ} (hr : 0 < r)
    (heq : ∀ x, -a n * flatLap w x = r * w x ^ p n) : ∀ x, 0 < w x := by
  let A : Space n → Matrix (Fin n) (Fin n) ℝ := fun _ => 1
  have hc : EllipticCoefficients (⊤ : Domain n) A 0 0 := by
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, ?_, 1, one_pos, ?_⟩
    · intro x _ i j
      simp [A, Matrix.one_apply, eq_comm]
    · intro x _ ξ
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [A, Matrix.one_apply, sq]
  have ha : 0 < a n := by
    have ht : (2 : ℝ) < n := by exact_mod_cast hn
    exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  have hL : ∀ x ∈ (⊤ : Domain n), nondivergenceOperator A 0 0 w x ≤ 0 := by
    intro x _
    have hnn' : 0 ≤ -a n * flatLap w x := (heq x).symm ▸
      mul_nonneg hr.le (Real.rpow_nonneg (hnn x) _)
    have hsign : flatLap w x ≤ 0 := le_of_not_gt fun hpos =>
      (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hpos).not_ge hnn'
    simpa [nondivergenceOperator, A, Matrix.one_apply, flatLap_eq_trace hw] using hsign
  intro x
  refine lt_of_le_of_ne (hnn x) fun hx => ?_
  have hz := P201.Elliptic.strongMinimum (by omega : 1 ≤ n)
    (Ω := ⊤) isPreconnected_univ hc (fun _ _ => le_rfl) hw.contDiffOn hL
    (fun y _ => hnn y) ⟨x, Set.mem_univ _, hx.symm⟩
  exact one_ne_zero (h0.symm.trans (hz 0 (Set.mem_univ _)))

lemma curvatureLimit.pointwise {n : ℕ} {R : ℕ → Flat n → ℝ} {r β : ℝ}
    (h : curvatureLimit R r β) (y : Flat n) :
    Tendsto (fun j => R j y) atTop (𝓝 r) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h (‖y‖ + 1) (by positivity) (ε/2) (half_pos hε)] with j hj
  rw [Real.dist_eq]
  exact (hj y (by simp [Metric.mem_closedBall])).1.trans_lt (half_lt_self hε)

namespace Slices
variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)

/-- The scaled original Laplacian before transport to normal coordinates. -/
def scaledLap (j : ℕ) (y : Flat M.dim) :=
  scale M.dim (s.U j) ^ 2 * (s.U j)⁻¹ * laplacian g₀ (s.u j (s.t j)) (s.point j y)

lemma scale_equation (j : ℕ) (y : Flat M.dim)
    (h : L₀ g₀ (s.u j (s.t j)) (s.point j y) =
      s.R j y * s.u j (s.t j) (s.point j y) ^ p M.dim) :
    -a M.dim * s.scaledLap j y + scale M.dim (s.U j) ^ 2 *
      scalar g₀ (s.point j y) * s.v j y = s.R j y * s.v j y ^ p M.dim := by
  have hU := s.U_pos j
  have hs := (scale_identities s.dim_ge hU).1
  rw [Real.rpow_sub_one hU.ne'] at hs
  have he : scale M.dim (s.U j) ^ 2 * (s.U j)⁻¹ = ((s.U j) ^ p M.dim)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    convert hs using 1
    ring
  unfold v scaledLap
  rw [Real.mul_rpow (inv_nonneg.mpr hU.le) (s.positive j _).le, Real.inv_rpow hU.le, ← he]
  unfold L₀ at h
  linear_combination scale M.dim (s.U j) ^ 2 * (s.U j)⁻¹ * h

lemma lower_term (hc : Continuous (scalar g₀)) (y : Flat M.dim) :
    Tendsto (fun j => scale M.dim (s.U j) ^ 2 * scalar g₀ (s.point j y)) atTop (𝓝 0) := by
  let _ : CompactSpace M := (s.normalized 0).1.1
  obtain ⟨B, hB⟩ := (isCompact_range hc.norm).bddAbove
  have ht := s.shrinking.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  exact ht.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := B) (Eventually.of_forall fun j =>
    hB (Set.mem_range_self (s.point j y))))

lemma limit_equation {φ : ℕ → ℕ} {w : Flat M.dim → ℝ} {r β : ℝ}
    (hφ : StrictMono φ) (hv : localC2 (s.v ∘ φ) w) (hR : curvatureLimit s.R r β)
    (hc : Continuous (scalar g₀))
    (hL : ∀ j z, L₀ g₀ (s.u j (s.t j)) z =
      scalar (s.g j (s.t j)) z * s.u j (s.t j) z ^ p M.dim)
    (hΔ : ∀ y, Tendsto (fun j => s.scaledLap (φ j) y) atTop (𝓝 (flatLap w y))) :
    ∀ y, -a M.dim * flatLap w y = r * w y ^ p M.dim := by
  intro y
  have hd : (2 : ℝ) < M.dim := by exact_mod_cast s.dim_ge
  have hp : 0 ≤ p M.dim := (div_pos (by positivity) (sub_pos.mpr hd)).le
  have h1 := ((hΔ y).const_mul (-a M.dim)).add
    (((s.lower_term hc y).comp hφ.tendsto_atTop).mul (hv.pointwise y))
  have h2 := ((hR.pointwise y).comp hφ.tendsto_atTop).mul
    ((hv.pointwise y).rpow_const (.inr hp))
  rw [zero_mul, add_zero] at h1
  exact tendsto_nhds_unique (h1.congr (fun j => s.scale_equation (φ j) y (hL _ _))) h2

end Slices

lemma localC2.jet_limit {n k : ℕ} {f : ℕ → Flat n → ℝ} {w : Flat n → ℝ}
    (h : localC2 f w) (hk : k ≤ 2) (y : Flat n) (m : Fin k → Flat n) :
    Tendsto (fun j => iteratedFDeriv ℝ k (f j) y m) atTop (𝓝 (iteratedFDeriv ℝ k w y m)) := by
  have hy : y ∈ Metric.closedBall (0 : Flat n) (‖y‖ + 1) := by simp [Metric.mem_closedBall]
  have ht := ((h _ (by positivity : 0 < ‖y‖ + 1)).2 k hk).tendsto_at hy
  have he : Continuous (fun A : Flat n [×k]→L[ℝ] ℝ => A m) := by fun_prop
  exact (he.tendsto _).comp ht

/-- Pointwise passage to the flat operator after writing the rescaled Laplacians
in nondivergence form. Coefficients only need to converge at the point in question. -/
lemma trace_limit {n : ℕ} {f : ℕ → Flat n → ℝ} {w : Flat n → ℝ}
    (h : localC2 f w) (hw : ContDiff ℝ 2 w) (y : Flat n)
    (A : ℕ → Fin n → Fin n → ℝ) (b : ℕ → Fin n → ℝ)
    (hA : ∀ i l, Tendsto (fun j => A j i l) atTop (𝓝 (if i = l then 1 else 0)))
    (hb : ∀ i, Tendsto (fun j => b j i) atTop (𝓝 0)) :
    Tendsto (fun j => (∑ i, ∑ l, A j i l * iteratedFDeriv ℝ 2 (f j) y
        ![coordinate n i, coordinate n l]) +
      ∑ i, b j i * iteratedFDeriv ℝ 1 (f j) y ![coordinate n i])
      atTop (𝓝 (flatLap w y)) := by
  have hd (i l : Fin n) : iteratedFDeriv ℝ 2 w y ![coordinate n i, coordinate n l] =
      secondPartial w i l y := by
    have hh := hw.differentiable_iteratedFDeriv (m := 1) (by norm_num) y
    rw [hh.iteratedFDeriv_succ_apply_left']
    simp [iteratedFDeriv_one_apply, secondPartial, firstPartial]
    rfl
  have h1 := tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun l _ =>
      (hA i l).mul (h.jet_limit (k := 2) le_rfl y ![coordinate n i, coordinate n l])
  have h2 := tendsto_finsetSum Finset.univ fun i _ =>
    (hb i).mul (h.jet_limit (k := 1) (by decide) y ![coordinate n i])
  simpa [hd, flatLap_eq_trace hw] using h1.add h2

/-- Pass the coordinate equation and the mass inequality to a local C² limit.
The strong minimum principle upgrades nonnegativity to strict positivity. -/
lemma Slices.limit_properties {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M}
    (s : Slices P g₀) {φ : ℕ → ℕ} {w : Flat M.dim → ℝ} {r β : ℝ}
    (hr : 0 < r) (hR : curvatureLimit s.R r β)
    (hc : Continuous (scalar g₀))
    (hL : ∀ j z, L₀ g₀ (s.u j (s.t j)) z =
      scalar (s.g j (s.t j)) z * s.u j (s.t j) z ^ p M.dim)
    (hφ : StrictMono φ) (hv : localC2 (s.v ∘ φ) w) (hw : ContDiff ℝ 2 w)
    (A : ℕ → Flat M.dim → Fin M.dim → Fin M.dim → ℝ)
    (b : ℕ → Flat M.dim → Fin M.dim → ℝ)
    (hA : ∀ y i l, Tendsto (fun j => A j y i l) atTop (𝓝 (if i = l then 1 else 0)))
    (hb : ∀ y i, Tendsto (fun j => b j y i) atTop (𝓝 0))
    (hop : ∀ y, ∀ᶠ j in atTop, s.scaledLap j y =
      (∑ i, ∑ l, A j y i l * iteratedFDeriv ℝ 2 (s.v j) y
        ![coordinate M.dim i, coordinate M.dim l]) +
      ∑ i, b j y i * iteratedFDeriv ℝ 1 (s.v j) y ![coordinate M.dim i])
    (J : ℕ → Flat M.dim → ℝ)
    (hJ : ∀ y, Tendsto (fun j => J j y) atTop (𝓝 1))
    (hm : ∀ j, AEMeasurable (fun y => ENNReal.ofReal (s.v j y ^ q M.dim * J j y))
      MeasureTheory.volume)
    (hmass : ∀ j, (∫⁻ y, ENNReal.ofReal (s.v j y ^ q M.dim * J j y)) ≤
      ENNReal.ofReal (volume P g₀)) (hV : 0 ≤ volume P g₀) :
    w 0 = 1 ∧ (∀ y, 0 < w y ∧ w y ≤ 1) ∧
      (∀ y, -a M.dim * flatLap w y = r * w y ^ p M.dim) ∧
      Integrable (fun y => w y ^ q M.dim) ∧ (∫ y, w y ^ q M.dim) ≤ volume P g₀ := by
  have hΔ (y : Flat M.dim) : Tendsto (fun j => s.scaledLap (φ j) y) atTop
      (𝓝 (flatLap w y)) := by
    have ht := trace_limit hv hw y (fun j => A (φ j) y) (fun j => b (φ j) y)
      (fun i l => (hA y i l).comp hφ.tendsto_atTop) (fun i => (hb y i).comp hφ.tendsto_atTop)
    exact ht.congr' ((hφ.tendsto_atTop.eventually (hop y)).mono fun _ he => he.symm)
  have he := s.limit_equation hφ hv hR hc hL hΔ
  obtain ⟨h0, hbound⟩ := s.limit_bounds hv
  have hp := positive_limit s.dim_ge hw h0 (fun y => (hbound y).1) hr he
  exact ⟨h0, fun y => ⟨hp y, (hbound y).2⟩, he,
    mass_of_density_limit (J := J ∘ φ) hv hw.continuous hp
      (fun y => (hJ y).comp hφ.tendsto_atTop) (fun j => hm (φ j))
      (fun j => hmass (φ j)) hV⟩

end IndexGeometry.GEO12.Yamabe
namespace IndexGeometry.GEO12.Yamabe
open Set Metric TopologicalSpace
variable {n : ℕ}

section
variable {Y : Type} [NormedAddCommGroup Y] [ProperSpace Y]

/-- Local bounds and a common modulus of continuity on the tail of each ball. -/
def localControl (F : ℕ → Flat n → Y) : Prop :=
  ∀ R : ℝ, 0 < R →
    (∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Flat n) R, ‖F j x‖ ≤ C) ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop,
      ∀ x ∈ closedBall (0 : Flat n) R, ∀ y ∈ closedBall (0 : Flat n) R,
        dist x y < δ → dist (F j x) (F j y) < ε

lemma localControl.extract {F : ℕ → Flat n → Y} (h : localControl F) :
    ∃ (φ : ℕ → ℕ) (g : Flat n → Y), StrictMono φ ∧
      ∀ R : ℝ, 0 < R → TendstoUniformlyOn (F ∘ φ) g atTop (closedBall 0 R) := by
  obtain ⟨d, hd⟩ := exists_dense_seq (Flat n)
  have bdd (i : ℕ) : ∃ C : ℝ, ∀ j, F j (d i) ∈ closedBall (0 : Y) C := by
    obtain ⟨C, hC⟩ := (h (‖d i‖ + 1) (by positivity)).1
    have hbound : IsBoundedUnder (· ≤ ·) atTop (fun j => ‖F j (d i)‖) :=
      isBoundedUnder_of_eventually_le (a := C) (hC.mono fun j hj => hj _ (by simp [mem_closedBall]))
    obtain ⟨B,hB⟩ := hbound.bddAbove_range
    exact ⟨B, fun j => by rw [mem_closedBall, dist_zero_right]; exact hB (mem_range_self j)⟩
  choose C hC using bdd
  obtain ⟨g, -, φ, hφ, hlim⟩ :=
    (isCompact_pi_infinite (fun i => isCompact_closedBall (0 : Y) (C i))).tendsto_subseq
      (x := fun j i => F j (d i)) (fun j i => hC i j)
  have hc (i : ℕ) : CauchySeq (fun j => F (φ j) (d i)) :=
    (tendsto_pi_nhds.mp hlim i).cauchySeq
  have hu (R : ℝ) (hR : 0 < R) : UniformCauchySeqOn (F ∘ φ) atTop (closedBall 0 R) := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,hmod⟩ := (h (R+1) (by positivity)).2 (ε/3) (by positivity)
    obtain ⟨t,ht⟩ := (isCompact_closedBall (0 : Flat n) R).elim_finite_subcover
      (fun i => ball (d i) (min δ 1)) (fun i => isOpen_ball) (fun x _ =>
        let ⟨i,hi⟩ := hd.exists_dist_lt x (lt_min hδ one_pos)
        mem_iUnion.mpr ⟨i,mem_ball.mpr hi⟩)
    have hall : ∀ᶠ p : ℕ × ℕ in atTop, ∀ i ∈ t,
        dist (F (φ p.1) (d i)) (F (φ p.2) (d i)) < ε/3 := by
      apply (eventually_all_finset t).mpr
      intro i _
      exact eventually_atTop_prod_self'.mpr (Metric.cauchySeq_iff.mp (hc i) _ (by positivity))
    obtain ⟨N,hN⟩ := eventually_atTop_prod_self'.mp hall
    obtain ⟨K,hK⟩ := eventually_atTop.1 (hφ.tendsto_atTop.eventually hmod)
    refine ⟨max N K, fun m hm l hl x hx => ?_⟩
    obtain ⟨i,hit,hi⟩ := mem_iUnion₂.mp (ht hx)
    have hd' := lt_min_iff.mp (mem_ball.mp hi)
    have hx' := closedBall_subset_closedBall (by linarith : R ≤ R+1) hx
    have hi' : d i ∈ closedBall (0 : Flat n) (R+1) := by
      rw [mem_closedBall]
      exact (dist_triangle_left _ _ x).trans (by
        have := mem_closedBall.mp hx
        linarith [hd'.2])
    have h1 := hK m (le_trans (le_max_right _ _) hm) x hx' _ hi' hd'.1
    have h2 := hK l (le_trans (le_max_right _ _) hl) x hx' _ hi' hd'.1
    have h3 := hN m (le_trans (le_max_left _ _) hm) l (le_trans (le_max_left _ _) hl) i hit
    simp only [Function.comp_apply]
    rw [dist_comm] at h2
    exact (dist_triangle4 _ (F (φ m) (d i)) (F (φ l) (d i)) _).trans_lt (by linarith)
  have ht (x : Flat n) := cauchySeq_tendsto_of_complete
    ((hu (‖x‖ + 1) (by positivity)).cauchySeq (x := x) (by simp [mem_closedBall]))
  choose w hw using ht
  exact ⟨φ,w,hφ,fun R hR => (hu R hR).tendstoUniformlyOn_of_tendsto (fun x _ => hw x)⟩
end

lemma localControl.prod {A B : Type} [NormedAddCommGroup A] [NormedAddCommGroup B]
    {F : ℕ → Flat n → A} {G : ℕ → Flat n → B} (hf : localControl F) (hg : localControl G) :
    localControl (fun j x => (F j x, G j x)) := by
  intro R hR
  obtain ⟨⟨a,ha⟩,h1⟩ := hf R hR
  obtain ⟨⟨b,hb⟩,h2⟩ := hg R hR
  constructor
  · refine ⟨max a b, ?_⟩
    filter_upwards [ha,hb] with j hja hjb x hx
    exact max_le_max (hja x hx) (hjb x hx)
  intro ε hε
  obtain ⟨d,hd,H⟩ := h1 ε hε
  obtain ⟨e,he,K⟩ := h2 ε hε
  refine ⟨min d e, lt_min hd he, ?_⟩
  filter_upwards [H,K] with j hj kj x hx y hy hxy
  exact max_lt (hj x hx y hy (lt_min_iff.mp hxy).1) (kj x hx y hy (lt_min_iff.mp hxy).2)

section
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℕ → Flat n → Y} {g : Flat n → Y}
    {D : ℕ → Flat n → Flat n →L[ℝ] Y} {d : Flat n → Flat n →L[ℝ] Y}

def ballLimit (F : ℕ → Flat n → Y) (g : Flat n → Y) : Prop :=
  ∀ R : ℝ, 0 < R → TendstoUniformlyOn F g atTop (closedBall 0 R)

omit [NormedSpace ℝ Y] in
lemma ballLimit.map {Z : Type} [NormedAddCommGroup Z] {u : Y → Z}
    (h : ballLimit F g) (hu : UniformContinuous u) :
    ballLimit (fun j => u ∘ F j) (u ∘ g) :=
  fun R hR => hu.comp_tendstoUniformlyOn (h R hR)

lemma ballLimit.derivative (h : ballLimit F g) (h' : ballLimit D d)
    (hD : ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Flat n) R,
      HasFDerivAt (F j) (D j x) x) (x : Flat n) : HasFDerivAt g (d x) x := by
  let R := ‖x‖ + 1
  have hR : 0 < R := by unfold R; positivity
  have hx : closedBall (0 : Flat n) R ∈ 𝓝 x :=
    mem_of_superset (isOpen_ball.mem_nhds (show x ∈ ball 0 R by simp [mem_ball,R]))
      ball_subset_closedBall
  refine hasFDerivAt_of_tendstoUniformlyOnFilter (f := F)
    ((h' R hR).tendstoUniformlyOnFilter.mono_right (le_principal_iff.mpr hx)) ?_ ?_
  · filter_upwards [(hD R hR).prod_mk (eventually_mem_set.mpr hx)] with p hp
    exact hp.1 _ hp.2
  · exact (eventually_mem_set.mpr hx).mono fun _ hy => (h R hR).tendsto_at hy

lemma ballLimit.zero (h : ballLimit F g) :
    ballLimit (fun j => iteratedFDeriv ℝ 0 (F j)) (iteratedFDeriv ℝ 0 g) := by
  simp only [iteratedFDeriv_zero_eq_comp]
  exact h.map (continuousMultilinearCurryFin0 ℝ (Flat n) Y).symm.isometry.uniformContinuous

lemma ballLimit.succ {k : ℕ}
    (h : ballLimit (fun j => iteratedFDeriv ℝ k (fderiv ℝ (F j)))
      (iteratedFDeriv ℝ k (fderiv ℝ g))) :
    ballLimit (fun j => iteratedFDeriv ℝ (k+1) (F j)) (iteratedFDeriv ℝ (k+1) g) := by
  have eq (u : Flat n → Y) : iteratedFDeriv ℝ (k+1) u =
      (continuousMultilinearCurryRightEquiv' ℝ k (Flat n) Y).symm ∘
      iteratedFDeriv ℝ k (fderiv ℝ u) := funext fun _ => iteratedFDeriv_succ_eq_comp_right
  simp only [eq]
  exact h.map (continuousMultilinearCurryRightEquiv' ℝ k (Flat n) Y).symm.isometry.uniformContinuous
end

lemma extractC2 {F : ℕ → Flat n → ℝ}
    (hs : ∀ R : ℝ, 0 < R → ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Flat n) R,
      ContDiffAt ℝ 2 (F j) x)
    (h0 : localControl F)
    (h1 : localControl (fun j => fderiv ℝ (F j)))
    (h2 : localControl (fun j => fderiv ℝ (fderiv ℝ (F j)))) :
    ∃ (φ : ℕ → ℕ) (w : Flat n → ℝ), StrictMono φ ∧ localC2 (F ∘ φ) w ∧ ContDiff ℝ 2 w := by
  obtain ⟨φ, W, hφ, h⟩ := (h0.prod (h1.prod h2)).extract
  let w := fun x => (W x).1
  let d := fun x => (W x).2.1
  let e := fun x => (W x).2.2
  let f := F ∘ φ
  have hu : ballLimit (fun j x => (f j x, fderiv ℝ (f j) x, fderiv ℝ (fderiv ℝ (f j)) x)) W := h
  have hw : ballLimit f w := hu.map uniformContinuous_fst
  have hd : ballLimit (fun j => fderiv ℝ (f j)) d :=
    hu.map (uniformContinuous_fst.comp uniformContinuous_snd)
  have he : ballLimit (fun j => fderiv ℝ (fderiv ℝ (f j))) e :=
    hu.map (uniformContinuous_snd.comp uniformContinuous_snd)
  have hf (R : ℝ) (hR : 0 < R) : ∀ᶠ j in atTop,
      ∀ x ∈ closedBall (0 : Flat n) R, ContDiffAt ℝ 2 (f j) x :=
    hφ.tendsto_atTop.eventually (hs R hR)
  have dw : ∀ x, HasFDerivAt w (d x) x := hw.derivative hd fun R hR =>
    (hf R hR).mono fun j hj x hx => ((hj x hx).differentiableAt (by norm_num)).hasFDerivAt
  have dd : ∀ x, HasFDerivAt d (e x) x := hd.derivative he fun R hR =>
    (hf R hR).mono fun j hj x hx =>
      (((hj x hx).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have ce : Continuous e := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hr : 0 < ‖x‖ + 1 := by positivity
    have hce := (he _ hr).continuousOn ((hf _ hr).mono fun j hj y hy =>
      (((hj y hy).fderiv_right (m := 1) le_rfl).fderiv_right (m := 0)
        (by simp)).continuousAt.continuousWithinAt).frequently
    exact hce.continuousAt (mem_of_superset (isOpen_ball.mem_nhds
      (show x ∈ ball 0 (‖x‖ + 1) by simp [mem_ball])) ball_subset_closedBall)
  have hwd : fderiv ℝ w = d := funext fun x => (dw x).fderiv
  have hde : fderiv ℝ d = e := funext fun x => (dd x).fderiv
  refine ⟨φ,w,hφ,?_,?_⟩
  · intro R hR
    refine ⟨(hf R hR).mono (fun j hj x hx => (hj x hx).contDiffWithinAt), ?_⟩
    intro k hk
    have h1' : ballLimit (fun j => fderiv ℝ (f j)) (fderiv ℝ w) := hwd.symm ▸ hd
    have h2' : ballLimit (fun j => fderiv ℝ (fderiv ℝ (f j))) (fderiv ℝ (fderiv ℝ w)) := by
      rw [hwd,hde]
      exact he
    interval_cases k
    · exact hw.zero R hR
    · exact h1'.zero.succ R hR
    · exact h2'.zero.succ.succ R hR
  · apply (contDiff_succ_iff_fderiv (n := 1)).mpr
    refine ⟨fun x => (dw x).differentiableAt, by simp, ?_⟩
    rw [hwd]
    apply (contDiff_succ_iff_fderiv (n := 0)).mpr
    exact ⟨fun x => (dd x).differentiableAt, by simp, contDiff_zero.mpr (hde.symm ▸ ce)⟩
open P201Specs P201Specs.Elliptic
open P201Specs.Elliptic.NewtonHessian P201Specs.Elliptic.PoissonSchauder
open P201.Elliptic.PoissonSchauder P201.Elliptic.BallSchauderSolvability

lemma localControl.of_holder {Y : Type} [NormedAddCommGroup Y]
    {F : ℕ → Flat n → Y} {α : ℝ} (hα : 0 < α)
    (h : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ j in atTop,
      (∀ x ∈ closedBall (0 : Flat n) R, ‖F j x‖ ≤ C) ∧
      ∀ x ∈ closedBall (0 : Flat n) R, ∀ y ∈ closedBall (0 : Flat n) R,
        ‖F j x - F j y‖ ≤ C * dist x y ^ α) : localControl F := by
  intro R hR
  obtain ⟨C,hC⟩ := h R hR
  refine ⟨⟨C,hC.mono fun _ hj => hj.1⟩, ?_⟩
  intro ε hε
  have ht : Tendsto (fun t : ℝ => C * t ^ α) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hα.ne'] using
      ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).rpow_const (p := α) (.inr hα.le)).const_mul C
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hC] with j hj x hx y hy hxy
  rw [dist_eq_norm]
  exact (hj.2 x hx y hy).trans_lt (hsmall (by simpa using hxy : dist (dist x y) 0 < δ))

lemma localControl.of_derivative {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : ℕ → Flat n → Y}
    (h : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ j in atTop, ∀ x ∈ closedBall (0 : Flat n) R,
      DifferentiableAt ℝ (F j) x ∧ ‖F j x‖ ≤ C ∧ ‖fderiv ℝ (F j) x‖ ≤ C) :
    localControl F := by
  apply localControl.of_holder (α := 1) one_pos
  intro R hR
  obtain ⟨C,hC⟩ := h R hR
  refine ⟨C,?_⟩
  filter_upwards [hC] with j hj
  refine ⟨fun x hx => (hj x hx).2.1, fun x hx y hy => ?_⟩
  rw [Real.rpow_one, dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hj z hz).1) (fun z hz => (hj z hz).2.2) hy hx

lemma hessian_holder_bound {u : Flat n → ℝ} {s : Set (Flat n)} {α C : ℝ}
    (hu : IsC2HolderOn α u s) (hC : c2HolderNormOn α u s ≤ C)
    {x y : Flat n} (hx : x ∈ s) (hy : y ∈ s)
    (dx : ContDiffAt ℝ 2 u x) (dy : ContDiffAt ℝ 2 u y) :
    ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) y‖ ≤
      ((n : ℝ) * (n * C)) * dist x y ^ α := by
  have eq (z : Flat n) (dz : ContDiffAt ℝ 2 u z) (i l : Fin n) :
      fderiv ℝ (fderiv ℝ u) z (coordinate n i) (coordinate n l) = multiPartial u {i,l} z := by
    rw [← secondPartial_eq_fderiv_fderiv
      ((dz.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)]
    exact P201.Elliptic.VariableSchauder.secondPartial_eq_multiPartial dz i l
  have hb (i l : Fin n) := ((c2HolderNormOn_components α u s).2.2 i l).trans hC
  refine (norm_clm_le_sum_coordinates _).trans ?_
  have hc : ((n : ℝ) * (n * C)) * dist x y ^ α =
      ∑ _i : Fin n, ∑ _l : Fin n, C * dist x y ^ α := by simp [mul_assoc]
  rw [hc]
  apply Finset.sum_le_sum
  intro i _
  refine (norm_clm_le_sum_coordinates _).trans (Finset.sum_le_sum fun l _ => ?_)
  simp only [sub_apply, eq x dx, eq y dy]
  exact ((holder_bounds_by_normOn (hu.2.2.2 i l)).2.2 x hx y hy).trans
    (mul_le_mul_of_nonneg_right (hb i l) (by positivity))

/-- Schauder bounds on fixed open balls suffice, even if the starting
index of the bound depends on the ball. -/
lemma extract_of_schauder {F : ℕ → Flat n → ℝ} {α : ℝ} (hα : 0 < α)
    (h : ∀ R : ℝ, 0 < R → ∃ C : ℝ, ∀ᶠ j in atTop,
      IsC2HolderOn α (F j) (ball 0 R) ∧ c2HolderNormOn α (F j) (ball 0 R) ≤ C) :
    ∃ (φ : ℕ → ℕ) (w : Flat n → ℝ), StrictMono φ ∧ localC2 (F ∘ φ) w ∧ ContDiff ℝ 2 w := by
  have aux (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, ∀ᶠ j in atTop,
      (∀ x ∈ closedBall (0 : Flat n) R, ContDiffAt ℝ 2 (F j) x ∧
        ‖F j x‖ ≤ C ∧ ‖fderiv ℝ (F j) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (F j)) x‖ ≤ C) ∧
      ∀ x ∈ closedBall (0 : Flat n) R, ∀ y ∈ closedBall (0 : Flat n) R,
        ‖fderiv ℝ (fderiv ℝ (F j)) x - fderiv ℝ (fderiv ℝ (F j)) y‖ ≤ C * dist x y ^ α := by
    obtain ⟨B,hB⟩ := h (R+1) (by positivity)
    let S := ball (0 : Flat n) (R+1)
    have sub : closedBall (0 : Flat n) R ⊆ S := closedBall_subset_ball (by linarith)
    let D := (n : ℝ) * (n * B)
    let C := max (max B (n * B)) D
    have hb : B ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    have hc : (n : ℝ) * B ≤ C := le_trans (le_max_right _ _) (le_max_left _ _)
    have hd : D ≤ C := le_max_right _ _
    refine ⟨C,?_⟩
    filter_upwards [hB] with j hj
    have diff (x : Flat n) (hx : x ∈ closedBall (0 : Flat n) R) :=
      hj.1.1.contDiffAt (isOpen_ball.mem_nhds (sub hx))
    obtain ⟨h0,h1,h2⟩ := c2HolderNormOn_components α (F j) S
    constructor
    · intro x hx
      refine ⟨diff x hx,(P201.Elliptic.PoissonSchauder.norm_le_supNormOn hj.1.2.1 (sub hx)).trans
        (h0.trans (hj.2.trans hb)),?_,?_⟩
      · refine (norm_fderiv_le_sum_multiPartial (F j) x).trans (le_trans ?_ hc)
        have e : (n : ℝ) * B = ∑ _i : Fin n, B := by simp
        rw [e]
        exact Finset.sum_le_sum fun i _ =>
          (P201.Elliptic.PoissonSchauder.norm_le_supNormOn (hj.1.2.2.1 i) (sub hx)).trans ((h1 i).trans hj.2)
      · refine (norm_fderiv_fderiv_le_sum_multiPartial (diff x hx)).trans (le_trans ?_ hd)
        have e : D = ∑ _i : Fin n, ∑ _l : Fin n, B := by simp [D]
        rw [e]
        exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ =>
          ((holder_bounds_by_normOn (hj.1.2.2.2 i l)).2.1 _ (sub hx)).trans ((h2 i l).trans hj.2)
    · intro x hx y hy
      exact (hessian_holder_bound hj.1 hj.2 (sub hx) (sub hy) (diff x hx) (diff y hy)).trans
        (mul_le_mul_of_nonneg_right hd (by positivity))
  apply extractC2
  · intro R hR
    exact (aux R hR).choose_spec.mono fun j hj x hx => (hj.1 x hx).1
  · apply localControl.of_derivative
    intro R hR
    obtain ⟨C,hC⟩ := aux R hR
    refine ⟨C,hC.mono fun j hj x hx => ?_⟩
    obtain ⟨dt,h0,h1,_⟩ := hj.1 x hx
    exact ⟨dt.differentiableAt (by norm_num), h0, h1⟩
  · apply localControl.of_derivative
    intro R hR
    obtain ⟨C,hC⟩ := aux R hR
    refine ⟨C,hC.mono fun j hj x hx => ?_⟩
    obtain ⟨dt,_,h1,h2⟩ := hj.1 x hx
    exact ⟨(dt.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero,h1,h2⟩
  · apply localControl.of_holder hα
    intro R hR
    obtain ⟨C,hC⟩ := aux R hR
    exact ⟨C,hC.mono fun j hj => ⟨fun x hx => (hj.1 x hx).2.2.2, hj.2⟩⟩
open P201Specs.Elliptic.VariableSchauder
open P201.Elliptic.VariableSchauder (HolderBoundsOn)

lemma power_lipschitz {p x y : ℝ} (hp : 1 ≤ p) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) : ‖x ^ p - y ^ p‖ ≤ p * ‖x - y‖ := by
  apply (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (f := fun z : ℝ => z ^ p) (fun z _ =>
      (Real.hasDerivAt_rpow_const (.inr hp)).differentiableAt) _ hy hx
  intro z hz
  rw [(Real.hasDerivAt_rpow_const (.inr hp)).deriv, Real.norm_of_nonneg
    (mul_nonneg (zero_le_one.trans hp) (Real.rpow_nonneg hz.1 _))]
  exact mul_le_of_le_one_right (zero_le_one.trans hp)
    (Real.rpow_le_one hz.1 hz.2 (sub_nonneg.mpr hp))

lemma forcing_bound {v R : Flat n → ℝ} {p β B L : ℝ} {S : Set (Flat n)}
    (hp : 1 ≤ p) (hv : ∀ x, v x ∈ Icc (0:ℝ) 1)
    (hL : 0 ≤ L) (hl : ∀ x ∈ S, ∀ y ∈ S, ‖v x - v y‖ ≤ L * dist x y ^ β)
    (hR : HolderBoundsOn β R S B 1) :
    HolderBoundsOn β (fun x => -(R x * v x ^ p)) S (B * 1) (B * (p * L) + 1 * 1) := by
  have hg : HolderBoundsOn β (fun x => v x ^ p) S 1 (p * L) := by
    refine ⟨one_pos.le,mul_nonneg (zero_le_one.trans hp) hL,?_,?_⟩
    · intro x _
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv x).1 _)]
      exact Real.rpow_le_one (hv x).1 (hv x).2 (zero_le_one.trans hp)
    intro x hx y hy
    rw [mul_assoc]
    exact (power_lipschitz hp (hv x) (hv y)).trans
      (mul_le_mul_of_nonneg_left (hl x hx y hy) (zero_le_one.trans hp))
  exact (hR.mul hg).neg

lemma curvatureLimit.control {R : ℕ → Flat n → ℝ} {r β : ℝ}
    (h : curvatureLimit R r β) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ j in atTop, HolderBoundsOn β (R j) (ball 0 b) (1 + |r|) 1 := by
  filter_upwards [h b hb 1 one_pos] with j hj
  refine ⟨by positivity,one_pos.le,?_,?_⟩
  · intro x hx
    have h1 := (hj x (ball_subset_closedBall hx)).1
    rw [Real.norm_eq_abs]
    linarith [abs_sub_abs_le_abs_sub (R j x) r]
  intro x hx y hy
  rw [Real.norm_eq_abs]
  exact (hj x (ball_subset_closedBall hx)).2 y (ball_subset_closedBall hy)

lemma extract_semilinear {v R : ℕ → Flat n → ℝ} {r β p : ℝ}
    (hn : 1 ≤ n) (hβ : 0 < β) (hβ' : β < 1) (hp : 1 ≤ p)
    (hR : curvatureLimit R r β) (hv : ∀ j x, v j x ∈ Icc (0:ℝ) 1)
    (hL : ∀ b : ℝ, 0 < b → ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ j in atTop,
      ∀ x ∈ ball (0 : Flat n) b, ∀ y ∈ ball (0 : Flat n) b,
        ‖v j x - v j y‖ ≤ L * dist x y ^ β)
    (hchart : ∀ b : ℝ, 0 < b → ∃ ell K : ℝ, 0 < ell ∧ 0 ≤ K ∧ ∀ᶠ j in atTop,
      ∃ (A : Flat n → Matrix (Fin n) (Fin n) ℝ) (B : Flat n → Flat n) (c : Flat n → ℝ),
        UniformlyEllipticOn ell A (ball 0 b) ∧ CoefficientsHolderOn β A B c (ball 0 b) ∧
        coefficientNormOn β A B c (ball 0 b) ≤ K ∧ ContDiffOn ℝ 2 (v j) (ball 0 b) ∧
        ∀ x ∈ ball (0 : Flat n) b, nondivergenceOperator A B c (v j) x = -(R j x * v j x ^ p)) :
    ∃ (φ : ℕ → ℕ) (w : Flat n → ℝ), StrictMono φ ∧ localC2 (v ∘ φ) w ∧ ContDiff ℝ 2 w := by
  apply extract_of_schauder hβ
  intro b hb
  let Ω : Domain n := ⟨ball 0 (b+1), isOpen_ball⟩
  let V : Domain n := ⟨ball 0 b, isOpen_ball⟩
  have hb' : 0 < b+1 := by positivity
  obtain ⟨ell,K,hell,hK,hA⟩ := hchart (b+1) hb'
  obtain ⟨L,hLp,hl⟩ := hL (b+1) hb'
  have hsub : closure (V : Set (Space n)) ⊆ (Ω : Set (Space n)) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith : b < b+1))
  obtain ⟨C,hC,est⟩ := P201.Elliptic.SchauderRegularity.interior_estimate
    hn β hβ hβ' Ω V Ω isBounded_ball hsub le_rfl ell K hell hK
  refine ⟨C * (1 + ((1 + |r|) * 1 + ((1 + |r|) * (p * L) + 1 * 1))), ?_⟩
  filter_upwards [hA,hl,hR.control _ hb'] with j hj hlj hrj
  obtain ⟨A,B,c,ha,hcoef,hbound,hs,heq⟩ := hj
  have hloc : CoefficientsHolderLoc β A B c Ω :=
    ⟨fun i l => isHolderLoc_of_isHolderOn (hcoef.1 i l),
      fun i => isHolderLoc_of_isHolderOn (hcoef.2.1 i),isHolderLoc_of_isHolderOn hcoef.2.2⟩
  have hforce := forcing_bound hp (hv j) hLp hlj hrj
  have hnorm (x : Flat n) (_ : x ∈ Ω) : ‖v j x‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (hv j x).1]
    exact (hv j x).2
  obtain ⟨hreg, hest⟩ := est A B c ha hloc hcoef hbound (v j) _ hs
    (isHolderLoc_of_isHolderOn hforce.isHolderOn) heq ⟨1,zero_le_one,hnorm⟩ hforce.isHolderOn
  refine ⟨hreg,hest.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC.le)⟩
  · exact P201.Elliptic.NewtonHessian.supNormOn_le zero_le_one hnorm
  · exact add_le_add hforce.norm_bounds.1 hforce.norm_bounds.2
open P201Specs.Elliptic.SchauderRegularity

lemma holder_of_gradient {v : Flat n → ℝ} {β D : ℝ} {S : Set (Flat n)}
    (hβ : 0 < β) (hβ' : β < 1) (hD : 0 ≤ D)
    (hv : ∀ x, v x ∈ Icc (0:ℝ) 1) (hS : Convex ℝ S)
    (hd : ∀ x ∈ S, DifferentiableAt ℝ v x)
    (hg : ∀ x ∈ S, ‖fderiv ℝ v x‖ ≤ D) :
    ∀ x ∈ S, ∀ y ∈ S, ‖v x - v y‖ ≤ (D+1) * dist x y ^ β := by
  intro x hx y hy
  rcases le_total (dist x y) 1 with h | h
  · have he : dist x y ≤ dist x y ^ β := by
      simpa using (Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h hβ.le hβ'.le)
    have ht := hS.norm_image_sub_le_of_norm_fderiv_le hd hg hy hx
    exact ht.trans (mul_le_mul (by linarith) (by rwa [← dist_eq_norm]) (norm_nonneg _) (by linarith))
  · have hl : ‖v x - v y‖ ≤ 1 := by
      rw [Real.norm_eq_abs,abs_le]
      constructor <;> linarith [(hv x).1,(hv x).2,(hv y).1,(hv y).2]
    exact hl.trans (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow h hβ.le))

lemma scaled_gradient_le {v : Flat n → ℝ} {β r : ℝ} {x : Flat n}
    (hr : 0 < r) (hv : IsC2HolderOn β v (ball x r)) :
    r * ‖fderiv ℝ v x‖ ≤ scaledSolutionNorm β r v (ball x r) := by
  have h1 : ‖fderiv ℝ v x‖ ≤ firstDerivativeNormOn v (ball x r) :=
    (norm_fderiv_le_sum_multiPartial v x).trans (Finset.sum_le_sum fun i _ =>
      P201.Elliptic.PoissonSchauder.norm_le_supNormOn (hv.2.2.1 i) (mem_ball_self hr))
  have h2 : 0 ≤ secondDerivativeNormOn v (ball x r) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      P201.Elliptic.PoissonSchauder.supNormOn_nonneg _ _
  have h3 : 0 ≤ secondDerivativeSeminormOn β v (ball x r) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      P201.Elliptic.PoissonSchauder.holderSeminormOn_nonneg _ _ _
  unfold scaledSolutionNorm
  exact ((mul_le_mul_of_nonneg_left h1 hr.le).trans
    (le_add_of_nonneg_left (P201.Elliptic.PoissonSchauder.supNormOn_nonneg v (ball x r)))).trans
    ((le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) h2)).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hr.le _) h3)))

lemma scaled_source_le {v f : Flat n → ℝ} {β r B H : ℝ} {S : Set (Flat n)}
    (hβ : 0 < β) (hr : 0 < r) (hr1 : r ≤ 1) (hv : ∀ x, v x ∈ Icc (0:ℝ) 1)
    (hf : HolderBoundsOn β f S B H) :
    scaledDataNorm β r v f S ≤ 1 + r ^ 2 * B + r ^ 2 * H := by
  have h2 : r ^ (2+β) ≤ r ^ (2:ℕ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith : (2:ℝ) ≤ 2 + β)
  exact add_le_add (add_le_add
    (P201.Elliptic.NewtonHessian.supNormOn_le zero_le_one (fun x _ =>
      by rw [Real.norm_of_nonneg (hv x).1]; exact (hv x).2))
    (mul_le_mul_of_nonneg_left hf.norm_bounds.1 (sq_nonneg _)))
    ((mul_le_mul_of_nonneg_left hf.norm_bounds.2 (Real.rpow_nonneg hr.le _)).trans
      (mul_le_mul_of_nonneg_right h2 hf.semi_nonneg))

lemma small_ball_estimate {β ell K p B : ℝ} (hn : 1 ≤ n)
    (hβ : 0 < β) (hβ' : β < 1) (hp : 1 ≤ p) (hell : 0 < ell) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set (Flat n))
      (a : Flat n → Matrix (Fin n) (Fin n) ℝ) (b : Flat n → Flat n) (c v R : Flat n → ℝ),
      UniformlyEllipticOn ell a S → CoefficientsHolderOn β a b c S →
      coefficientNormOn β a b c S ≤ K → ContDiffOn ℝ 2 v S →
      (∀ z ∈ S, nondivergenceOperator a b c v z = -(R z * v z ^ p)) →
      HolderBoundsOn β R S B 1 → (∀ x, v x ∈ Icc (0:ℝ) 1) →
      ∀ x r, 0 < r → r ≤ 1 → ball x (2*r) ⊆ S → ∀ D : ℝ, 0 ≤ D →
      (∀ y ∈ ball x (2*r), ‖fderiv ℝ v y‖ ≤ D) →
      r * ‖fderiv ℝ v x‖ ≤ C * (1 + r^2 * B + r^2 * (B * (p * (D+1)) + 1)) := by
  obtain ⟨C,hC,est⟩ := P201.Elliptic.VariableLocal.interior_ball_estimate hn β hβ hβ' ell K hell hK
  refine ⟨C,hC,?_⟩
  intro S a b c v R ha hb hk hv he hR hvb x r hr hr1 sub D hD hg
  let Ω : Domain n := ⟨ball x (2*r), isOpen_ball⟩
  have hU : UniformlyEllipticOn ell a Ω :=
    ⟨fun y hy => ha.1 y (sub hy),fun y hy => ha.2 y (sub hy)⟩
  have hloc : LocallyUniformlyEllipticOn a Ω := by
    intro y hy
    obtain ⟨ρ,hρ,hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen y hy
    exact ⟨ρ,hρ,hsub,ell,hell,fun z hz => hU.1 z (hsub hz),fun z hz => hU.2 z (hsub hz)⟩
  have hco : CoefficientsHolderOn β a b c Ω :=
    ⟨fun i l => P201.Elliptic.PoissonSchauder.isHolderOn_mono (hb.1 i l) sub,
     fun i => P201.Elliptic.PoissonSchauder.isHolderOn_mono (hb.2.1 i) sub,
     P201.Elliptic.PoissonSchauder.isHolderOn_mono hb.2.2 sub⟩
  have hcl : CoefficientsHolderLoc β a b c Ω :=
    ⟨fun i l => isHolderLoc_of_isHolderOn (hco.1 i l),
      fun i => isHolderLoc_of_isHolderOn (hco.2.1 i),isHolderLoc_of_isHolderOn hco.2.2⟩
  have hs : ContDiffOn ℝ 2 v Ω := hv.mono sub
  have hr' : HolderBoundsOn β R Ω B 1 :=
    ⟨hR.sup_nonneg,hR.semi_nonneg,fun z hz => hR.norm_le z (sub hz),
      fun y hy z hz => hR.diff_le y (sub hy) z (sub hz)⟩
  have hf := forcing_bound hp hvb (by positivity : 0 ≤ D+1)
    (holder_of_gradient hβ hβ' hD hvb (convex_ball x (2*r))
      (fun y hy => (hs.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by norm_num)) hg) hr'
  have eqn : ∀ y ∈ Ω, nondivergenceOperator a b c v y = -(R y * v y ^ p) :=
    fun y hy => he y (sub hy)
  have hreg := P201.Elliptic.SchauderRegularity.local_regularity hn β hβ hβ' Ω a b c v _
    hloc hcl hs (isHolderLoc_of_isHolderOn hf.isHolderOn) eqn
  have hu : IsBoundedOn v Ω :=
    ⟨1,zero_le_one,fun y _ => by rw [Real.norm_of_nonneg (hvb y).1]; exact (hvb y).2⟩
  obtain ⟨hclass,hest⟩ := est a b c x r hr hr1 hU.1 hU.2 hco.1 hco.2.1 hco.2.2
    (P201.Elliptic.VariableLocal.coefficient_norm_restrict hb hk sub) v _ hreg hu hf.isHolderOn eqn
  refine (scaled_gradient_le hr hclass).trans (hest.trans (mul_le_mul_of_nonneg_left ?_ hC.le))
  simpa only [mul_one] using scaled_source_le hβ hr hr1 hvb hf

private lemma absorb_gradient {C B p r G : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hp : 0 ≤ p)
    (hr : 0 < r) (hr1 : r ≤ 1) (hsmall : r ≤ 1 / (4*C*B*p+1)) (hG : 0 ≤ G)
    (he : r * G ≤ C * (1 + r^2 * B + r^2 * (B * (p * (2*G+1)) + 1))) :
    r * G ≤ 2 * C * (1+B+(B*p+1)) := by
  have hs : r * (4*C*B*p+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp hsmall
  have ht : 4*C*B*p*r ≤ 1 := by linarith
  have hm := mul_le_mul_of_nonneg_right ht (mul_nonneg hr.le hG)
  have hb := mul_le_mul_of_nonneg_right (show r^2 ≤ 1 by nlinarith)
    (show 0 ≤ C*(B + (B*p+1)) by positivity)
  linarith

/-- Maximize the gradient times a small multiple of the distance to the
boundary. On twice that scale the gradient is at most twice its central value. -/
lemma weighted_gradient {C B p T : ℝ} (hC : 0 < C) (hB : 0 ≤ B) (hp : 0 ≤ p) (hT : 0 < T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ G : Flat n → ℝ, (∀ x, 0 ≤ G x) →
      ContinuousOn G (closedBall 0 (T+1)) →
      (∀ x r, 0 < r → r ≤ 1 → ball x (2*r) ⊆ ball (0 : Flat n) (T+1) →
        (∀ y ∈ ball x (2*r), G y ≤ 2 * G x) →
        r * G x ≤ C * (1 + r^2 * B + r^2 * (B * (p * (2*G x+1)) + 1))) →
      ∀ y ∈ ball (0 : Flat n) T, G y ≤ L := by
  let k := min (1/4 : ℝ) ((1 / (4*C*B*p+1)) / (T+1))
  have hk : 0 < k := by unfold k; positivity
  have hk1 : k ≤ 1/4 := min_le_left _ _
  have hk2 : k*(T+1) ≤ 1 / (4*C*B*p+1) :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let ρ : Flat n → ℝ := fun x => k * (T+1-‖x‖)
  let H := 2 * C * (1+B+(B*p+1))
  refine ⟨H/k,by unfold H; positivity,?_⟩
  intro G hn hc he
  obtain ⟨x,hx,hm⟩ := (isCompact_closedBall (0 : Flat n) (T+1)).exists_isMaxOn
    ⟨0,mem_closedBall_self (by positivity)⟩
    (show ContinuousOn (fun z => ρ z * G z) _ from
      (show Continuous ρ by unfold ρ; fun_prop).continuousOn.mul hc)
  change ∀ ⦃y⦄, y ∈ closedBall (0 : Flat n) (T+1) → ρ y * G y ≤ ρ x * G x at hm
  have hx' : ‖x‖ ≤ T+1 := by simpa [mem_closedBall] using hx
  have bound : ρ x * G x ≤ H := by
    rcases (mul_nonneg hk.le (sub_nonneg.mpr hx')).eq_or_lt with hz|hr
    · change 0 = ρ x at hz
      rw [← hz, zero_mul]
      unfold H
      positivity
    change 0 < ρ x at hr
    have hsmall : ρ x ≤ 1 / (4*C*B*p+1) :=
      (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg x)) hk.le).trans hk2
    have hr1 : ρ x ≤ 1 := hsmall.trans (div_le_self zero_le_one (by
      have : 0 ≤ 4*C*B*p := by positivity
      linarith))
    have hnear (y : Flat n) (hy : y ∈ ball x (2*ρ x)) : ρ x ≤ 2 * ρ y := by
      have hu := (abs_le.mp ((abs_norm_sub_norm_le y x).trans
        (by rw [← dist_eq_norm]; exact (mem_ball.mp hy).le : ‖y-x‖ ≤ 2*ρ x))).2
      have hv := mul_le_mul_of_nonneg_left hu hk.le
      have hw := mul_le_mul_of_nonneg_right hk1 hr.le
      unfold ρ at *
      linarith
    have sub : ball x (2*ρ x) ⊆ ball 0 (T+1) := by
      intro y hy
      have hy' : 0 < ρ y := by linarith [hnear y hy]
      exact mem_ball_zero_iff.mpr (sub_pos.mp (pos_of_mul_pos_right hy' hk.le))
    apply absorb_gradient hC hB hp hr hr1 hsmall (hn x)
    apply he _ _ hr hr1 sub
    intro y hy
    apply le_of_mul_le_mul_left _ hr
    calc
      ρ x * G y ≤ 2 * ρ y * G y := mul_le_mul_of_nonneg_right (hnear y hy) (hn y)
      _ ≤ ρ x * (2 * G x) := by linarith [hm (ball_subset_closedBall (sub hy))]
  intro y hy
  have hy' : k ≤ ρ y := by
    have hny := mem_ball_zero_iff.mp hy
    unfold ρ
    nlinarith
  rw [le_div_iff₀ hk, mul_comm]
  exact (mul_le_mul_of_nonneg_right hy' (hn y)).trans
    ((hm (ball_subset_closedBall (ball_subset_ball (by linarith : T ≤ T+1) hy))).trans bound)

/-- A scaled Schauder estimate at the maximum of the weighted gradient
absorbs the derivative term from the nonlinearity. The resulting uniform
Hölder control of the source allows a second estimate on fixed balls. -/
lemma compact_semilinear {v R : ℕ → Flat n → ℝ} {r β p : ℝ}
    (hn : 1 ≤ n) (hβ : 0 < β) (hβ' : β < 1) (hp : 1 ≤ p)
    (hR : curvatureLimit R r β) (hv : ∀ j x, v j x ∈ Icc (0:ℝ) 1)
    (hchart : ∀ b : ℝ, 0 < b → ∃ ell K : ℝ, 0 < ell ∧ 0 ≤ K ∧ ∀ᶠ j in atTop,
      ∃ (A : Flat n → Matrix (Fin n) (Fin n) ℝ) (B : Flat n → Flat n) (c : Flat n → ℝ),
        UniformlyEllipticOn ell A (ball 0 b) ∧ CoefficientsHolderOn β A B c (ball 0 b) ∧
        coefficientNormOn β A B c (ball 0 b) ≤ K ∧ ContDiffOn ℝ 2 (v j) (ball 0 b) ∧
        ∀ x ∈ ball (0 : Flat n) b, nondivergenceOperator A B c (v j) x = -(R j x * v j x ^ p)) :
    ∃ (φ : ℕ → ℕ) (w : Flat n → ℝ), StrictMono φ ∧ localC2 (v ∘ φ) w ∧ ContDiff ℝ 2 w := by
  refine extract_semilinear hn hβ hβ' hp hR hv ?_ hchart
  intro T hT
  have hT' : 0 < T+2 := by positivity
  obtain ⟨ell,K,hell,hK,hA⟩ := hchart (T+2) hT'
  obtain ⟨C,hC,hest⟩ := small_ball_estimate (B := 1+|r|) hn hβ hβ' hp hell hK
  obtain ⟨L,hL,hgrad⟩ := weighted_gradient (n := n) hC (by positivity : 0 ≤ 1 + |r|)
    (zero_le_one.trans hp) hT
  refine ⟨L+1,by positivity,?_⟩
  filter_upwards [hA,hR.control _ hT'] with j hj hr
  obtain ⟨a,b,c,ha,hb,hk,hs,he⟩ := hj
  have diff (z : Flat n) (hz : z ∈ ball (0 : Flat n) (T+2)) :=
    hs.contDiffAt (isOpen_ball.mem_nhds hz)
  have sub : closedBall (0 : Flat n) (T+1) ⊆ ball 0 (T+2) :=
    closedBall_subset_ball (by linarith)
  have sub' : ball (0 : Flat n) T ⊆ ball 0 (T+2) := ball_subset_ball (by linarith)
  apply holder_of_gradient hβ hβ' hL (hv j) (convex_ball _ _)
    (fun x hx => (diff x (sub' hx)).differentiableAt (by norm_num))
  apply hgrad (fun z => ‖fderiv ℝ (v j) z‖) (fun _ => norm_nonneg _)
  · intro x hx
    exact ((diff x (sub hx)).fderiv_right (m := 1) le_rfl).continuousAt.norm.continuousWithinAt
  · intro x ρ hρ hρ1 hsub hbound
    exact hest _ a b c (v j) (R j) ha hb hk hs he hr (hv j) x ρ hρ hρ1
      (hsub.trans (ball_subset_closedBall.trans sub)) _ (by positivity) hbound
namespace Slices
open _root_.IndexGeometry.GEO12.Geometry
variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)

lemma scalar_identity (j : ℕ) (z : M) :
    L₀ g₀ (s.u j (s.t j)) z = scalar (s.g j (s.t j)) z * s.u j (s.t j) z ^ p M.dim := by
  have h := Conformal.curvature M s.dim_ge g₀ (s.g j (s.t j)) (s.u j (s.t j))
    (slice (s.factors j) (s.time j)) (s.positive j)
    (fun y => ((s.factors j).2.2 _ (s.time j) y).2) z
  rw [critical s.dim_ge,q,add_sub_cancel_right] at h
  exact h.symm

lemma mass (j : ℕ) :
    integral P g₀ (fun z => s.u j (s.t j) z ^ q M.dim) = volume P g₀ :=
  (conservation M P (s.I j) g₀ (s.g j) (s.normalized j) _ (s.time j)).2 _ (s.factors j)

lemma volume_nonneg (P : ChartPartition M) (g₀ : RiemannianMetric M) : 0 ≤ volume P g₀ := by
  apply tsum_nonneg
  intro i
  apply MeasureTheory.integral_nonneg
  intro z
  exact mul_nonneg zero_le_one (Real.sqrt_nonneg _)

def potential (j : ℕ) (y : Flat M.dim) :=
  -(scale M.dim (s.U j) ^ 2 * scalar g₀ (s.point j y))

lemma chart_equation (j : ℕ) (x : Flat M.dim)
    {A : Flat M.dim → Matrix (Fin M.dim) (Fin M.dim) ℝ} {b : Flat M.dim → Flat M.dim}
    (hop : s.scaledLap j x = nondivergenceOperator A b 0 (s.v j) x) :
    nondivergenceOperator (a M.dim • A) (a M.dim • b) (s.potential j) (s.v j) x =
      -(s.R j x * s.v j x ^ p M.dim) := by
  have h := s.scale_equation j x (s.scalar_identity j _)
  rw [hop] at h
  rw [← h]
  simp only [nondivergenceOperator, Pi.smul_apply, Matrix.smul_apply, PiLp.smul_apply,
    smul_eq_mul, Pi.zero_apply, potential, mul_assoc, ← Finset.mul_sum]
  ring

lemma lap_trace (j : ℕ) (x : Flat M.dim)
    {A : Flat M.dim → Matrix (Fin M.dim) (Fin M.dim) ℝ} {b : Flat M.dim → Flat M.dim}
    (hs : ContDiffAt ℝ 2 (s.v j) x)
    (hop : s.scaledLap j x = nondivergenceOperator A b 0 (s.v j) x) :
    s.scaledLap j x =
      (∑ i, ∑ l, A x i l * iteratedFDeriv ℝ 2 (s.v j) x
        ![coordinate M.dim i, coordinate M.dim l]) +
      ∑ i, b x i * iteratedFDeriv ℝ 1 (s.v j) x ![coordinate M.dim i] := by
  have hd := (hs.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [hop]
  simp [nondivergenceOperator, secondPartial_eq_fderiv_fderiv hd, firstPartial,
    iteratedFDeriv_one_apply, iteratedFDeriv_two_apply]

lemma scaled_mass (j : ℕ) (y : Flat M.dim) :
    s.v j y ^ q M.dim =
      s.u j (s.t j) (s.point j y) ^ q M.dim * scale M.dim (s.U j) ^ M.dim := by
  have he := (scale_identities s.dim_ge (s.U_pos j)).2
  have h := eq_inv_of_mul_eq_one_left he
  unfold v
  rw [Real.mul_rpow (inv_nonneg.mpr (s.U_pos j).le) (s.positive j _).le,
    Real.inv_rpow (s.U_pos j).le, mul_comm]
  rw [h, inv_inv]

section
open scoped ContDiff
open P202.ExponentialData SmoothManifolds.ModelData SmoothManifolds.AtlasData
lemma normal_charts :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j : ℕ, ∃ d : ModelChart M.dim .euclidean M,
      IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ d := by
  let _ : CompactSpace M := (s.normalized 0).1.1
  obtain ⟨δ,hδ,h⟩ := Support.Geodesics.uniformRadius s.normal.S s.normal.m s.normal.C s.normal.F
    s.normal.levi s.normal.maximal
  refine ⟨δ,hδ,fun j => ?_⟩
  obtain ⟨e,hd,he,_,hi,hb⟩ := h (s.x j)
  exact P202.Geometry.ConvexNormalNeighborhoods.normal_chart_of_fiber_ball
    s.normal.C s.normal.F s.normal.maximal s.normal.m e hd he hi (s.x j)
    (s.frame j) (s.orthonormal j) δ hδ hb

def normalCoord (j : ℕ) (y : Flat M.dim) : ModelSpace M.dim .euclidean :=
  ⟨scale M.dim (s.U j) • y.ofLp,mem_univ _⟩

lemma normal_norm (j : ℕ) (y : Flat M.dim) :
    P202.MetricData.tangentNorm s.normal.m (s.x j) ((s.frame j).symm (s.normalCoord j y).val) =
      scale M.dim (s.U j) * ‖y‖ := by
  rw [P202.Geometry.ExponentialNormalCoordinates.orthonormal_norm_formula
    s.normal.m (s.x j) (s.frame j) (s.orthonormal j)]
  have h : 0 < scale M.dim (s.U j) := Real.rpow_pos_of_pos (s.U_pos j) _
  rw [← Real.norm_of_nonneg h.le, ← norm_smul, ← Real.sqrt_sq (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  rfl


lemma point_in_chart (j : ℕ) {δ : ℝ} {d : ModelChart M.dim .euclidean M}
    (hd : IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ d)
    {y : Flat M.dim} (hy : scale M.dim (s.U j) * ‖y‖ < δ) :
    s.point j y ∈ d.source ∧ d (s.point j y) = s.normalCoord j y ∧
      s.point j y = d.symm (s.normalCoord j y) := by
  rw [← s.normal_norm j y] at hy
  have ht : s.normalCoord j y ∈ d.target := by rw [hd.2.2.2.2.1]; exact hy
  have he : s.point j y = d.symm (s.normalCoord j y) := (hd.2.2.2.2.2 _ hy).2
  rw [he]
  exact ⟨d.map_target ht,d.right_inv ht,rfl⟩

lemma continuous_normalCoord (j : ℕ) : Continuous (s.normalCoord j) :=
  (continuous_const (y := scale M.dim (s.U j)) |>.smul (PiLp.continuous_ofLp 2 (fun _ : Fin M.dim => ℝ))).subtype_mk (fun _ => mem_univ _)

lemma pull_smooth (j : ℕ) {δ : ℝ} {d : ModelChart M.dim .euclidean M}
    (hd : IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ d)
    {y : Flat M.dim} (hy : scale M.dim (s.U j) * ‖y‖ < δ)
    {f : M → ℝ} (hf : ScalarOn M univ f) : ContDiffAt ℝ ∞ (fun z => f (s.point j z)) y := by
  obtain ⟨hys,he,hp⟩ := s.point_in_chart j hd hy
  have hc : ContinuousAt (s.point j) y := by
    have htarget := d.map_source hys
    rw [he] at htarget
    apply (d.continuousAt_symm htarget |>.comp (s.continuous_normalCoord j).continuousAt).congr
    filter_upwards [(continuous_const.mul continuous_norm).continuousAt.eventually
      (gt_mem_nhds hy)] with z hz
    exact (s.point_in_chart j hd hz).2.2.symm
  have hsf (x : M) : SmoothManifolds.ScalarContDiffAt (⊤ : ℕ∞) s.normal.S.smoothStructure.val f x := by
    have h := (Support.AtlasComparison.scalars M univ isOpen_univ f).mp hf x (mem_univ x)
    refine ⟨h.1,fun e he hx => ?_⟩
    obtain ⟨c,hc,hxc⟩ := M.presentation.smoothStructure.property.1.1 x
    exact SmoothManifolds.LocalCoordinateExtension.comp (h.2 c hc hxc)
      ((s.normal.backward x).2 e he c hc hx hxc)
  obtain ⟨U,ho,hu,F,hF,hg⟩ := ((SmoothManifolds.scalarContDiffAt_iff _ _ _ _).mp
    (hsf (s.point j y))).2 d hd.2.1 hys
  rw [he] at hu
  have hs : ContDiff ℝ ∞ (fun z => (s.normalCoord j z).val) :=
    (contDiff_const (c := scale M.dim (s.U j))).smul (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).contDiff
  apply ((hF.contDiffAt (ho.mem_nhds hu)).comp y hs.contDiffAt).congr_of_eventuallyEq
  filter_upwards [hc.eventually hg, (continuous_const.mul continuous_norm).continuousAt.eventually
    (gt_mem_nhds hy)] with z hz hz'
  change f (s.point j z) = F (s.normalCoord j z).val
  rw [← (s.point_in_chart j hd hz').2.1]
  exact hz.symm

lemma eventually_normal (T : ℝ) :
    ∀ᶠ j in atTop, InjOn (s.point j) (ball 0 T) ∧ ContDiffOn ℝ ∞ (s.v j) (ball 0 T) ∧
      ContDiffOn ℝ ∞ (s.potential j) (ball 0 T) := by
  obtain ⟨δ,hδ,h⟩ := s.normal_charts
  have ht := s.shrinking.mul_const T
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with j hj
  obtain ⟨d,hd⟩ := h j
  have hp : 0 < scale M.dim (s.U j) := Real.rpow_pos_of_pos (s.U_pos j) _
  have hlt (y : Flat M.dim) (hy : y ∈ ball (0 : Flat M.dim) T) :
      scale M.dim (s.U j) * ‖y‖ < δ :=
    (mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp hy) hp).trans hj
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy he
    have he' : s.normalCoord j x = s.normalCoord j y :=
      (s.point_in_chart j hd (hlt x hx)).2.1.symm.trans
        ((congrArg d he).trans (s.point_in_chart j hd (hlt y hy)).2.1)
    have ho : x.ofLp = y.ofLp := smul_right_injective _ hp.ne' (congrArg Subtype.val he')
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin M.dim => ℝ)).injective ho
  · intro y hy
    exact (contDiffAt_const.mul (s.pull_smooth j hd (hlt y hy)
      (slice (s.factors j) (s.time j)))).contDiffWithinAt
  · intro y hy
    exact (contDiffAt_const.mul (s.pull_smooth j hd (hlt y hy)
      (Conformal.scalar_smooth g₀))).neg.contDiffWithinAt

end
lemma dilation_integral {n : ℕ} {t : ℝ} (hp : 0 < t) (f : Flat n → ℝ) :
    (∫⁻ y, ENNReal.ofReal (t ^ n * f (t • y))) = ∫⁻ y, ENNReal.ofReal (f y) := by
  let L := t • ContinuousLinearMap.id ℝ (Flat n)
  have hdet : |L.det| = t ^ n := by
    change |LinearMap.det (t • (LinearMap.id : Flat n →ₗ[ℝ] Flat n))| = _
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,abs_of_nonneg (by positivity)]
    simp [Flat]
  have hi : InjOn L univ := (smul_right_injective (Flat n) hp.ne').injOn
  have hs : L '' univ = univ := by
    refine Set.eq_univ_of_forall fun y => ⟨t⁻¹ • y,mem_univ _,?_⟩
    exact smul_inv_smul₀ hp.ne' y
  have he := lintegral_image_eq_lintegral_abs_det_fderiv_mul MeasureTheory.volume
    MeasurableSet.univ (f := L) (f' := fun _ => L)
    (fun _ _ => L.hasFDerivAt.hasFDerivWithinAt) hi (fun y => ENNReal.ofReal (f y))
  rw [hs,Measure.restrict_univ] at he
  simp only [hdet,← ENNReal.ofReal_mul (pow_nonneg hp.le n)] at he
  exact he.symm

lemma rescaled_density {J : ℕ → Flat M.dim → ℝ}
    (h : ∀ (j : ℕ) (f : M → ℝ), Continuous f → (∀ z, 0 ≤ f z) →
      Measurable (fun z => f (NormalFamily.expPoint s j z) * J j z) ∧
      (∫⁻ z, ENNReal.ofReal (f (NormalFamily.expPoint s j z) * J j z)) ≤ ENNReal.ofReal (integral P g₀ f))
    (j : ℕ) (f : M → ℝ) (hf : Continuous f) (hn : ∀ z, 0 ≤ f z) :
    let g := fun y => ENNReal.ofReal
      (f (s.point j y) * scale M.dim (s.U j) ^ M.dim * J j (scale M.dim (s.U j) • y))
    AEMeasurable g MeasureTheory.volume ∧ (∫⁻ y, g y) ≤ ENNReal.ofReal (integral P g₀ f) := by
  let t := scale M.dim (s.U j)
  let F := fun z => f (NormalFamily.expPoint s j z) * J j z
  have ht : 0 < t := Real.rpow_pos_of_pos (s.U_pos j) _
  have eq : (fun y => ENNReal.ofReal (f (s.point j y) * t ^ M.dim * J j (t • y))) =
      (fun y => ENNReal.ofReal (t ^ M.dim * F (t • y))) := by
    funext y
    change ENNReal.ofReal (f (NormalFamily.expPoint s j (t • y)) * t ^ M.dim * J j (t • y)) = _
    unfold F
    rw [mul_comm _ (t ^ M.dim),mul_assoc]
  intro g
  change AEMeasurable (fun y => ENNReal.ofReal (f (s.point j y) * t ^ M.dim * J j (t • y))) _ ∧
    (∫⁻ y, ENNReal.ofReal (f (s.point j y) * t ^ M.dim * J j (t • y))) ≤ _
  rw [eq,dilation_integral ht F]
  refine ⟨?_,(h j f hf hn).2⟩
  have hm : Measurable F := (h j f hf hn).1
  have htmeas : Measurable (fun y : Flat M.dim => t • y) := ((continuous_const (y := t)).smul (continuous_id (X := Flat M.dim))).measurable
  have hmf : Measurable (fun y : Flat M.dim => t ^ M.dim * F (t • y)) :=
    measurable_const.mul (hm.comp htmeas)
  exact hmf.ennreal_ofReal.aemeasurable

lemma concentration_of_charts {r β : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hβ' : β < 1) (hR : curvatureLimit s.R r β)
    (A : ℕ → Flat M.dim → Matrix (Fin M.dim) (Fin M.dim) ℝ)
    (b : ℕ → Flat M.dim → Flat M.dim)
    (hA : ∀ y i l, Tendsto (fun j => A j y i l) atTop (𝓝 (if i = l then 1 else 0)))
    (hb : ∀ y i, Tendsto (fun j => b j y i) atTop (𝓝 0))
    (hchart : ∀ T : ℝ, 0 < T → ∃ ell K : ℝ, 0 < ell ∧ 0 ≤ K ∧ ∀ᶠ j in atTop,
      UniformlyEllipticOn ell (a M.dim • A j) (ball 0 T) ∧
      CoefficientsHolderOn β (a M.dim • A j) (a M.dim • b j) (s.potential j) (ball 0 T) ∧
      coefficientNormOn β (a M.dim • A j) (a M.dim • b j) (s.potential j) (ball 0 T) ≤ K ∧
      ∀ x ∈ ball (0 : Flat M.dim) T,
        s.scaledLap j x = nondivergenceOperator (A j) (b j) 0 (s.v j) x)
    (J : ℕ → Flat M.dim → ℝ)
    (hJ : ∀ y, Tendsto (fun j => J j y) atTop (𝓝 1))
    (hvol : ∀ (j : ℕ) (f : M → ℝ), Continuous f → (∀ z, 0 ≤ f z) →
      let g := fun y => ENNReal.ofReal
        (f (s.point j y) * scale M.dim (s.U j) ^ M.dim * J j y)
      AEMeasurable g MeasureTheory.volume ∧ (∫⁻ y, g y) ≤ ENNReal.ofReal (integral P g₀ f)) :
    ∃ (φ : ℕ → ℕ) (w : Flat M.dim → ℝ), StrictMono φ ∧ localC2 (s.v ∘ φ) w ∧
      ContDiff ℝ 2 w ∧ w 0 = 1 ∧ (∀ y, 0 < w y ∧ w y ≤ 1) ∧
      (∀ y, -a M.dim * flatLap w y = r * w y ^ p M.dim) ∧
      Integrable (fun y => w y ^ q M.dim) ∧ (∫ y, w y ^ q M.dim) ≤ volume P g₀ := by
  have hn := s.dim_ge
  have hp : 1 ≤ p M.dim := by
    unfold p
    rw [le_div_iff₀ (dimPos hn)]
    linarith
  have hcompact := compact_semilinear (by omega : 1 ≤ M.dim) hβ hβ' hp hR
    (v := s.v) (fun j x => ⟨(s.bounds j x).1.le,(s.bounds j x).2⟩)
  obtain ⟨φ,w,hφ,hv,hw⟩ := hcompact (by
    intro T hT
    obtain ⟨ell,K,hell,hK,H⟩ := hchart T hT
    refine ⟨ell,K,hell,hK,?_⟩
    filter_upwards [H,s.eventually_normal T] with j hj hnorm
    obtain ⟨he,hc,hk,hop⟩ := hj
    have hs := hnorm.2.1.of_le (show (2 : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) by norm_num)
    exact ⟨_,_,_,he,hc,hk,hs,fun x hx => s.chart_equation j x (hop x hx)⟩)
  have hm (j : ℕ) := hvol j (fun z => s.u j (s.t j) z ^ q M.dim)
    ((Conformal.smooth_cont (slice (s.factors j) (s.time j))).rpow_const
      (fun z => Or.inl (s.positive j z).ne'))
    (fun z => Real.rpow_nonneg (s.positive j z).le _)
  simp only [← s.scaled_mass, s.mass] at hm
  refine ⟨φ,w,hφ,hv,hw,s.limit_properties hr hR
    (Conformal.smooth_cont (Conformal.scalar_smooth g₀)) s.scalar_identity hφ hv hw
    (fun j y i l => A j y i l) (fun j y i => b j y i) hA hb ?_ J hJ
    (fun j => (hm j).1) (fun j => (hm j).2) (volume_nonneg P g₀)⟩
  intro y
  obtain ⟨_,_,_,_,H⟩ := hchart (‖y‖+1) (by positivity)
  filter_upwards [H,s.eventually_normal (‖y‖+1)] with j hj hnorm
  have hy : y ∈ ball (0 : Flat M.dim) (‖y‖+1) := by simp [mem_ball]
  exact s.lap_trace j y ((hnorm.2.1.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num)) (hj.2.2.2 y hy)

end Slices

end IndexGeometry.GEO12.Yamabe

section
open Filter Set Metric
open scoped Topology ContDiff
namespace IndexGeometry.GEO12.Yamabe
open P201Specs P201Specs.Elliptic P201Specs.Elliptic.NewtonHessian
open P201Specs.Elliptic.VariableSchauder
open P201.Elliptic.VariableSchauder (HolderBoundsOn)
variable {n : ℕ}

def UniformGerm (F : ℕ → Space n → ℝ) : Prop :=
  ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧ ∀ᶠ j in atTop,
    (∀ x ∈ ball (0 : Space n) ρ, ‖F j x‖ ≤ C) ∧
    ∀ x ∈ ball (0 : Space n) ρ, ∀ y ∈ ball (0 : Space n) ρ,
      ‖F j x - F j y‖ ≤ C * dist x y

namespace UniformGerm
variable {F : ℕ → Space n → ℝ} {t : ℕ → ℝ}

lemma of_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {p : ℕ → E} {q : E} (hp : Tendsto p atTop (𝓝 q))
    {G : E × Space n → ℝ} (hs : ContDiffAt ℝ 1 G (q,0))
    (he : ∀ᶠ z in atTop ×ˢ 𝓝 (0 : Space n), F z.1 z.2 = G (p z.1,z.2)) :
    UniformGerm F := by
  obtain ⟨r,_,hr,hl⟩ := hs.exists_lipschitzOnWith
  obtain ⟨U,hU,V,hV,huv⟩ := mem_prod_iff.mp he
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨ε,hε,hε'⟩ := Metric.mem_nhds_iff.mp hr
  let C := ‖G (q,0)‖ + (r:ℝ)*ε + r
  refine ⟨min δ ε,C,lt_min hδ hε,by unfold C; positivity,?_⟩
  filter_upwards [hU,hp.eventually (ball_mem_nhds q hε)] with j hj hpj
  have heq (x : Space n) (hx : x ∈ ball 0 (min δ ε)) : F j x = G (p j,x) :=
    huv (show (j,x) ∈ U ×ˢ V from ⟨hj,hd (ball_subset_ball (min_le_left _ _) hx)⟩)
  have hdist (x : Space n) (hx : x ∈ ball 0 (min δ ε)) : dist (p j,x) (q,0) < ε :=
    max_lt (mem_ball.mp hpj) ((mem_ball.mp hx).trans_le (min_le_right _ _))
  constructor
  · intro x hx
    rw [heq x hx]
    have H := hl.dist_le_mul _ (hε' (mem_ball.mpr (hdist x hx))) _ (mem_of_mem_nhds hr)
    have H' := H.trans (mul_le_mul_of_nonneg_left (hdist x hx).le r.coe_nonneg)
    rw [dist_eq_norm] at H'
    unfold C
    linarith [norm_sub_norm_le (G (p j,x)) (G (q,0)), r.coe_nonneg]
  · intro x hx y hy
    rw [heq _ hx,heq _ hy,← dist_eq_norm]
    have H := hl.dist_le_mul _ (hε' (mem_ball.mpr (hdist x hx))) _ (hε' (mem_ball.mpr (hdist y hy)))
    rw [Prod.dist_eq,dist_self,max_eq_right dist_nonneg] at H
    exact H.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) dist_nonneg)

lemma scaled_mem (ht : Tendsto t atTop (𝓝 0)) {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ) :
    ∀ᶠ j in atTop, ∀ y ∈ ball (0 : Space n) T, t j • y ∈ ball (0 : Space n) ρ := by
  have hl := ht.norm.mul_const T
  rw [norm_zero,zero_mul] at hl
  filter_upwards [hl.eventually (gt_mem_nhds hρ)] with j hj y hy
  rw [mem_ball_zero_iff,norm_smul]
  exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hy).le (norm_nonneg _)).trans_lt hj

lemma scaled_close (h : UniformGerm F) (ht : Tendsto t atTop (𝓝 0)) (T : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ x ∈ ball (0 : Space n) T,
      ‖F j (t j • x) - F j 0‖ ≤ ε := by
  obtain ⟨ρ,C,hρ,hC,hf⟩ := h
  have hl := (ht.norm.const_mul C).mul_const T
  rw [norm_zero,mul_zero,zero_mul] at hl
  filter_upwards [hf,scaled_mem ht hρ T,hl.eventually (gt_mem_nhds hε)] with j hj hm hb x hx
  refine (hj.2 _ (hm x hx) 0 (mem_ball_self hρ)).trans ?_
  rw [dist_zero_right,norm_smul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hx).le (by positivity)).trans hb.le

lemma scaled_limit (h : UniformGerm F) (ht : Tendsto t atTop (𝓝 0)) (y : Space n)
    {l : ℝ} (h0 : ∀ᶠ j in atTop, F j 0 = l) :
    Tendsto (fun j => F j (t j • y)) atTop (𝓝 l) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h0,h.scaled_close ht (‖y‖+1) (half_pos hε)] with j hj he
  rw [← hj,dist_eq_norm]
  exact (he y (by simp [mem_ball])).trans_lt (half_lt_self hε)

lemma drift_limit (h : UniformGerm F) (ht : Tendsto t atTop (𝓝 0)) (y : Space n) :
    Tendsto (fun j => t j * F j (t j • y)) atTop (𝓝 0) := by
  obtain ⟨ρ,C,hρ,_,hf⟩ := h
  apply ht.zero_mul_isBoundedUnder_le
  apply isBoundedUnder_of_eventually_le (a := C)
  filter_upwards [hf,(ht.smul_const y).eventually
    (by simpa using ball_mem_nhds (0 : Space n) hρ : ball 0 ρ ∈ 𝓝 ((0:ℝ) • y))] with j hj hy
  exact hj.1 _ hy

lemma holder {β : ℝ} (h : UniformGerm F) (ht : Tendsto t atTop (𝓝 0))
    {w : ℕ → ℝ} {l : ℝ} (hw : Tendsto w atTop (𝓝 l)) (hβ : 0 < β) (hβ' : β < 1) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop,
      IsHolderOn β (fun y => w j * F j (t j • y)) (ball 0 T) ∧
      holderNormOn β (fun y => w j * F j (t j • y)) (ball 0 T) ≤ K := by
  obtain ⟨ρ,C,hρ,hC,hf⟩ := h
  let B := (‖l‖+1)*C
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨B + (B+B),by positivity,?_⟩
  have htn : ∀ᶠ j in atTop, ‖t j‖ < 1 := ht.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [hf,scaled_mem ht hρ T,htn,hw.norm.eventually (gt_mem_nhds
    (show ‖l‖ < ‖l‖+1 by linarith))] with j hj hm h1 h2
  let g := fun y => w j * F j (t j • y)
  have bound (x : Space n) (hx : x ∈ ball (0 : Space n) T) : ‖g x‖ ≤ B := by
    unfold g
    rw [norm_mul]
    exact mul_le_mul h2.le (hj.1 _ (hm x hx)) (norm_nonneg _) (by positivity)
  have H : HolderBoundsOn β g (ball 0 T) B (B+B) := by
    refine ⟨hB,by positivity,bound,?_⟩
    intro x hx y hy
    rcases le_total (dist x y) 1 with hxy | hxy
    · have hd : dist (t j • x) (t j • y) ≤ dist x y ^ β := by
        rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm]
        exact (mul_le_of_le_one_left dist_nonneg h1.le).trans
          (by simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg hxy hβ.le hβ'.le)
      unfold g
      rw [← mul_sub,norm_mul]
      refine (mul_le_mul h2.le (hj.2 _ (hm x hx) _ (hm y hy)) (norm_nonneg _) (by positivity)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul (le_add_of_nonneg_right hB) hd dist_nonneg (by positivity)
    · exact (norm_sub_le _ _).trans ((add_le_add (bound x hx) (bound y hy)).trans
        (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hxy hβ.le)))
  exact ⟨H.isHolderOn,add_le_add H.norm_bounds.1 H.norm_bounds.2⟩
end UniformGerm

lemma elliptic_near_identity {A : Matrix (Fin n) (Fin n) ℝ} {a : ℝ}
    (ha : 0 < a)
    (h : ∀ i l, ‖A i l - (1 : Matrix (Fin n) (Fin n) ℝ) i l‖ ≤ 1 / (2 * (n+1 : ℝ)^2))
    (ξ : Space n) :
    a/2 * ‖ξ‖^2 ≤ ∑ i, ∑ l, a * A i l * ξ i * ξ l := by
  let ε := 1 / (2 * (n+1 : ℝ)^2)
  have he : 0 < ε := by unfold ε; positivity
  have hi (i l : Fin n) :
      (1 : Matrix (Fin n) (Fin n) ℝ) i l * ξ i * ξ l - A i l * ξ i * ξ l ≤ ε * ‖ξ‖ ^ 2 := by
    rw [← sub_mul,← sub_mul, sq, ← mul_assoc]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_sub_comm]
    exact mul_le_mul (mul_le_mul (h i l) (PiLp.norm_apply_le ξ i)
      (abs_nonneg _) he.le) (PiLp.norm_apply_le ξ l) (abs_nonneg _) (by positivity)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun l _ => hi i l
  have hI : (∑ i, ∑ l, (1 : Matrix (Fin n) (Fin n) ℝ) i l * ξ i * ξ l) = ‖ξ‖^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Matrix.one_apply, sq]
  simp only [Finset.sum_sub_distrib,hI,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hs
  have hε : (n : ℝ) * (n * ε) ≤ 1/2 := by
    unfold ε
    field_simp
    nlinarith
  have hhalf : ‖ξ‖^2 / 2 ≤ ∑ i, ∑ l, A i l * ξ i * ξ l := by
    linarith [mul_le_mul_of_nonneg_right hε (sq_nonneg ‖ξ‖)]
  simp only [mul_assoc,← Finset.mul_sum]
  have hh := mul_le_mul_of_nonneg_left hhalf ha.le
  simp only [mul_assoc] at hh
  exact (show a / 2 * ‖ξ‖ ^ 2 = a * (‖ξ‖ ^ 2 / 2) by ring).le.trans hh

lemma scaled_coefficients {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝 0))
    {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (hβ' : β < 1)
    (A : ℕ → Space n → Matrix (Fin n) (Fin n) ℝ)
    (B : ℕ → Space n → Space n) (Q : ℕ → Space n → ℝ)
    (hA : ∀ i l, UniformGerm (fun j y => A j y i l))
    (hB : ∀ i, UniformGerm (fun j y => B j y i)) (hQ : UniformGerm Q)
    (hI : ∀ᶠ j in atTop, A j 0 = 1)
    (hs : ∀ᶠ p in atTop ×ˢ 𝓝 (0 : Space n), ∀ i l, A p.1 p.2 i l = A p.1 p.2 l i)
    (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ j in atTop,
      let u := a • (fun y => A j (t j • y))
      let v := a • (fun y => t j • B j (t j • y))
      let w := fun y => -(t j ^ 2 * Q j (t j • y))
      UniformlyEllipticOn (a/2) u (ball 0 T) ∧
      CoefficientsHolderOn β u v w (ball 0 T) ∧
      coefficientNormOn β u v w (ball 0 T) ≤ K := by
  choose KA hKA H using fun i l => (hA i l).holder ht (w := fun _ => a)
    (tendsto_const_nhds (x := a)) hβ hβ' T
  choose KB hKB L using fun i => (hB i).holder ht (ht.const_mul a) hβ hβ' T
  obtain ⟨K,hK,G⟩ := hQ.holder ht (ht.pow 2).neg hβ hβ' T
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_prod_iff.mp hs
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp hV
  have he : ∀ᶠ j in atTop, ∀ i l, ∀ x ∈ ball (0 : Space n) T,
      ‖A j (t j • x) i l - A j 0 i l‖ ≤ 1 / (2 * (n+1 : ℝ)^2) :=
    eventually_all.mpr fun i => eventually_all.mpr fun l =>
      (hA i l).scaled_close ht T (by positivity)
  refine ⟨(∑ i, ∑ l, KA i l) + (∑ i, KB i) + K, add_nonneg (add_nonneg
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hKA i l)
    (Finset.sum_nonneg fun i _ => hKB i)) hK,?_⟩
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (H i)),
    eventually_all.mpr L,G,hU,UniformGerm.scaled_mem ht hρ T,hI,he] with j hj lj gj hu hm hi he'
  simp only [Pi.smul_apply,Matrix.smul_apply,PiLp.smul_apply,smul_eq_mul,
    UniformlyEllipticOn,CoefficientsHolderOn,coefficientNormOn]
  have hv (i : Fin n) := lj i
  simp only [mul_assoc] at hv
  simp only [neg_mul] at gj
  refine ⟨⟨?_,?_⟩,⟨fun i l => (hj i l).1,fun i => (hv i).1,gj.1⟩,
    add_le_add (add_le_add (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun l _ => (hj i l).2) (Finset.sum_le_sum fun i _ => (hv i).2)) gj.2⟩
  · intro x hx i l
    exact congrArg (a * ·) (hUV (show (j,t j • x) ∈ U ×ˢ V from ⟨hu,hsub (hm x hx)⟩) i l)
  · intro x hx ξ
    rw [hi] at he'
    exact elliptic_near_identity (A := A j (t j • x)) ha (fun i l => he' i l x hx) ξ
end IndexGeometry.GEO12.Yamabe
end

section
open Filter Set Metric
open scoped Topology Manifold ContDiff
namespace IndexGeometry.GEO12.Yamabe
open _root_.IndexGeometry.GEO12.Geometry
open P201Specs P201Specs.Elliptic
variable {M : Manifold} {x : M} {n : ℕ}

lemma scaled_first {v : Space n → ℝ} {x : Space n} {t : ℝ} (U : ℝ)
    (hv : DifferentiableAt ℝ v (t • x)) (i : Fin n) :
    firstPartial (fun z => U * v (t • z)) i x = (U*t) * firstPartial v i (t • x) := by
  let L := t • ContinuousLinearMap.id ℝ (Space n)
  have h := (hv.hasFDerivAt.comp x (L.hasFDerivAt (x := x))).const_mul U
  unfold firstPartial
  refine (congrArg (fun A : Space n →L[ℝ] ℝ => A (coordinate n i)) h.fderiv).trans ?_
  simp [L,mul_assoc]

lemma scaled_second {v : Space n → ℝ} {x : Space n} {t : ℝ} (U : ℝ)
    (hv : ContDiffAt ℝ 2 v (t • x)) (i k : Fin n) :
    secondPartial (fun z => U * v (t • z)) i k x =
      (U*t*t) * secondPartial v i k (t • x) := by
  have hd : DifferentiableAt ℝ (firstPartial v k) (t • x) :=
    (((hv.fderiv_right (m := 1) le_rfl).clm_apply
      (contDiffAt_const (c := coordinate n k)))).differentiableAt one_ne_zero
  have he : firstPartial (fun z => U * v (t • z)) k =ᶠ[𝓝 x]
      (fun z => U*t * firstPartial v k (t • z)) := by
    have hc : ContinuousAt (fun z : Space n => t • z) x := by fun_prop
    filter_upwards [hc.eventually (hv.eventually (by simp))] with z hz
    exact scaled_first U (hz.differentiableAt (by norm_num)) k
  unfold secondPartial
  exact (congrArg (fun A : Space n →L[ℝ] ℝ => A (coordinate n i)) (he.fderiv_eq)).trans
    (scaled_first (U*t) hd i)

open private principalMatrix coordinateDrift laplacian_chain from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeNormalCoefficients

lemma principal_symm (g : RiemannianMetric M) (L : M → Space n) (z : M) (i k : Fin n) :
    principalMatrix g L z i k = principalMatrix g L z k i := by
  simp only [principalMatrix,Matrix.of_apply,← Conformal.grad_pair g]
  exact g.symm _ _ _

lemma scaled_laplacian (g : RiemannianMetric M) {L : M → Space n} {U : Set M}
    (ho : IsOpen U) (hx : x ∈ U) (hL : ContMDiffOn M.model 𝓘(ℝ, Space n) ∞ L U)
    {v : Space n → ℝ} {y : Space n} (hv : ContDiffAt ℝ 2 v y)
    {t H : ℝ} (ht : 0 < t) (hH : 0 < H) (hy : L x = t • y)
    {f : M → ℝ} (hf : f =ᶠ[𝓝 x] (fun z => H * v (t⁻¹ • z)) ∘ L) :
    t^2 * H⁻¹ * Geometry.laplacian g f x =
      (∑ i, ∑ k, principalMatrix g L x i k * secondPartial v i k y) +
      ∑ k, t * coordinateDrift g L x k * firstPartial v k y := by
  have he : t⁻¹ • L x = y := by rw [hy, inv_smul_smul₀ ht.ne']
  have hd : ContDiffAt ℝ 2 v (t⁻¹ • L x) := he.symm ▸ hv
  have hc : ContDiffAt ℝ 2 (fun z : Space n => t⁻¹ • z) (L x) := by fun_prop
  -- Use the chart chain rule with the coordinate derivatives of the elliptic estimates.
  let w := fun z => H * v (t⁻¹ • z)
  have h : laplacian g f x =
      (∑ i, ∑ k, principalMatrix g L x i k * secondPartial w i k (L x)) +
      ∑ k, coordinateDrift g L x k * firstPartial w k (L x) :=
    laplacian_chain g ho hx hL (v := w) (contDiffAt_const.mul (hd.comp (L x) hc)) hf
  unfold w at h
  rw [h,mul_add]
  simp only [Finset.mul_sum,scaled_first H (hd.differentiableAt (by norm_num)),
    scaled_second H hd,he]
  apply congrArg₂ (· + ·)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    field_simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    field_simp

end IndexGeometry.GEO12.Yamabe
end

section
open Filter Set Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.Yamabe.Slices
open _root_.IndexGeometry.GEO12.Geometry
open P201Specs P201Specs.Elliptic
open P202.ExponentialData SmoothManifolds.ModelData SmoothManifolds.AtlasData
set_option maxHeartbeats 900000
variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)

open private principalMatrix coordinateDrift vec vecSmooth from
  MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.YamabeNormalCoefficients

lemma smooth_chartVector (j : ℕ) {δ : ℝ} {d : ModelChart M.dim .euclidean M}
    (hd : IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ d) :
    ContMDiffOn M.model 𝓘(ℝ, Flat M.dim) ∞ (vec d) d.source := by
  exact vecSmooth s ⟨d,hd.2.1⟩

lemma chart_inverse (j : ℕ) {δ : ℝ} {d : ModelChart M.dim .euclidean M}
    (hd : IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ d)
    {x : M} (hx : x ∈ d.source) :
    NormalFamily.expPoint s j (vec d x) = x := by
  have ht := d.map_source hx
  rw [hd.2.2.2.2.1] at ht
  exact (hd.2.2.2.2.2 _ ht).2.trans (d.left_inv hx)

lemma chart_laplacian (j : ℕ) {δ : ℝ} {d : ModelChart M.dim .euclidean M}
    (hd : IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ d)
    {y : Flat M.dim} (hy : scale M.dim (s.U j) * ‖y‖ < δ)
    (hv : ContDiffAt ℝ 2 (s.v j) y) :
    s.scaledLap j y =
      (∑ i, ∑ k, principalMatrix g₀ (vec d) (s.point j y) i k *
        secondPartial (s.v j) i k y) +
      ∑ k, scale M.dim (s.U j) * coordinateDrift g₀ (vec d) (s.point j y) k *
        firstPartial (s.v j) k y := by
  obtain ⟨hx,he,_⟩ := s.point_in_chart j hd hy
  have ht : 0 < scale M.dim (s.U j) := Real.rpow_pos_of_pos (s.U_pos j) _
  apply scaled_laplacian g₀ d.open_source hx (s.smooth_chartVector j hd) hv ht (s.U_pos j)
  · unfold vec
    rw [he]
    rfl
  filter_upwards [d.open_source.mem_nhds hx] with z hz
  change _ = s.U j * ((s.U j)⁻¹ * s.u j (s.t j)
    (NormalFamily.expPoint s j (scale M.dim (s.U j) • (scale M.dim (s.U j))⁻¹ • vec d z)))
  rw [smul_inv_smul₀ ht.ne',s.chart_inverse j hd hz,mul_inv_cancel_left₀ (s.U_pos j).ne']

open P202.ConnectionData P202.LeviCivitaData SmoothManifolds.BundleOperationsData
open Atlas

lemma principal_at_origin (j : ℕ) {δ : ℝ} {c : ModelChart M.dim .euclidean M}
    (hc : IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ c) :
    principalMatrix g₀ (vec c) (NormalFamily.expPoint s j 0) = 1 := by
  have hz := (Geo0701.C0106.zero_section s.normal.S s.normal.C s.normal.F s.normal.maximal (s.x j)).2
  have hzero : NormalFamily.expPoint s j 0 = s.x j := by simp [NormalFamily.expPoint,hz]
  rw [hzero]
  let p := s.x j
  let a : TangentIndex s.normal.S := ⟨c,hc.2.1⟩
  have hp : p ∈ c.source := hc.2.2.1
  have hb : p ∈ (tangentBundle s.normal.S).baseSet a := by
    simpa only [(P202.MetricData.tangentRealization s.normal.S).baseSet a] using hp
  let E := (tangentBundle s.normal.S).fiberCoordinates a p hb
  let L := (s.normal.e p).trans (tangentEquiv M p).symm
  let b := (Pi.basisFun ℝ (Fin M.dim)).map (E.symm.trans L)
  have he (i) : b i = L (coordinateVector a i p) := by
    rw [show coordinateVector a i p = E.symm (Pi.single i 1) from
      ((tangentBundle s.normal.S).fiberCoordinates_symm_apply a p hb _).symm]
    simp [b,Pi.basisFun_apply]
  have hm (i k) : g₀.g p (b i) (b k) = if i = k then 1 else 0 := by
    rw [he,he]
    exact (s.normal.metric p _ _).symm.trans
      ((Geo0701.C0106.normal_chart_identities s.normal.S s.normal.m s.normal.C s.normal.levi
        s.normal.F s.normal.maximal p (s.frame j) (s.orthonormal j) δ c hc).1 i k)
  let f := fun i z => vec c z i
  have hd (i k) : d (f i) p (b k) = if i = k then 1 else 0 := by
    have hf : ScalarOn M c.source (f i) :=
      (EuclideanSpace.proj i : Flat M.dim →L[ℝ] ℝ).contDiff.contMDiff.comp_contMDiffOn
        (s.smooth_chartVector j hc)
    have hs := (Support.AtlasComparison.scalars M _ c.open_source _).mp hf p hp
    obtain ⟨u,hu,hv⟩ := (P202.MetricData.tangentStructure s.normal.S).fiberCoordinates.isCoordinates
      c hc.2.1 p hp
    rw [← Transport.derivative_eq c.open_source hf hp,he]
    let v := coordinateVector a k p
    have ht : tangentEquiv M p (L v) = s.normal.e p v := LinearEquiv.apply_symm_apply _ _
    rw [ht]
    have hh := s.normal.differential p v (scalarGerm M.presentation (f i) p) (u i) (f i)
      (by simp only [scalarGerm,dite_eq_left hs]) (by rw [hu]; rfl)
    change (s.normal.e p v).val _ = _
    refine hh.trans ((hv v i).symm.trans ?_)
    have he' : E v = Pi.single k 1 := by
      change E (coordinateVector a k p) = _
      rw [show coordinateVector a k p = E.symm (Pi.single k 1) from
        ((tangentBundle s.normal.S).fiberCoordinates_symm_apply a p hb _).symm]
      exact E.apply_symm_apply _
    have hw : E v i = if i = k then 1 else 0 := by rw [he']; simp [Pi.single_apply]
    have H := (P202.MetricData.tangentRealization s.normal.S).coordinates a p hp v
    exact (congrFun H.symm i).trans hw
  have hg (k) : Geometry.gradient g₀ (f k) p = b k := by
    have hl : g₀.g p (Geometry.gradient g₀ (f k) p) = g₀.g p (b k) := by
      apply b.ext
      intro i
      rw [g₀.symm,Conformal.grad_pair,hd,hm]
    apply Transport.Native.metric_ext g₀ p
    intro i
    rw [g₀.symm,hl,g₀.symm]
  ext i k
  change d (f i) p (Geometry.gradient g₀ (f k) p) = _
  rw [hg,hd,Matrix.one_apply]

lemma concentration_of_normal_bounds {r β : ℝ}
    (hr : 0 < r) (hβ : 0 < β) (hβ' : β < 1) (hR : curvatureLimit s.R r β)
    {δ : ℝ} (hδ : 0 < δ) (d : ℕ → ModelChart M.dim .euclidean M)
    (hd : ∀ j, IsNormalChart s.normal.m s.normal.F (s.x j) (s.frame j) δ (d j))
    (hA : ∀ i k, UniformGerm (fun j z =>
      principalMatrix g₀ (vec (d j)) (NormalFamily.expPoint s j z) i k))
    (hB : ∀ k, UniformGerm (fun j z =>
      coordinateDrift g₀ (vec (d j)) (NormalFamily.expPoint s j z) k))
    (hQ : UniformGerm (fun j z => scalar g₀ (NormalFamily.expPoint s j z)))
    (J : ℕ → Flat M.dim → ℝ) (hJ : UniformGerm J) (hJ0 : ∀ᶠ j in atTop, J j 0 = 1)
    (hvol : ∀ (j : ℕ) (f : M → ℝ), Continuous f → (∀ z, 0 ≤ f z) →
      Measurable (fun z => f (NormalFamily.expPoint s j z) * J j z) ∧
      (∫⁻ z, ENNReal.ofReal (f (NormalFamily.expPoint s j z) * J j z)) ≤ ENNReal.ofReal (integral P g₀ f)) :
    ∃ (φ : ℕ → ℕ) (w : Flat M.dim → ℝ), StrictMono φ ∧ localC2 (s.v ∘ φ) w ∧
      ContDiff ℝ 2 w ∧ w 0 = 1 ∧ (∀ y, 0 < w y ∧ w y ≤ 1) ∧
      (∀ y, -a M.dim * flatLap w y = r * w y ^ p M.dim) ∧
      Integrable (fun y => w y ^ q M.dim) ∧ (∫ y, w y ^ q M.dim) ≤ volume P g₀ := by
  have hI := Eventually.of_forall (f := atTop) (fun j => s.principal_at_origin j (hd j))
  let A := fun j z => principalMatrix g₀ (vec (d j)) (NormalFamily.expPoint s j z)
  let B := fun j z => coordinateDrift g₀ (vec (d j)) (NormalFamily.expPoint s j z)
  let t := fun j => scale M.dim (s.U j)
  refine s.concentration_of_charts hr hβ hβ' hR
    (fun j y => A j (t j • y)) (fun j y => t j • B j (t j • y)) ?_ ?_ ?_
    (fun j y => J j (t j • y)) (fun y => hJ.scaled_limit s.shrinking y hJ0)
    (s.rescaled_density hvol)
  · intro y i k
    apply (hA i k).scaled_limit s.shrinking y
    filter_upwards [hI] with j hj
    rw [hj,Matrix.one_apply]
  · intro y i
    exact (hB i).drift_limit s.shrinking y
  intro T hT
  have ha : 0 < a M.dim := by
    have hn : (2:ℝ) < M.dim := by exact_mod_cast s.dim_ge
    exact div_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
  obtain ⟨K,hK,hc⟩ := scaled_coefficients s.shrinking ha hβ hβ' A B _
    hA hB hQ hI (.of_forall fun _ i k => principal_symm _ _ _ i k) T
  refine ⟨_,K,half_pos ha,hK,?_⟩
  filter_upwards [hc,s.eventually_normal T, UniformGerm.scaled_mem s.shrinking hδ T]
    with j hj hs hm
  refine ⟨hj.1,hj.2.1,hj.2.2,?_⟩
  intro y hy
  have ht : 0 < t j := Real.rpow_pos_of_pos (s.U_pos j) _
  have hl := mem_ball_zero_iff.mp (hm y hy)
  rw [norm_smul, Real.norm_of_nonneg ht.le] at hl
  rw [s.chart_laplacian j (hd j) hl
    ((hs.2.1.contDiffAt (isOpen_ball.mem_nhds hy)).of_le (by norm_num))]
  simp only [nondivergenceOperator,Pi.zero_apply,zero_mul,add_zero]
  rfl

end IndexGeometry.GEO12.Yamabe.Slices
end

section
open Filter Set Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace IndexGeometry.GEO12.Yamabe.Slices
open _root_.IndexGeometry.GEO12.Geometry
open P201Specs P201Specs.Elliptic
open P202.ExponentialData SmoothManifolds.ModelData SmoothManifolds.AtlasData
set_option maxHeartbeats 900000
variable {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} (s : Slices P g₀)
open SmoothManifolds.BundleOperationsData

def reindex (φ : ℕ → ℕ) (hφ : StrictMono φ) : Slices P g₀ where
  I := s.I ∘ φ
  g := s.g ∘ φ
  u := s.u ∘ φ
  normalized := fun j => s.normalized (φ j)
  factors := fun j => s.factors (φ j)
  t := s.t ∘ φ
  time := fun j => s.time (φ j)
  x := s.x ∘ φ
  maximum := fun j => s.maximum (φ j)
  divergent := s.divergent.comp hφ.tendsto_atTop
  normal := s.normal
  frame := fun j => s.frame (φ j)
  orthonormal := fun j => s.orthonormal (φ j)

lemma convergent_frames :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (p : M) (c : TangentIndex s.normal.S)
      (W : Fin M.dim → Euclidean M.dim), p ∈ c.val.source ∧
      Tendsto (s.reindex φ hφ).x atTop (𝓝 p) ∧
      Tendsto (NormalFamily.components (s.reindex φ hφ) c) atTop (𝓝 W) := by
  let _ : CompactSpace M := (s.normalized 0).1.1
  obtain ⟨p,_,ψ,hψ,hp⟩ := isCompact_univ.tendsto_subseq (fun j => mem_univ (s.x j))
  obtain ⟨e,he,hpe⟩ := s.normal.S.smoothStructure.property.1.1 p
  let c : TangentIndex s.normal.S := ⟨e,he⟩
  obtain ⟨C,hC,V,hV,hpV,hVe,hbound⟩ :=
    P202.Geometry.LocalCurveTrapping.local_coordinate_bound s.normal.m c p hpe
  have hW : ∀ᶠ j in atTop, (NormalFamily.components s c ∘ ψ) j ∈ closedBall 0 C := by
    filter_upwards [hp.eventually (hV.mem_nhds hpV)] with j hj
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg hC.le]
    intro i
    have hmem := hVe hj
    have h := hbound (s.x (ψ j)) hmem ((s.frame (ψ j)).symm (Pi.single i 1)) hj
    rw [P202.Geometry.ExponentialNormalCoordinates.orthonormal_norm_formula _ _ _
      (s.orthonormal (ψ j))] at h
    unfold Function.comp NormalFamily.components
    erw [(P202.MetricData.tangentRealization s.normal.S).coordinates c _ hmem]
    simpa [Pi.single_apply,ite_pow,eq_comm] using h
  obtain ⟨W,_,φ,hφ,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq' hW.frequently
  exact ⟨ψ ∘ φ,hψ.comp hφ,p,c,W,hpe,hp.comp hφ.tendsto_atTop,hw⟩

lemma concentration_of_convergent_frames
    (H : ∀ (u : Slices P g₀) (o : M) (c : TangentIndex u.normal.S)
      (W : Fin M.dim → Euclidean M.dim), o ∈ c.val.source →
      Tendsto u.x atTop (𝓝 o) → Tendsto (NormalFamily.components u c) atTop (𝓝 W) →
      ∀ (r β : ℝ), 0 < r → 0 < β → β < 1 → curvatureLimit u.R r β →
    ∃ (φ : ℕ → ℕ) (w : Flat M.dim → ℝ), StrictMono φ ∧ localC2 (u.v ∘ φ) w ∧
      ContDiff ℝ 2 w ∧ w 0 = 1 ∧ (∀ y, 0 < w y ∧ w y ≤ 1) ∧
      (∀ y, -a M.dim * flatLap w y = r * w y ^ p M.dim) ∧
      Integrable (fun y => w y ^ q M.dim) ∧ (∫ y, w y ^ q M.dim) ≤ volume P g₀)
    {r β : ℝ} (hr : 0 < r) (hβ : 0 < β) (hβ' : β < 1) (hR : curvatureLimit s.R r β) :
    ∃ (φ : ℕ → ℕ) (w : Flat M.dim → ℝ), StrictMono φ ∧ localC2 (s.v ∘ φ) w ∧
      ContDiff ℝ 2 w ∧ w 0 = 1 ∧ (∀ y, 0 < w y ∧ w y ≤ 1) ∧
      (∀ y, -a M.dim * flatLap w y = r * w y ^ p M.dim) ∧
      Integrable (fun y => w y ^ q M.dim) ∧ (∫ y, w y ^ q M.dim) ≤ volume P g₀ := by
  obtain ⟨φ,hφ,o,c,W,ho,hx,hW⟩ := s.convergent_frames
  have hR' : curvatureLimit (s.reindex φ hφ).R r β :=
    fun b hb ε hε => hφ.tendsto_atTop.eventually (hR b hb ε hε)
  obtain ⟨ψ,w,hψ,hw⟩ := H (s.reindex φ hφ) o c W ho hx hW r β hr hβ hβ' hR'
  exact ⟨φ ∘ ψ,w,hφ.comp hψ,hw⟩

end IndexGeometry.GEO12.Yamabe.Slices
end

namespace IndexGeometry.GEO12.Yamabe
open Geometry NormalFamily SmoothManifolds.BundleOperationsData SmoothManifolds.ModelData

/-- A joint representative for the moving charts gives uniform local bounds once
the base point and frame coordinates converge. -/
lemma NormalFamily.Represents.uniformGerm
    {M : Manifold} {P : ChartPartition M} {g₀ : RiemannianMetric M} {s : Slices P g₀}
    {c : TangentIndex s.normal.S} {o : M} {W : Fin M.dim → Euclidean M.dim}
    {F : ℕ → Flat M.dim → ℝ} (h : Represents s c o W F)
    (hp : Tendsto (params s c) atTop (𝓝 (limitParams c o W))) :
    UniformGerm F := by
  obtain ⟨G,hG,he⟩ := h
  exact UniformGerm.of_family hp hG he

/-- D04.11. Extract a convergent sequence of frames before applying the local
elliptic estimates. The radial classification is independent of the extraction. -/
theorem rescaling : Specs.IndexGeometry.GEO12.Yamabe.rescalingType := by
  refine ⟨?_, radialClassification⟩
  intro M P g₀ s r β hr hβ hβ' hR
  refine s.concentration_of_convergent_frames ?_ hr hβ hβ' hR
  intro u o c W ho hx hW r₀ α hr₀ hα hα' hR₀
  have hp : Tendsto (params u c) atTop (𝓝 (limitParams c o W)) :=
    (params_tendsto u c o W ho hx hW).fst_nhds.comp
      (tendsto_id.prodMk (tendsto_const_nhds (x := (0 : Flat M.dim))))
  obtain ⟨δ,hδ,hcharts⟩ := u.normal_charts
  choose d hd using hcharts
  obtain ⟨hA,hB⟩ := coefficient_families u c o W ho hx hW hδ d hd
  have hQ := scalar_family u c o W ho hx hW
  obtain ⟨J,hJ,hJ0,hvol⟩ := density_family u c o W ho hx hW
  exact u.concentration_of_normal_bounds hr₀ hα hα' hR₀ hδ d hd
    (fun i k => (hA i k).uniformGerm hp) (fun k => (hB k).uniformGerm hp)
    (hQ.uniformGerm hp) J (hJ.uniformGerm hp) hJ0 hvol

end IndexGeometry.GEO12.Yamabe
