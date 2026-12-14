import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricEllipticity
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakLaplacian
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike

open Set Filter TopologicalSpace MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData
open SmoothManifolds.FrameData P202.MetricData P201Specs
open P202.Geometry.ScalarCalculus
open scoped ContDiff Matrix.Norms.Elementwise ENNReal Topology

namespace Geo0701.MetricEllipticity

noncomputable section

open WeakLaplacianSpec (chart coefficientMatrix coefficientOperator chartDensity)
open MetricEllipticitySpec (firstOrder)

universe u
variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

private theorem coord_source (c : TangentIndex S) {x : Space n} (hx : x ∈ (chart c).target) :
    (chart c).symm x ∈ c.val.source :=
  (chart c).map_target hx

private theorem inCoordinates (c : TangentIndex S) {f : M → ℝ} {x : Space n}
    (hx : x ∈ (chart c).target)
    (hf : VectorSmoothAt S.smoothStructure.val f ((chart c).symm x)) :
    ContDiffAt ℝ ∞ (fun y => f ((chart c).symm y)) x := by
  have hp := coord_source c hx
  obtain ⟨W, hW, hWx, F, hF, hEq⟩ := hf.2 c.val c.property hp
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hcoord : ∀ y ∈ (chart c).target, (c.val ((chart c).symm y)).val = e y := by
    intro y hy
    exact congrArg (fun z => e z) ((chart c).right_inv hy)
  have hF' : ContDiffAt ℝ ∞ F (e x) := by
    rw [← hcoord x hx]
    exact (hF _ hWx).contDiffAt (hW.mem_nhds hWx)
  have hs : ContDiffAt ℝ ∞ (fun y => F (e y)) x :=
    hF'.comp x
      e.contDiff.contDiffAt
  have hm : Tendsto (chart c).symm (𝓝 x) (𝓝 ((chart c).symm x)) :=
    ((chart c).symm.continuousOn x hx).continuousAt ((chart c).open_target.mem_nhds hx)
  apply hs.congr_of_eventuallyEq
  filter_upwards [hm.eventually hEq, (chart c).open_target.mem_nhds hx] with y hy hy'
  simpa only [hcoord y hy'] using hy.symm

private theorem smoothAt_matrix (g : RiemannianMetric S) (c : TangentIndex S)
    {x : Space n} (hx : x ∈ (chart c).target) :
    ContDiffAt ℝ ∞ (coefficientMatrix g c) x := by
  let p : (P202.ConnectionData.tangentBundle S).baseSet c := ⟨_, (tangentRealization S).baseSet c ▸ coord_source c hx⟩
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro j
  exact (inCoordinates c hx (rho_smooth g c p)).mul
    (inCoordinates c hx (inverse_metric_smooth g c p i j))

theorem smooth : MetricEllipticitySpec.SmoothStatement := by
  intro n M _ S g c x hx
  exact (smoothAt_matrix g c hx).contDiffWithinAt

private theorem metric_inv_pos (g : RiemannianMetric S) (c : TangentIndex S)
    {x : Space n} (hx : x ∈ (chart c).target) :
    ((P202.LeviCivitaData.metricMatrix g c ((chart c).symm x))⁻¹).PosDef :=
  (metric_matrix_positive g c ⟨_, (tangentRealization S).baseSet c ▸ coord_source c hx⟩).inv

theorem symmetric : MetricEllipticitySpec.SymmetricStatement := by
  intro n M _ S g c x hx i j
  have hm := congrFun (congrFun (metric_inv_pos g c hx).isHermitian.eq j) i
  simpa only [Matrix.conjTranspose_apply, star_trivial, coefficientMatrix, Matrix.smul_apply, smul_eq_mul] using
    congrArg (fun v => chartDensity g c x * v) hm

theorem matrixPairing : MetricEllipticitySpec.PairingStatement := by
  intro n A ξ η
  have hmul (i : Fin n) :
      (Dirichlet.matrixOperator A ξ) i = ∑ j, A i j * ξ j := rfl
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hmul]
  simp_rw [mul_comm (η _), Finset.sum_mul]

theorem energyPairing : MetricEllipticitySpec.EnergyPairingStatement := by
  intro n Ω A u v
  have hgrad (w : H ℝ Ω 1) :
      (hGradient w : Space n → Space n) =ᵐ[domainMeasure Ω]
        fun x => WithLp.toLp 2 (fun j => hFirstDerivative w j x) :=
    MemLp.coeFn_toLp _
  rw [ellipticEnergyForm]
  apply integral_congr_ae (μ := domainMeasure Ω)
  filter_upwards [hgrad u, hgrad v] with x hu hv
  rw [hu, hv, matrixPairing]
  rfl

private theorem operator_smoothAt (g : RiemannianMetric S) (c : TangentIndex S)
    {x : Space n} (hx : x ∈ (chart c).target) :
    ContDiffAt ℝ ∞ (coefficientOperator g c) x :=
  Dirichlet.matrixOperator.contDiff.contDiffAt.comp x (smoothAt_matrix g c hx)

private theorem quadratic_pos (g : RiemannianMetric S) (c : TangentIndex S)
    {x : Space n} (hx : x ∈ (chart c).target) {ξ : Space n} (hξ : ξ ≠ 0) :
    0 < inner ℝ (coefficientOperator g c x ξ) ξ := by
  let G := (P202.LeviCivitaData.metricMatrix g c ((chart c).symm x))⁻¹
  have hG : G.PosDef := metric_inv_pos g c hx
  have hvec : WithLp.ofLp ξ ≠ 0 := fun h => hξ (WithLp.ofLp_injective 2 h)
  have hq := hG.dotProduct_mulVec_pos hvec
  have hρ : 0 < chartDensity g c x :=
    rho_positive g c ⟨_, (tangentRealization S).baseSet c ▸ coord_source c hx⟩
  change 0 < inner ℝ (Dirichlet.matrixOperator (chartDensity g c x • G) ξ) ξ
  rw [map_smul, smul_apply, real_inner_smul_left]
  apply mul_pos hρ
  rw [matrixPairing]
  simpa only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_comm (WithLp.ofLp ξ _), Finset.sum_mul] using hq

private theorem compactEllipticity (g : RiemannianMetric S) (c : TangentIndex S)
    {K : Set (Space n)} (hK : IsCompact K) (hsub : K ⊆ (chart c).target) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ x ∈ K, ∀ ξ : Space n,
      lam * ‖ξ‖ ^ 2 ≤ inner ℝ (coefficientOperator g c x ξ) ξ := by
  let T := K ×ˢ Metric.sphere (0 : Space n) 1
  let Q := fun z : Space n × Space n => inner ℝ (coefficientOperator g c z.1 z.2) z.2
  have hQ : ContinuousOn Q T := by
    have hA : ContinuousOn (coefficientOperator g c) K :=
      fun x hx => (operator_smoothAt g c (hsub hx)).continuousAt.continuousWithinAt
    exact ((hA.comp continuous_fst.continuousOn (fun _ hz => hz.1)).clm_apply
      continuous_snd.continuousOn).inner continuous_snd.continuousOn
  have hunit {v : Space n} (hv : v ∈ Metric.sphere (0 : Space n) 1) : ‖v‖ = 1 :=
    mem_sphere_zero_iff_norm.mp hv
  have hpos (z : Space n × Space n) (hz : z ∈ T) : 0 < Q z := by
    apply quadratic_pos g c (hsub hz.1)
    intro hzero
    have hv := hunit hz.2
    simp [hzero] at hv
  have hmin : ∃ lam : ℝ, 0 < lam ∧ ∀ z ∈ T, lam ≤ Q z := by
    by_cases hne : T.Nonempty
    · obtain ⟨z, hz, hmin⟩ := (hK.prod (isCompact_sphere _ _)).exists_isMinOn hne hQ
      exact ⟨Q z, hpos z hz, fun w hw => hmin hw⟩
    · exact ⟨1, one_pos, fun z hz => (hne ⟨z, hz⟩).elim⟩
  obtain ⟨lam, hlam, hb⟩ := hmin
  refine ⟨lam, hlam, fun x hx ξ => ?_⟩
  by_cases hξ : ξ = 0
  · simp [hξ]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let v : Space n := ‖ξ‖⁻¹ • ξ
  have hv : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), inv_mul_cancel₀ hn.ne']
  have hξv : ‖ξ‖ • v = ξ := by
    simp [v, smul_smul, mul_inv_cancel₀ hn.ne']
  have hbound := hb (x, v) ⟨hx, mem_sphere_zero_iff_norm.mpr hv⟩
  calc
    lam * ‖ξ‖ ^ 2 ≤ Q (x, v) * ‖ξ‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
    _ = inner ℝ (coefficientOperator g c x (‖ξ‖ • v)) (‖ξ‖ • v) := by
      simp only [Q, map_smul, real_inner_smul_left, real_inner_smul_right]
      ring
    _ = inner ℝ (coefficientOperator g c x ξ) ξ := by
      rw [hξv]

theorem localBounds : MetricEllipticitySpec.LocalBoundsStatement := by
  intro n M _ S g c
  constructor
  · intro x hx
    obtain ⟨L, V, hV, hL⟩ := ((operator_smoothAt g c hx).of_le (by norm_num :
      (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).exists_lipschitzOnWith
    exact ⟨L, V, nhdsWithin_le_nhds hV, hL⟩
  · intro Ω hΩ K hK hsub
    exact compactEllipticity g c hK (hsub.trans hΩ)

private theorem continuousFirstOrder (g : RiemannianMetric S) (c : TangentIndex S) :
    ContinuousOn (firstOrder (coefficientMatrix g c)) (chart c).target := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  apply e.symm.continuous.comp_continuousOn
  apply continuousOn_pi.mpr
  intro j
  apply continuousOn_finsetSum
  intro i _
  have hentry := contDiffOn_pi.mp (contDiffOn_pi.mp (smooth g c) i) j
  have hd := hentry.continuousOn_fderiv_of_isOpen (chart c).open_target (by norm_num :
    (1 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  exact hd.clm_apply continuousOn_const

theorem compactClosure : MetricEllipticitySpec.CompactClosureStatement := by
  intro n M _ S g c Ω hK hsub
  have hΩ : (Ω : Set (Space n)) ⊆ (chart c).target := subset_closure.trans hsub
  have hA := (smooth g c).continuousOn
  have hop : ContinuousOn (coefficientOperator g c) (chart c).target :=
    Dirichlet.matrixOperator.continuous.comp_continuousOn hA
  obtain ⟨lam, hlam, hbound⟩ := compactEllipticity g c hK hsub
  have hell x (hx : x ∈ closure (Ω : Set (Space n))) (ξ : Space n) :
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, coefficientMatrix g c x i j * ξ j * ξ i := by
    exact (hbound x hx ξ).trans_eq (matrixPairing _ _ _)
  have hmem : ∀ᵐ x ∂domainMeasure Ω, x ∈ (Ω : Set (Space n)) :=
    ae_restrict_mem Ω.isOpen.measurableSet
  have hsym x (hx : x ∈ (Ω : Set (Space n))) := symmetric g c x (hΩ hx)
  refine ⟨hK.exists_bound_of_continuousOn (hop.mono hsub),
    ⟨lam, hlam, hell, hmem.mono fun x hx => hell x (subset_closure hx)⟩,
    ?_, hmem.mono hsym, ?_⟩
  · obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hA.mono hsub)
    exact memLp_top_of_bound ((hA.mono hΩ).aestronglyMeasurable Ω.isOpen.measurableSet)
      B (hmem.mono fun x hx => hB x (subset_closure hx))
  · refine ⟨hA.mono hΩ, (continuousFirstOrder g c).mono hΩ, continuousOn_const, hsym,
      lam, hlam, fun x hx ξ => ?_⟩
    simpa only [mul_right_comm] using hell x (subset_closure hx) ξ

theorem quantitativeBounds : MetricEllipticitySpec.QuantitativeBoundsStatement := by
  intro n M _ S g c Ω hconv hK hsub
  have hop : ContDiffOn ℝ ∞ (coefficientOperator g c) (closure (Ω : Set (Space n))) :=
    fun x hx => (operator_smoothAt g c (hsub hx)).contDiffWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hop.continuousOn
  obtain ⟨L, hL⟩ := hop.exists_lipschitzOnWith (by simp) hconv.closure hK
  obtain ⟨lam, hlam, hell⟩ := compactEllipticity g c hK hsub
  exact ⟨⟨max B 0, le_max_right _ _⟩, L, lam, hlam,
    fun x hx => (hB x (subset_closure hx)).trans (le_max_left _ _),
    hL.mono subset_closure, fun x hx => hell x (subset_closure hx)⟩

end
end Geo0701.MetricEllipticity
