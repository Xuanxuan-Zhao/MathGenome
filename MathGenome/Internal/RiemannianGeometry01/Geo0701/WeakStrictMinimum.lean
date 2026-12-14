import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakStrictMinimum
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakChartEquation
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PositiveCap
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.HarmonicReplacement
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SmoothWeakSolution
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.MetricEllipticity
import MathGenome.Internal.LinearPDE.P201.Elliptic.StrongMaximum
import MathGenome.Internal.LinearPDE.P201.Common.SpatialInterfaces
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.ScalarCalculus
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteExponentialMinimizers

import MathGenome.Internal.RiemannianGeometry01.Geo0701.HarmonicReplacement
import MathGenome.Internal.RiemannianGeometry01.Geo0701.PositiveCap
import MathGenome.Internal.RiemannianGeometry01.Geo0701.SmoothWeakSolution
import MathGenome.Internal.RiemannianGeometry01.Geo0701.WeakChartEquation
noncomputable section

open Set Metric Filter TopologicalSpace MeasureTheory
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.TangentBundleData
open SmoothManifolds.BundleOperationsData P202.MetricData
open P201Specs P201Specs.InteriorH2 P201Specs.Elliptic
open Geo0701.WeakLaplacianSpec Geo0701.MetricEllipticitySpec
open scoped ContDiff ENNReal InnerProductSpace Matrix.Norms.Elementwise Topology

namespace Geo0701.WeakStrictMinimum

private theorem eqZeroOn_of_nonnegative_solution {n : ℕ} (hn : 1 ≤ n)
    (a : Space n) (R : ℝ) (hR : 0 < R)
    (A : Dirichlet.MatrixField n) (b : Space n → Space n) (h : Space n → ℝ)
    (hcoeff : EllipticCoefficients ⟨ball a R, isOpen_ball⟩ A b 0)
    (hs : ContDiffOn ℝ ∞ h (ball a R)) (h0 : ∀ x ∈ ball a R, 0 ≤ h x)
    (heq : ∀ x ∈ ball a R, nondivergenceOperator A b 0 (-h) x = 0)
    (ha : h a = 0) : EqOn h 0 (ball a R) := by
  let Z := {x ∈ ball a R | h x = 0}
  have hZ : IsOpen Z := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    have hx' : x ∈ ball a R := hx.1
    obtain ⟨s, hs0, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball x hx'
    let V : Domain n := ⟨ball x (s / 2), isOpen_ball⟩
    have hcl : closure (V : Set (Space n)) ⊆ ball a R :=
      closure_minimal ball_subset_closedBall isClosed_closedBall |>.trans
        ((closedBall_subset_ball (half_lt_self hs0)).trans hsub)
    have hV : (V : Set (Space n)) ⊆ ball a R := subset_closure.trans hcl
    obtain ⟨hA, hb, hc, hsym, ell, hel, hbound⟩ := hcoeff
    have hcoeffV : EllipticCoefficients V A b 0 :=
      ⟨hA.mono hV, hb.mono hV, hc.mono hV, fun y hy => hsym y (hV hy),
        ell, hel, fun y hy => hbound y (hV hy)⟩
    refine ⟨s / 2, half_pos hs0, fun y hy => ⟨hV hy, ?_⟩⟩
    have hmax := P201.Elliptic.strongMaximumZeroOrderFree n hn V isBounded_ball
      ((convex_ball x _).isConnected ⟨x, mem_ball_self (half_pos hs0)⟩) A b 0 (-h)
      hcoeffV (fun _ _ => rfl) ((hs.neg.mono hV).of_le (by simp))
      (hs.neg.continuousOn.mono hcl) (fun t ht => (heq t (hV ht)).ge)
      x (mem_ball_self (half_pos hs0))
      (fun t ht => by change -h t ≤ -h x; rw [hx.2]; simpa using h0 t (hV ht)) y hy
    exact (neg_injective hmax).trans hx.2
  have hP : IsOpen {x ∈ ball a R | 0 < h x} := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have hB := isOpen_ball.mem_nhds hx.1
    exact (hs.continuousOn.continuousAt hB |>.eventually (Ioi_mem_nhds hx.2)).and hB |>.mono
      (fun y hy => ⟨hy.2, hy.1⟩)
  have hconn := (convex_ball a R).isPreconnected
  have hsub := IsPreconnected.subset_left_of_subset_union hZ hP
    (disjoint_left.mpr fun x hx hp => (ne_of_gt hp.2) hx.2)
    (fun x hx => by
      rcases (h0 x hx).eq_or_lt with hz | hp
      · exact Or.inl ⟨hx, hz.symm⟩
      · exact Or.inr ⟨hx, hp⟩)
    ⟨a, mem_ball_self hR, mem_ball_self hR, ha⟩ hconn
  exact fun x hx => (hsub hx).2

private theorem no_positive_boundary
    (cap : PositiveCapSpecs.existsPositiveCapStatement)
    (replace : Specs.Geo0701.HarmonicReplacement.ExistsReplacementStatement)
    (regular : SmoothWeakSolution.Spec.smoothWeakSolutionOfWeakEquation)
    {n : ℕ} (hn : 1 ≤ n) (a y : Space n) (R : ℝ) (hr : 0 < R) (hy : dist y a = R)
    (u : Space n → ℝ) (hu : ContinuousOn u (closedBall a R))
    (hu0 : ∀ x ∈ closedBall a R, 0 ≤ u x) (ha : u a = 0)
    (A : Dirichlet.MatrixField n)
    (v : H ℝ (⟨ball a R, isOpen_ball⟩ : Domain n) 1)
    (hv : (hUnderlying _ 1 v : Space n → ℝ) =ᵐ[domainMeasure (⟨ball a R, isOpen_ball⟩ : Domain n)] u)
    (hsuper : WeakComparison.Supersolution (⟨ball a R, isOpen_ball⟩ : Domain n) A 0 0 v)
    (hA : ContDiffOn ℝ ∞ A (ball a R))
    (hell : LocallyUniformlyElliptic ⟨ball a R, isOpen_ball⟩ (SmoothWeakSolution.Spec.operator A))
    (hbound : MemLp A ∞ (domainMeasure (⟨ball a R, isOpen_ball⟩ : Domain n)))
    (lam : ℝ) (hlam : 0 < lam)
    (hel : Dirichlet.Elliptic ⟨ball a R, isOpen_ball⟩ A lam)
    (hsym : Dirichlet.Symmetric ⟨ball a R, isOpen_ball⟩ A)
    (hcoeff : EllipticCoefficients ⟨ball a R, isOpen_ball⟩ A (firstOrder A) 0) :
    ¬ 0 < u y := by
  intro hpy
  let B : Domain n := ⟨ball a R, isOpen_ball⟩
  obtain ⟨w, _, _, _, _, hw, wSob, hwSob, hwNonzero⟩ := cap hn a y R hr hy u hu hu0 hpy
  have hmem : ∀ᵐ x ∂domainMeasure B, x ∈ ball a R :=
    ae_restrict_mem isOpen_ball.measurableSet
  have hwv : ∀ᵐ x ∂domainMeasure B, 0 ≤ hUnderlying B 1 wSob x ∧
      hUnderlying B 1 wSob x ≤ hUnderlying B 1 v x := by
    filter_upwards [hwSob, hv, hmem] with x hxw hxv hx
    exact hxw ▸ hxv ▸ hw x (ball_subset_closedBall hx)
  obtain ⟨s, _, _, hsEq, hsAE, hsNonzero⟩ :=
    replace hn a R hr A hbound lam hlam hel hsym v wSob hsuper hwNonzero hwv
  obtain ⟨h, hh, hhs, _, hEq, _⟩ := regular hn a R A s hA hell hsEq
  have hAebounds : ∀ᵐ x ∂domainMeasure B, 0 ≤ h x ∧ h x ≤ u x := by
    filter_upwards [hhs, hsAE, hv] with x hx hxle hxv
    exact hx ▸ hxv ▸ hxle
  have hhn : ∀ x ∈ ball a R, 0 ≤ h x := by
    have he : (fun x => max 0 (h x)) =ᵐ[domainMeasure B] h :=
      hAebounds.mono fun x hx => max_eq_right hx.1
    have HE := Measure.eqOn_open_of_ae_eq he isOpen_ball
      (continuousOn_const.sup' hh.continuousOn) hh.continuousOn
    exact fun x hx => max_eq_right_iff.mp (HE hx)
  have hhu : ∀ x ∈ ball a R, h x ≤ u x := by
    have he : (fun x => min (h x) (u x)) =ᵐ[domainMeasure B] h :=
      hAebounds.mono fun x hx => min_eq_left hx.2
    have HE := Measure.eqOn_open_of_ae_eq he isOpen_ball
      (hh.continuousOn.inf' (hu.mono ball_subset_closedBall)) hh.continuousOn
    exact fun x hx => min_eq_left_iff.mp (HE hx)
  have hna : h a = 0 := le_antisymm ((hhu a (mem_ball_self hr)).trans_eq ha)
    (hhn a (mem_ball_self hr))
  have hneg : ∀ x ∈ ball a R, nondivergenceOperator A (firstOrder A) 0 (-h) x = 0 := by
    intro x hx
    have hfirst (f : Space n → ℝ) (i : Fin n) : firstPartial (-f) i = -firstPartial f i := by
      funext t
      simp only [firstPartial, fderiv_neg, neg_apply, Pi.neg_apply]
    have hsecond (i j : Fin n) : secondPartial (-h) i j x = -secondPartial h i j x := by
      simp only [secondPartial, hfirst, Pi.neg_apply]
    have H := hEq x hx
    change (∑ i, ∑ j, A x i j * secondPartial h i j x) +
      (∑ i, ∑ j, firstPartial (fun t => A t i j) i x * firstPartial h j x) = 0 at H
    have hdrift : (∑ j, firstOrder A x j * firstPartial h j x) =
        ∑ i, ∑ j, firstPartial (fun t => A t i j) i x * firstPartial h j x := by
      simp only [firstOrder, PiLp.toLp_apply, Finset.sum_mul]
      exact Finset.sum_comm
    simp only [nondivergenceOperator, hsecond, hfirst, Pi.neg_apply, mul_neg,
      Finset.sum_neg_distrib, Pi.zero_apply, zero_mul, add_zero, hdrift, ← neg_add, H, neg_zero]
  have hz := eqZeroOn_of_nonnegative_solution hn a R hr A (firstOrder A) h hcoeff hh hhn hneg hna
  apply hsNonzero
  apply P201.hilbertUnderlyingInjective B 1
  apply MeasureTheory.Lp.ext
  rw [map_zero]
  filter_upwards [hhs, hmem, MeasureTheory.Lp.coeFn_zero (E := ℝ) (p := 2) (μ := domainMeasure B)]
    with t ht htm htz
  exact ht.symm.trans ((hz htm).trans htz.symm)


universe u
section MetricCoefficients
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

private theorem smooth_in_coordinates (c : TangentIndex S) {f : M → ℝ}
    (hf : ∀ p ∈ c.val.source, SmoothManifolds.FrameData.VectorSmoothAt S.smoothStructure.val f p) :
    ContDiffOn ℝ ∞ (f ∘ (chart c).symm) (chart c).target := by
  intro x hx
  let e := chart c
  let p := e.symm x
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
  have hp : p ∈ c.val.source := e.map_target hx
  obtain ⟨W, hW, hpW, F, hF, heq⟩ := (hf p hp).2 c.val c.property hp
  have hcoord (y : Space n) (hy : y ∈ e.target) : (c.val (e.symm y)).val = L y := by
    have h : L.symm (c.val (e.symm y)).val = y := e.right_inv hy
    exact L.symm_apply_eq.mp h
  have hFD := (hF.contDiffAt (hW.mem_nhds (hcoord x hx ▸ hpW))).comp x L.contDiff.contDiffAt
  apply ContDiffAt.contDiffWithinAt
  apply hFD.congr_of_eventuallyEq
  filter_upwards [e.open_target.mem_nhds hx, (e.continuousAt_symm hx).eventually heq] with y hy hFy
  exact ((congrArg F (hcoord y hy)).symm.trans hFy).symm

private theorem smooth_det {G : Dirichlet.MatrixField n} {D : Set (Space n)}
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun x => G x i j) D) :
    ContDiffOn ℝ ∞ (fun x => (G x).det) D := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
    (contDiffOn_prod fun i _ => hG (σ i) i)

private theorem tangent_baseSet (c : TangentIndex S) :
    (P202.ConnectionData.tangentBundle S).baseSet c = c.val.source :=
  (tangentRealization S).baseSet c

private theorem metric_coefficients_smooth (g : RiemannianMetric S) (c : TangentIndex S) :
    ContDiffOn ℝ ∞ (coefficientMatrix g c) (chart c).target := by
  classical
  let D := (chart c).target
  let G : Dirichlet.MatrixField n := fun x => P202.LeviCivitaData.metricMatrix g c ((chart c).symm x)
  have hG (i j : Fin n) : ContDiffOn ℝ ∞ (fun x => G x i j) D :=
    smooth_in_coordinates c fun p hp => P202.Geometry.ScalarCalculus.metric_entry_smooth g c ⟨p, tangent_baseSet c ▸ hp⟩ i j
  have hd := smooth_det hG
  have hdinv := hd.inv (fun x hx => P202.Geometry.LeviCivita.metricMatrix_det_ne_zero g c _
    (tangent_baseSet c ▸ (show _ ∈ c.val.source from (chart c).map_target hx)))
  have hr := smooth_in_coordinates c (fun p hp =>
    P202.Geometry.ScalarCalculus.rho_smooth g c ⟨p,tangent_baseSet c ▸ hp⟩)
  have hadj (i j : Fin n) : ContDiffOn ℝ ∞ (fun x => (G x).adjugate i j) D := by
    simp only [Matrix.adjugate_apply]
    apply smooth_det
    intro k l
    by_cases hk : k = j
    · subst k
      simpa using (contDiffOn_const (c := (Pi.single (M := fun _ : Fin n => ℝ) i 1) l) :
        ContDiffOn ℝ ∞ _ D)
    · simpa [Matrix.updateRow_ne hk] using hG k l
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  simp only [coefficientMatrix, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact hr.mul (hdinv.mul (hadj i j))

private theorem metric_coefficients_pos (g : RiemannianMetric S) (c : TangentIndex S)
    (x : Space n) (hx : x ∈ (chart c).target) : (coefficientMatrix g c x).PosDef := by
  let p : (P202.ConnectionData.tangentBundle S).baseSet c := ⟨(chart c).symm x, tangent_baseSet c ▸ (show _ ∈ c.val.source from (chart c).map_target hx)⟩
  have h := P202.Geometry.ScalarCalculus.metric_matrix_positive g c p
  have hr := P202.Geometry.ScalarCalculus.rho_positive g c p
  exact h.inv.smul hr

private theorem matrix_pairing (A : Matrix (Fin n) (Fin n) ℝ) (v : Space n) :
    inner ℝ (Dirichlet.matrixOperator A v) v = ∑ i, ∑ j, A i j * v j * v i := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  congr 1
  funext i
  change v i * (A.mulVec (WithLp.ofLp v)) i = _
  rw [mul_comm]
  simp [Matrix.mulVec, dotProduct, Finset.sum_mul]

private theorem uniform_strength {K : Set (Space n)} (hK : IsCompact K)
    (A : Dirichlet.MatrixField n) (hA : ContinuousOn A K) (hp : ∀ x ∈ K, (A x).PosDef) :
    ∃ l : ℝ, 0 < l ∧ ∀ x ∈ K, ∀ v : Space n,
      l * ‖v‖ ^ 2 ≤ ∑ i, ∑ j, A x i j * v j * v i := by
  let Q : Space n × Space n → ℝ := fun p => ∑ i, ∑ j, A p.1 i j * p.2 j * p.2 i
  let T := K ×ˢ sphere (0 : Space n) 1
  have hT : IsCompact T := hK.prod (isCompact_sphere _ _)
  have hQ : ContinuousOn Q T := by
    apply continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact ((((continuous_apply j).comp (continuous_apply i)).comp_continuousOn
      (hA.comp continuous_fst.continuousOn (fun p (h : p ∈ T) => h.1))).mul
      ((PiLp.continuous_apply 2 _ j).comp continuous_snd).continuousOn).mul
      ((PiLp.continuous_apply 2 _ i).comp continuous_snd).continuousOn
  have hpos (p : Space n × Space n) (h : p ∈ T) : 0 < Q p := by
    have hn : ‖p.2‖ = 1 := by simpa [mem_sphere, dist_zero_right] using h.2
    have hv : WithLp.ofLp p.2 ≠ 0 := by
      intro hz
      have he : p.2 = 0 := (PiLp.continuousLinearEquiv 2 ℝ _).injective hz
      simp [he] at hn
    have H := (hp p.1 h.1).dotProduct_mulVec_pos hv
    simpa [Q, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm, mul_left_comm] using H
  by_cases hne : T.Nonempty
  · obtain ⟨p, hpT, hmin⟩ := hT.exists_isMinOn hne hQ
    refine ⟨Q p, hpos p hpT, fun x hx v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn := norm_pos_iff.mpr hv
    let w := ‖v‖⁻¹ • v
    have hw : w ∈ sphere (0 : Space n) 1 := by
      simp [w, norm_smul, hn.ne']
    have H : Q p ≤ Q (x,w) := hmin ⟨hx,hw⟩
    have hscale : ‖v‖ ^ 2 * Q (x,w) = Q (x,v) := by
      dsimp [Q]
      simp only [Finset.mul_sum, w, PiLp.smul_apply, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      field_simp
    calc
      _ = ‖v‖ ^ 2 * Q p := mul_comm _ _
      _ ≤ ‖v‖ ^ 2 * Q (x,w) := mul_le_mul_of_nonneg_left H (sq_nonneg _)
      _ = _ := hscale
  · refine ⟨1, zero_lt_one, fun x hx v => ?_⟩
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    have hn := norm_pos_iff.mpr hv
    exact (hne ⟨(x, ‖v‖⁻¹ • v), hx, by
      simp [norm_smul, hn.ne']⟩).elim

end MetricCoefficients

private theorem continuousOn_of_locallyLipschitz
    {n : ℕ} {M : Type u} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S) (U : Opens M)
    (f : M → ℝ) (hf : locallyLipschitz g U f) : ContinuousOn f U := by
  open P202.CompleteExponentialData P202.Geometry.CompleteExponentialMinimizers in
  intro p hp
  obtain ⟨V, hpV, _, C, hC⟩ := hf p hp
  have hd : Continuous (fun q => lengthDistance g q p) := (lengthDistance_continuous g).comp (continuous_id.prodMk continuous_const)
  have H : Tendsto (fun q => (C : ℝ) * lengthDistance g q p) (𝓝 p) (𝓝 0) := by
    have H' : ContinuousAt (fun q => (C : ℝ) * lengthDistance g q p) p :=
      continuous_const.continuousAt.mul hd.continuousAt
    simpa [ContinuousAt, lengthDistance_self] using H'
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [V.isOpen.mem_nhds hpV, H.eventually (Iio_mem_nhds hε)] with q hq hlt
  exact (hC q hq p hpV).trans_lt hlt

/-- Conditional derivation of the zero-set principle from the coordinate weak
equation, positive cap, harmonic replacement and its interior regularity. -/
theorem zeroSet_conditional
    (chartH1 : WeakChartEquationSpec.LocallyH1Statement.{u})
    (chartSuper : WeakChartEquationSpec.SuperharmonicStatement.{u})
    (cap : PositiveCapSpecs.existsPositiveCapStatement)
    (replace : Specs.Geo0701.HarmonicReplacement.ExistsReplacementStatement)
    (regular : SmoothWeakSolution.Spec.smoothWeakSolutionOfWeakEquation) :
    WeakStrictMinimumSpec.Statement.{u} := by
  intro n M _ S _ g U f hf hsuper hnonneg
  have hcont := continuousOn_of_locallyLipschitz g U f hf
  let Z := {x ∈ (U : Set M) | f x = 0}
  have hZ : IsOpen Z := by
    apply isOpen_iff_forall_mem_open.mpr
    intro p hp
    obtain ⟨c, hpc⟩ := (P202.ConnectionData.tangentBundle S).covers p
    have hpchart : p ∈ (chart c).source := tangent_baseSet c ▸ hpc
    let e := chart c
    let a := e p
    let Ω := chartDomain c U
    have ha : a ∈ (Ω : Set (Space n)) :=
      ⟨e.map_source hpchart, by change e.symm (e p) ∈ U; rw [e.left_inv hpchart]; exact hp.1⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp Ω.isOpen a ha
    let V := e.source ∩ e ⁻¹' ball a r
    refine ⟨V, ?_, e.isOpen_inter_preimage isOpen_ball, hpchart, mem_ball_self hr⟩
    intro q hq
    have hq' : q ∈ e.source ∧ e q ∈ ball a r := hq
    have hqΩ := hsub hq'.2
    have hqU : q ∈ U := by
      have h := hqΩ.2
      change e.symm (e q) ∈ U at h
      rwa [e.left_inv hq'.1] at h
    refine ⟨hqU, le_antisymm (le_of_not_gt ?_) (hnonneg q hqU)⟩
    intro hqpos
    have hqp : q ≠ p := fun h => (ne_of_gt hqpos) (h ▸ hp.2)
    let y := e q
    have hy_ne : y ≠ a := fun h => hqp (e.injOn hq'.1 hpchart h)
    have hn : 1 ≤ n := by
      cases n with
      | zero =>
        exfalso
        apply hy_ne
        exact Subsingleton.elim _ _
      | succ k => exact Nat.succ_le_succ (Nat.zero_le k)
    let R := dist y a
    have hR : 0 < R := dist_pos.mpr hy_ne
    have hRr : R < r := hq'.2
    let B : Domain n := ⟨ball a R, isOpen_ball⟩
    have hcl : closedBall a R ⊆ (Ω : Set (Space n)) :=
      (closedBall_subset_ball hRr).trans hsub
    have hB : RelativelyCompactIn B Ω := ⟨isCompact_closedBall a R |>.of_isClosed_subset
      isClosed_closure (closure_minimal ball_subset_closedBall isClosed_closedBall),
      (closure_minimal ball_subset_closedBall isClosed_closedBall).trans hcl⟩
    let A := coefficientMatrix g c
    let fcoord := f ∘ e.symm
    have hcf : ContinuousOn fcoord (closedBall a R) :=
      hcont.comp (e.symm.continuousOn.mono fun _ hx => (hcl hx).1) (fun _ hx => (hcl hx).2)
    have hf0 : ∀ x ∈ closedBall a R, 0 ≤ fcoord x := fun x hx => hnonneg _ (hcl hx).2
    have hfa : fcoord a = 0 := (congrArg f (e.left_inv hpchart)).trans hp.2
    obtain ⟨v, hv⟩ := chartH1 g U f c hn hf B hB
    have hweak := chartSuper g U f c hn hf hsuper B hB v hv
    have hAk : ContDiffOn ℝ ∞ A (closedBall a R) :=
      (metric_coefficients_smooth g c).mono (fun _ hx => (hcl hx).1)
    have hpos (x : Space n) (hx : x ∈ closedBall a R) : (A x).PosDef :=
      metric_coefficients_pos g c x (hcl hx).1
    obtain ⟨l, hl, hbound⟩ := uniform_strength (isCompact_closedBall a R) A hAk.continuousOn hpos
    have hsym (x : Space n) (hx : x ∈ (B : Set (Space n))) (i j : Fin n) :
        A x i j = A x j i := by
      have h := congrArg (fun m : Matrix (Fin n) (Fin n) ℝ => m j i)
        (hpos x (ball_subset_closedBall hx)).isHermitian
      simpa [Matrix.conjTranspose_apply] using h
    have hmem : ∀ᵐ x ∂domainMeasure B, x ∈ (B : Set (Space n)) :=
      ae_restrict_mem B.isOpen.measurableSet
    have hell : Dirichlet.Elliptic B A l := hmem.mono fun x hx => hbound x (ball_subset_closedBall hx)
    have hsymAE : Dirichlet.Symmetric B A := hmem.mono hsym
    have hloc : LocallyUniformlyElliptic B (SmoothWeakSolution.Spec.operator A) := by
      intro K _ hK
      exact ⟨l, hl, fun x hx ξ => by
        rw [SmoothWeakSolution.Spec.operator, matrix_pairing]
        exact hbound x (ball_subset_closedBall (hK hx)) ξ⟩
    let hAo : ContDiffOn ℝ ∞ A (B : Set (Space n)) := hAk.mono ball_subset_closedBall
    have hb : ContinuousOn (firstOrder A) (B : Set (Space n)) := by
      let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)
      have hD : ContinuousOn (fun x (j : Fin n) =>
          ∑ i, firstPartial (fun t => A t i j) i x) (B : Set (Space n)) := by
        apply continuousOn_pi.mpr
        intro j
        apply continuousOn_finsetSum
        intro i _
        have hentry : ContDiffOn ℝ ∞ (fun t => A t i j) (B : Set (Space n)) :=
          (contDiffOn_pi.mp (contDiffOn_pi.mp hAo i)) j
        exact (ContinuousLinearMap.apply ℝ ℝ (coordinate n i)).continuous.comp_continuousOn
          (hentry.continuousOn_fderiv_of_isOpen B.isOpen (by simp))
      exact L.symm.continuous.comp_continuousOn hD
    have hcoeff : EllipticCoefficients B A (firstOrder A) 0 :=
      ⟨hAo.continuousOn, hb, continuousOn_const, hsym, l, hl, fun x hx ξ => by
        simpa only [mul_right_comm] using hbound x (ball_subset_closedBall hx) ξ⟩
    obtain ⟨t, _, ht⟩ := (isCompact_closedBall a R).exists_isMaxOn
      ⟨a, mem_closedBall_self hR.le⟩ hAk.continuousOn.norm
    have hLp : MemLp A ∞ (domainMeasure B) :=
      memLp_top_of_bound (hAo.continuousOn.aestronglyMeasurable B.isOpen.measurableSet)
        ‖A t‖ (hmem.mono fun x hx => ht (ball_subset_closedBall hx))
    exact no_positive_boundary cap replace regular hn a y R hR rfl fcoord hcf hf0 hfa
      A v hv hweak hAo hloc hLp l hl hell hsymAE hcoeff
      (show 0 < f (e.symm (e q)) by rwa [e.left_inv hq'.1])
  refine ⟨hZ, fun hpre z hz hfz x hx => ?_⟩
  have hP : IsOpen {x ∈ (U : Set M) | 0 < f x} := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    have hU := U.isOpen.mem_nhds ht.1
    exact ((hcont.continuousAt hU).eventually (Ioi_mem_nhds ht.2)).and hU |>.mono
      (fun y hy => ⟨hy.2, hy.1⟩)
  have hsub : (U : Set M) ⊆ Z :=
    IsPreconnected.subset_left_of_subset_union hZ hP
      (disjoint_left.mpr fun t ht htp => (ne_of_gt htp.2) ht.2)
      (fun t ht => by
        rcases (hnonneg t ht).eq_or_lt with he | hlt
        · exact Or.inl ⟨ht, he.symm⟩
        · exact Or.inr ⟨ht, hlt⟩)
      ⟨z, hz, hz, hfz⟩ hpre
  exact (hsub hx).2

end Geo0701.WeakStrictMinimum

universe v8_closure_e7f9c1530a5dae53_u0
theorem _root_.«Geo0701».«WeakStrictMinimum».«zeroSet» : _root_.«Geo0701».«WeakStrictMinimumSpec».«Statement».{v8_closure_e7f9c1530a5dae53_u0} :=
  @_root_.«Geo0701».«WeakStrictMinimum».«zeroSet_conditional».{v8_closure_e7f9c1530a5dae53_u0} (@_root_.«Geo0701».«WeakChartEquation».«locallyH1».{v8_closure_e7f9c1530a5dae53_u0}) (@_root_.«Geo0701».«WeakChartEquation».«superharmonic».{v8_closure_e7f9c1530a5dae53_u0}) (@_root_.«Geo0701».«PositiveCap».«existsPositiveCap») (@_root_.«Geo0701».«HarmonicReplacement».«exists_replacement») (@_root_.«Geo0701».«SmoothWeakSolution».«smoothWeakSolutionOfWeakEquation»)
