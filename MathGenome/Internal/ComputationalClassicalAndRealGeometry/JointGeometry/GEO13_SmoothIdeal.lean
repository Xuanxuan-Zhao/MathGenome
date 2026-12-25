import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_SmoothIdeal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity

open Set Filter MvPolynomial MeasureTheory
open Function (support mem_support notMem_support)
open JointGeometry.Nash JointGeometry.RealAffine JointGeometry.AffineCotangent
open scoped ContDiff Manifold Topology Interval

namespace JointGeometry.SmoothIdeal

noncomputable section

open private polynomialDerivative polynomialMap_hasFDerivAt polynomialMap_analytic
  polynomialDerivative_surjective eq_zero_near_of_local_generators
  exists_normal_split from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_AffineCharts

private theorem smooth_eval {n : ℕ} (p : Poly n) :
    ContDiff ℝ ∞ (fun z : Euclidean n => eval (coordinates n z) p) :=
  contDiff_iff_contDiffAt.mpr fun x =>
    (AnalyticAt.aeval_mvPolynomial
      (fun i => ((ContinuousLinearMap.proj i).comp (coordinates n).toContinuousLinearMap).analyticAt x)
      p).contDiffAt

section Integration

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem smooth_parameter_derivative {g : X × ℝ → Y} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun q : X × ℝ => fderiv ℝ (fun x => g (x, q.2)) q.1) :=
  (hg.comp (contDiff_snd.prodMk contDiff_fst.snd)).fderiv contDiff_fst (by simp)

variable [ProperSpace X]

private theorem hasFDerivAt_parameter_integral {g : X × ℝ → Y} (hg : ContDiff ℝ ∞ g) (x : X) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, g (y, t))
      (∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => g (y, t)) x) x := by
  let D (q : X × ℝ) := fderiv ℝ (fun y => g (y, q.2)) q.1
  have hD : Continuous D := (smooth_parameter_derivative hg).continuous
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall x 1).prod (isCompact_Icc (α := ℝ) (a := 0) (b := 1))).bddAbove_image
      hD.norm.continuousOn
  have hcont (y : X) : Continuous (fun t => g (y, t)) :=
    hg.continuous.comp (continuous_const.prodMk continuous_id)
  have hdcont : Continuous (fun t => D (x, t)) :=
    hD.comp (continuous_const.prodMk continuous_id)
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume) (s := Metric.ball x 1) (bound := fun _ => C)
    (F := fun y t => g (y, t)) (F' := fun y t => D (y,t))
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (hcont y).aestronglyMeasurable)
    ((hcont x).intervalIntegrable _ _) hdcont.aestronglyMeasurable
  · exact Eventually.of_forall fun t ht y hy =>
      hC (mem_image_of_mem (fun q => ‖D q‖)
        ⟨Metric.ball_subset_closedBall hy, Ioc_subset_Icc_self (by
          simpa only [uIoc_of_le zero_le_one] using ht)⟩)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun t _ y _ =>
      ((hg.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) y).hasFDerivAt

private theorem smooth_parameter_integral {g : X × ℝ → Y} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..1, g (x, t)) := by
  apply contDiff_infty.mpr
  intro j
  induction j generalizing Y with
  | zero =>
    exact contDiff_zero.mpr (show Differentiable ℝ _ from
      fun x => (hasFDerivAt_parameter_integral hg x).differentiableAt).continuous
  | succ j ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hasFDerivAt_parameter_integral hg x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (fun x => ∫ t in (0 : ℝ)..1, g (x,t)) =
        (fun x => ∫ t in (0 : ℝ)..1, fderiv ℝ (fun y => g (y,t)) x) from
      funext fun x => (hasFDerivAt_parameter_integral hg x).fderiv]
    exact ih (smooth_parameter_derivative hg)

end Integration

/-- Smooth division by the normal coordinates in a split Euclidean space. -/
private theorem normal_coordinate_difference {d k : ℕ}
    {G : Euclidean d × Euclidean k → ℝ} (hG : ContDiff ℝ ∞ G) :
    ∃ H : Fin k → (Euclidean d × Euclidean k) → ℝ, (∀ i, ContDiff ℝ ∞ (H i)) ∧
      ∀ a b, G (a,b) - G (a,0) = ∑ i, coordinates k b i * H i (a,b) := by
  classical
  let v (i : Fin k) : Euclidean k := (coordinates k).symm (Pi.single i 1)
  let integrand (i : Fin k) (q : (Euclidean d × Euclidean k) × ℝ) :=
    fderiv ℝ G (q.1.1, q.2 • q.1.2) (0, v i)
  have hi (i : Fin k) : ContDiff ℝ ∞ (integrand i) :=
    ((hG.fderiv_right (by simp)).comp
      (contDiff_fst.fst.prodMk (contDiff_snd.smul contDiff_fst.snd))).clm_apply contDiff_const
  refine ⟨fun i q => ∫ t in (0 : ℝ)..1, integrand i (q,t),
    fun i => smooth_parameter_integral (hi i), ?_⟩
  intro a b
  have hb : ((0 : Euclidean d), b) = ∑ i : Fin k, coordinates k b i • (0, v i) := by
    have h : b = ∑ i : Fin k, coordinates k b i • v i := by
      apply (coordinates k).injective
      rw [map_sum]
      ext j
      simp [v, Pi.single_apply, mul_ite]
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using h
  let Q (t : ℝ) := fderiv ℝ G (a, t • b) (0, b)
  have hQ : Continuous Q := ((hG.fderiv_right (m := ∞) (by simp)).continuous.comp
    (continuous_const.prodMk (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hderiv (t : ℝ) : HasDerivAt (fun s : ℝ => G (a, s • b)) (Q t) t := by
    have hl : HasDerivAt (fun s : ℝ => (a, s • b)) (0,b) t := by
      simpa only [id_eq, one_smul] using HasDerivAt.prodMk (hasDerivAt_const t a)
        ((hasDerivAt_id t).smul_const b)
    exact ((hG.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hl
  calc
    G (a,b) - G (a,0) = ∫ t in (0 : ℝ)..1, Q t := by
      simpa using
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
          (hQ.intervalIntegrable (0 : ℝ) 1)).symm
    _ = ∫ t in (0 : ℝ)..1, ∑ i, coordinates k b i * integrand i ((a,b),t) := by
      apply intervalIntegral.integral_congr
      intro t _
      change fderiv ℝ G (a,t • b) (0,b) = _
      rw [hb, map_sum]
      simp only [integrand, map_smul, smul_eq_mul]
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul]
      · intro i _
        exact (continuous_const.mul ((hi i).continuous.comp
          (continuous_const.prodMk continuous_id))).intervalIntegrable _ _

/-- Extend a smooth germ to a global smooth function using a cutoff
whose closed support lies in the domain of the germ. -/
private theorem extend_smooth_near {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {U : Set X} {a : X} {f : X → ℝ}
    (hU : IsOpen U) (ha : a ∈ U) (hf : ContDiffOn ℝ ∞ f U) :
    ∃ G : X → ℝ, ContDiff ℝ ∞ G ∧ G =ᶠ[𝓝 a] f := by
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds ha)
  let c : ContDiffBump a := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hsub : tsupport c ⊆ U := by
    rw [c.tsupport_eq]
    exact hrU
  refine ⟨fun x => c x * f x, contDiff_iff_contDiffAt.mpr fun x => ?_, ?_⟩
  · by_cases hx : x ∈ U
    · exact c.contDiff.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hx))
    · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [(isClosed_tsupport (f := (c : X → ℝ))).isOpen_compl.mem_nhds (show x ∉ tsupport c from
        fun h => hx (hsub h))] with y hy
      have hcy : c y = 0 := notMem_support.mp (fun h => hy (subset_tsupport c h))
      simp [hcy]
  · filter_upwards [c.eventuallyEq_one] with x hx
    change c x = 1 at hx
    simp [hx]

/-- Use independent local equations as the normal coordinates. -/
private theorem local_division {n : ℕ} {L : Set (Point n)} {F : Euclidean n → ℝ}
    {z : Euclidean n} (hz : coordinates n z ∈ L) (hL : isAlgebraic L)
    (hreg : isNonsingular L) (hF : ContDiff ℝ ∞ F)
    (hvan : ∀ w, coordinates n w ∈ L → F w = 0) :
    ∃ (k : ℕ) (q : Fin k → vanishingIdeal L) (U : Set (Euclidean n))
      (H : Fin k → Euclidean n → ℝ), IsOpen U ∧ z ∈ U ∧
      (∀ i, ContDiff ℝ ∞ (H i)) ∧
      ∀ w ∈ U, F w = ∑ i, eval (coordinates n w) (q i).val * H i w := by
  classical
  let x : L := ⟨coordinates n z, hz⟩
  have hxz : (coordinates n).symm x.val = z := (coordinates n).symm_apply_apply z
  obtain ⟨q, hq, hli⟩ := independentLocalEquations (vanishingIdeal L) x.val
    (subset_zariskiClosure x.property) ((regularRealLocusCriterion x).mpr (hreg x))
  let k := jacobianRank (vanishingIdeal L) x.val
  let p : Fin k → Poly n := fun i => (q i).val
  obtain ⟨U, hU, hzU, hzero⟩ := eq_zero_near_of_local_generators hL x q hq
  rw [hxz] at hzU
  let D := polynomialDerivative p z
  obtain ⟨s, hs⟩ := exists_normal_split D
    (polynomialDerivative_surjective p z hli)
  let g (w : Euclidean n) := ((s w).1, polynomialMap p w)
  have hg : ∀ w, AnalyticAt ℝ g w := fun w =>
    ((ContinuousLinearMap.fst ℝ (Euclidean (n - k)) (Euclidean k)).analyticAt (s w) |>.comp
      (s.toContinuousLinearMap.analyticAt w)).prod (polynomialMap_analytic p w)
  have hg' : HasFDerivAt g s.toContinuousLinearMap z := by
    have h := ((ContinuousLinearMap.fst ℝ _ _).hasFDerivAt.comp z
      s.toContinuousLinearMap.hasFDerivAt).prodMk (polynomialMap_hasFDerivAt p z)
    have hlin : s.toContinuousLinearMap =
        ((ContinuousLinearMap.fst ℝ _ _).comp s.toContinuousLinearMap).prod D := by
      apply ContinuousLinearMap.ext
      intro w
      change s w = ((s w).1, D w)
      refine Prod.ext rfl ?_
      simpa only [ContinuousLinearEquiv.symm_apply_apply, Prod.mk.eta] using
        (hs (s w).1 (s w).2).symm
    rw [hlin]
    exact h
  obtain ⟨e, he, hzs, hzt, heU, _, heinv⟩ :=
    JointGeometry.analyticInverse hU hzU (fun w _ => hg w) hg'
  let a := (s z).1
  have hgz : g z = (a, 0) := Prod.ext rfl ((hzero z hzU).mp hz)
  have ha : (a, (0 : Euclidean k)) ∈ e.target := hgz ▸ hzt
  let f := F ∘ e.symm
  have hf : ContDiffOn ℝ ∞ f e.target :=
    hF.comp_contDiffOn (fun w hw => (heinv w hw).contDiffAt.contDiffWithinAt)
  obtain ⟨G, hG, hGf⟩ := extend_smooth_near e.open_target ha hf
  have hset : {u | G u = f u} ∩ e.target ∈ 𝓝 (a, (0 : Euclidean k)) :=
    inter_mem hGf (e.open_target.mem_nhds ha)
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.mp hset
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨t, ht, htW⟩ := Metric.mem_nhds_iff.mp hW
  let B := Metric.ball a r ×ˢ Metric.ball (0 : Euclidean k) t
  have hB : B ⊆ {u | G u = f u} ∩ e.target :=
    (prod_mono hrV htW).trans hVW
  have hBB : ∀ u ∈ B, (u.1, (0 : Euclidean k)) ∈ B :=
    fun u hu => ⟨hu.1, Metric.mem_ball_self ht⟩
  obtain ⟨H, hH, hdiff⟩ := normal_coordinate_difference hG
  refine ⟨k, q, e.source ∩ g ⁻¹' B, fun i => H i ∘ g,
    e.open_source.inter ((Metric.isOpen_ball.prod Metric.isOpen_ball).preimage
      (continuous_iff_continuousAt.mpr fun w => (hg w).continuousAt)),
    ⟨hzs, by rw [mem_preimage, hgz]; exact ⟨Metric.mem_ball_self hr, Metric.mem_ball_self ht⟩⟩,
    fun i => (hH i).comp (contDiff_iff_contDiffAt.mpr fun w => (hg w).contDiffAt), ?_⟩
  intro w hw
  have hwB : g w ∈ B := hw.2
  have hw0B := hBB (g w) hwB
  have hw0t := (hB hw0B).2
  have hinv : e.symm (g w) = w := by
    rw [← he]
    exact e.left_inv hw.1
  have hy : e.symm ((g w).1, 0) ∈ e.source := e.map_target hw0t
  have hyzero : polynomialMap p (e.symm ((g w).1, 0)) = 0 := by
    have h := e.right_inv hw0t
    rw [he] at h
    exact congrArg Prod.snd h
  have hFzero : f ((g w).1, 0) = 0 :=
    hvan _ ((hzero _ (heU hy)).mpr hyzero)
  have hcoord (i : Fin k) : coordinates k (g w).2 i = eval (coordinates n w) (q i).val := by
    change coordinates k (polynomialMap p w) i = _
    simp [polynomialMap, p]
  have hGw : G (g w) = F w := ((hB hwB).1 : G (g w) = f (g w)).trans (congrArg F hinv)
  have hGzero : G ((g w).1, 0) = 0 := ((hB hw0B).1 :
    G ((g w).1, 0) = f ((g w).1, 0)).trans hFzero
  simpa only [hGw, hGzero, sub_zero, Prod.mk.eta, hcoord, Function.comp_apply]
    using hdiff (g w).1 (g w).2


private theorem local_generator_division {n m : ℕ} {L : Set (Point n)} {p : Fin m → Poly n}
    (hp : Ideal.span (range p) = vanishingIdeal L) (hL : isAlgebraic L) (hreg : isNonsingular L)
    {F : Euclidean n → ℝ} (hF : ContDiff ℝ ∞ F)
    (hvan : ∀ w, coordinates n w ∈ L → F w = 0) (z : Euclidean n) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ ∃ H : Euclidean n → Fin m → ℝ,
      ContDiffOn ℝ ∞ H U ∧ ∀ w ∈ U, F w = ∑ i, eval (coordinates n w) (p i) * H w i := by
  classical
  by_cases hz : coordinates n z ∈ L
  · obtain ⟨k, q, U, H, hU, hzU, hH, hsum⟩ := local_division hz hL hreg hF hvan
    have hq (j : Fin k) : ∃ c : Fin m → Poly n, ∑ i, c i * p i = (q j).val :=
      Ideal.mem_span_range_iff_exists_fun.mp (hp.symm ▸ (q j).property)
    choose c hc using hq
    refine ⟨U, hU, hzU, fun w i => ∑ j, eval (coordinates n w) (c j i) * H j w,
      (contDiff_pi.mpr fun i => ContDiff.sum fun j _ =>
        (smooth_eval (c j i)).mul (hH j)).contDiffOn, ?_⟩
    intro w hw
    have hc' (j : Fin k) :
        eval (coordinates n w) (q j).val =
          ∑ i, eval (coordinates n w) (p i) * eval (coordinates n w) (c j i) := by
      rw [← hc j, map_sum]
      simp only [map_mul, mul_comm]
    calc
      F w = ∑ j, eval (coordinates n w) (q j).val * H j w := hsum w hw
      _ = _ := by
        simp_rw [hc', Finset.sum_mul, Finset.mul_sum, mul_assoc]
        exact Finset.sum_comm
  · have hall : ¬ ∀ i, eval (coordinates n z) (p i) = 0 := by
      intro h
      apply hz
      rw [← zariskiClosure_eq hL]
      intro q hq
      have hk : Ideal.span (range p) ≤ RingHom.ker (eval (coordinates n z)) :=
        Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact h i)
      exact hk (hp.symm ▸ hq)
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    let U := {w | eval (coordinates n w) (p i) ≠ 0}
    have hU : IsOpen U := isOpen_ne.preimage (smooth_eval (p i)).continuous
    let H (w : Euclidean n) (j : Fin m) :=
      if j = i then F w / eval (coordinates n w) (p i) else 0
    refine ⟨U, hU, hi, H, contDiffOn_pi.mpr fun j => ?_, ?_⟩
    · by_cases hj : j = i
      · simpa [H, hj] using hF.contDiffOn.fun_div (smooth_eval (p i)).contDiffOn
          (fun w (hw : w ∈ U) => hw)
      · simpa [H, hj] using (contDiffOn_const (c := (0 : ℝ)) (s := U) (𝕜 := ℝ) (n := ∞))
    · intro w hw
      simp [H, mul_div_cancel₀, mul_comm, show eval (coordinates n w) (p i) ≠ 0 from hw]

theorem smoothIdealDivision : Specs.JointGeometry.SmoothIdeal.SmoothIdealDivision := by
  classical
  intro n m L p F _ hL hreg hp hF hvan
  let A (w : Euclidean n) : (Fin m → ℝ) →ₗ[ℝ] ℝ :=
    ∑ i, eval (coordinates n w) (p i) • LinearMap.proj i
  have hA (w : Euclidean n) (u : Fin m → ℝ) :
      A w u = ∑ i, eval (coordinates n w) (p i) * u i := by
    simp [A, smul_eq_mul]
  let S (w : Euclidean n) := (A w) ⁻¹' {F w}
  have hS (w : Euclidean n) : Convex ℝ (S w) := (convex_singleton (F w)).linear_preimage (A w)
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ, Euclidean n)) (n := (⊤ : ℕ∞)) hS (fun z => by
      obtain ⟨U, hU, hz, H, hH, heq⟩ := local_generator_division hp hL hreg hF hvan z
      refine ⟨U, hU.mem_nhds hz, H, contMDiffOn_iff_contDiffOn.mpr hH, fun w hw => ?_⟩
      change A w (H w) = F w
      rw [hA, ← heq w hw])
  have hg' : ContDiff ℝ ∞ (g : Euclidean n → Fin m → ℝ) :=
    contMDiff_iff_contDiff.mp g.contMDiff
  have hsum (w : Euclidean n) : F w = ∑ i, eval (coordinates n w) (p i) * g w i := by
    have hw : A w (g w) = F w := hg w
    rw [hA] at hw
    exact hw.symm
  by_cases hc : HasCompactSupport F
  · obtain ⟨r, hr⟩ := hc.isBounded.subset_ball (0 : Euclidean n)
    obtain ⟨χ, hχ, _, hχsupport, hχone⟩ := exists_contDiff_support_eq_eq_one_iff
      (n := (⊤ : ℕ∞)) Metric.isOpen_ball (isClosed_tsupport F) hr
    refine ⟨fun i w => χ w * g w i, fun i => hχ.mul (contDiff_pi.mp hg' i), ?_, ?_⟩
    · intro w
      have h : F w = χ w * F w := by
        by_cases hw : w ∈ tsupport F
        · rw [(hχone w).mp hw, one_mul]
        · rw [notMem_support.mp (fun h => hw (subset_tsupport F h)), mul_zero]
      calc
        F w = χ w * F w := h
        _ = χ w * ∑ i, eval (coordinates n w) (p i) * g w i := congrArg (χ w * ·) (hsum w)
        _ = _ := by simp_rw [Finset.mul_sum, ← mul_assoc, mul_comm (χ w)]
    · intro _ i
      apply (isCompact_closedBall (0 : Euclidean n) r).of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ Metric.isClosed_closedBall
      intro w hw
      apply Metric.ball_subset_closedBall
      rw [← hχsupport]
      exact mem_support.mpr (fun h => (mem_support.mp hw) (by simp [h]))
  · exact ⟨fun i w => g w i, contDiff_pi.mp hg', hsum, fun h => (hc h).elim⟩

end

end JointGeometry.SmoothIdeal
