import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.DiskLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DiskMinimization
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Analysis.Complex.Harmonic.Analytic

noncomputable section
open MeasureTheory Filter Topology InnerProductSpace
open scoped ENNReal ContDiff Real RealInnerProductSpace ComplexConjugate
namespace IndexGeometry.GEO12.DiskLimit
open Plateau DiskMinimization
open private vector_comparison approx_integral approx_regular approx_limit
  density approx mollifier scale width width_pos exhaust exhaust_lt coord_cutoff partial_ae
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DiskMinimization
variable {m : ℕ}

/-! ### Compactness on the boundary and comparison with the limiting Poisson disk -/

lemma closed_trace (Γ : JordanCurve m) (U : ℕ → Disk m) (f : Circle → Target m)
    (ha : ∀ n, admissible Γ (U n))
    (ht : TendstoUniformly (fun n => boundary (U n)) f atTop) : admissibleTrace Γ f := by
  have h (n : ℕ) : ∃ g : Circle ≃ₜ Circle, oriented g ∧
      ∀ x, dist (boundary (U n) x) (Γ.γ (g x)) < width n := by
    obtain ⟨v,hv,tv⟩ := (traceApproximation Γ (boundary (U n))).mp (ha n)
    obtain ⟨j,hj⟩ := (Metric.tendstoUniformly_iff.mp tv _ (width_pos n)).exists
    exact ⟨v j,hv j,hj⟩
  choose g hg eg using h
  refine (traceApproximation Γ f).mpr ⟨g,hg,Metric.tendstoUniformly_iff.mpr ?_⟩
  intro ε he
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [hw.eventually (gt_mem_nhds (half_pos he)),
    Metric.tendstoUniformly_iff.mp ht _ (half_pos he)] with n hn hn' x
  exact (dist_triangle _ (boundary (U n) x) _).trans_lt
    (by linarith [hn' x, eg n x])

lemma trace_limit (Γ : JordanCurve m) (a : Fin 3 → Circle) (ha : cyclic a)
    (B : ℝ) (U : ℕ → Disk m) (hm : ∀ n, marked Γ a a (U n))
    (he : ∀ n, energy (U n) ≤ ENNReal.ofReal B) :
    ∃ (f : Circle → Target m) (s : ℕ → ℕ), Continuous f ∧ StrictMono s ∧
      TendstoUniformly (fun n => boundary (U (s n))) f atTop := by
  let F : ℕ → BoundedContinuousFunction Circle (Target m) := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨boundary (U n), (U n).continuous.comp_continuous continuous_subtype_val
      (fun x => Metric.sphere_subset_closedBall x.property)⟩
  obtain ⟨C,hC⟩ := admissible_bound Γ
  have h : IsCompact (closure (Set.range F)) := by
    apply BoundedContinuousFunction.arzela_ascoli _ (isCompact_closedBall 0 C)
    · rintro _ x ⟨n,rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hC _ (hm n).1 x
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hd,hδ⟩ := traceEquicontinuity Γ a a ha ha B ε hε
    refine ⟨δ,hd,?_⟩
    rintro y hy ⟨_,n,rfl⟩
    exact hδ _ (hm n) (he n) x y (by rwa [dist_comm])
  obtain ⟨f,_,s,hs,ht⟩ := h.tendsto_subseq (x := F) (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨f,s,f.continuous,hs,BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht⟩

lemma cutoff_limit {f : Circle → Target m} {u : ℂ → Target m} (hu : extensionOf f u)
    (U : ℕ → Disk m) (ht : TendstoUniformly (fun n => boundary (U n)) f atTop)
    {E : ℝ≥0∞} (he : Tendsto (fun n => energy (U n)) atTop (𝓝 E)) (hf : E ≠ ⊤)
    (χ : ContDiffBump (0:ℂ)) (hχ : χ.rOut < 1) :
    (∫ z in interiorDisk, χ z * density u z) ≤ (2 * E).toReal := by
  obtain ⟨C,hC⟩ := vector_comparison hχ hu.1 hu.2.1
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n => (2 * E).toReal + 4 * width n * C) atTop
      (𝓝 (2 * E).toReal) := by
    simpa using (tendsto_const_nhds (x := (2 * E).toReal)).add ((hw.const_mul 4).mul_const C)
  apply ge_of_tendsto hl
  refine Eventually.of_forall fun n => ?_
  let b : ContDiffBump (0:ℝ) := ⟨width n/2, width n, half_pos (width_pos n),
    half_lt_self (width_pos n)⟩
  have hlim : Tendsto (fun j => (2 * energy (U j)).toReal) atTop (𝓝 (2 * E).toReal) :=
    (ENNReal.tendsto_toReal (ENNReal.mul_ne_top (by simp) hf)).comp
      (ENNReal.Tendsto.const_mul he (.inr (by simp)))
  apply ge_of_tendsto (hlim.add_const (4 * width n * C))
  filter_upwards [Metric.tendstoUniformly_iff.mp ht _ (half_pos b.rIn_pos)] with j hj
  obtain ⟨k,hk⟩ := (Metric.tendstoUniformlyOn_iff.mp (approx_limit (U j)) _
    (half_pos b.rIn_pos)).exists
  refine (hC b (approx (U j) (mollifier k) (scale k)) ((approx_regular _ _ _).of_le (by simp))
    ?_).trans (add_le_add_left (approx_integral (U j) k) _)
  intro x
  rw [hu.2.2.1]
  exact (dist_triangle _ (boundary (U j) x) _).trans_lt
    ((add_lt_add (hj x) (hk x (Metric.sphere_subset_closedBall x.property))).trans_eq
      (add_halves _))

lemma energy_limit {f : Circle → Target m} {u : ℂ → Target m} (hu : extensionOf f u)
    (U : ℕ → Disk m) (ht : TendstoUniformly (fun n => boundary (U n)) f atTop)
    {E : ℝ≥0∞} (he : Tendsto (fun n => energy (U n)) atTop (𝓝 E)) (hf : E ≠ ⊤) :
    classicalEnergy u ≤ E := by
  let G := fun (n : ℕ) z => ENNReal.ofReal (exhaust n z * density u z / 2)
  have hi (n) := ((coord_cutoff hu.2.1 (exhaust_lt n)).1).div_const 2
  have hg (n) : AEMeasurable (G n) (volume.restrict interiorDisk) :=
    (hi n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hb (n) : (∫⁻ z in interiorDisk, G n z) ≤ E := by
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun z =>
      div_nonneg (mul_nonneg (exhaust n).nonneg (by unfold density; positivity)) (by norm_num)),
      ENNReal.ofReal_le_iff_le_toReal hf, integral_div]
    have h := cutoff_limit hu U ht he hf _ (exhaust_lt n)
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
    linarith
  refine le_trans ?_ ((lintegral_liminf_le' (u := atTop) hg).trans
    (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
  have hw : Tendsto width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs : Tendsto scale atTop (𝓝 1) := by
    unfold scale
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (hw.div_const 2)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [hs.eventually (lt_mem_nhds (Metric.mem_ball.mp hz))] with n hn
  simp only [G, (exhaust n).one_of_mem_closedBall (x := z) (Metric.mem_closedBall.mpr hn.le),
    one_mul, density, le_refl]

theorem attainment : Specs.IndexGeometry.GEO12.DiskLimit.attainment := by
  intro m Γ
  let t : Fin 3 → ℝ := ![0,π / 2,π]
  let a := fun i => Circle.exp (t i)
  have ha : cyclic a := by
    refine ⟨t,?_,?_,fun _ => rfl⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;> norm_num [t] at * <;> linarith [Real.pi_pos]
    · simp [t]; linarith [Real.pi_pos]
  obtain ⟨U,B,_,hU,hE⟩ := minimizingSequence Γ a a ha ha
  obtain ⟨f,s,cf,hs,ht⟩ := trace_limit Γ a ha B U (fun n => (hU n).1)
    (fun n => (hU n).2.2.1)
  have hf := closed_trace Γ (U ∘ s) f (fun n => (hU (s n)).1.1) ht
  obtain ⟨u,hu,_⟩ := poissonExtension f cf
  let E := ⨅ W : Disk m, ⨅ _ : admissible Γ W, energy W
  have hle (W : Disk m) (hw : admissible Γ W) : E ≤ energy W :=
    iInf₂_le W hw
  have hfin : E < ⊤ := (hle _ (hU 0).1.1).trans_lt (lt_top_iff_ne_top.mpr (energy_finite _))
  have bound := energy_limit hu (U ∘ s) ht (hE.comp hs.tendsto_atTop) hfin.ne
  obtain ⟨V,hV,eV⟩ := disk_of_finite_energy hu.1 hu.2.1.1 (bound.trans_lt hfin)
  refine ⟨V,?_,by rw [hV]; exact hu.2.1,fun W hw => eV.le.trans (bound.trans (hle W hw))⟩
  have eq : boundary V = f := by
    funext x
    unfold boundary
    rw [hV,hu.2.2.1]
  change admissibleTrace Γ (boundary V)
  rwa [eq]

/-! ### Holomorphicity and integrability in Euclidean coordinates -/

lemma holomorphic (U : Disk m) (hu : harmonicInterior U.u) :
    DifferentiableOn ℂ (diskHopf U) interiorDisk := by
  let v (i : Fin m) := EuclideanSpace.proj i ∘ U.u
  let w (i : Fin m) (z : ℂ) := (fderiv ℝ (v i) z 1 : ℂ) -
    Complex.I * fderiv ℝ (v i) z Complex.I
  have hw (i) : DifferentiableOn ℂ (w i) interiorDisk :=
    fun z hz => (HarmonicAt.differentiableAt_complex_partial (hu.2.comp_CLM (EuclideanSpace.proj i) z hz)).differentiableWithinAt
  apply (show DifferentiableOn ℂ (fun z => ∑ i, w i z ^ 2 / 4) interiorDisk from
    DifferentiableOn.fun_sum fun i _ => ((hw i).pow 2).div_const _).congr
  intro z hz
  have du := (hu.1.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have e (i : Fin m) (a : ℂ) : fderiv ℝ (v i) z a = fderiv ℝ U.u z a i := by
    unfold v
    rw [((EuclideanSpace.proj i).hasFDerivAt.comp z du.hasFDerivAt).fderiv]
    rfl
  simp only [diskHopf, EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,PiLp.inner_apply]
  apply Complex.ext <;>
    simp [w,e,
      sq, ← Finset.sum_sub_distrib, Finset.sum_div,
      ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

lemma hopf_integrable (U : Disk m) (hu : harmonicInterior U.u) :
    IntegrableOn (diskHopf U) interiorDisk := by
  have ix := (memLp_two_iff_integrable_sq_norm U.partialX.1.aestronglyMeasurable).mp U.partialX.1
  have iy := (memLp_two_iff_integrable_sq_norm U.partialY.1.aestronglyMeasurable).mp U.partialY.1
  refine (ix.add iy).mono' ((holomorphic U hu).continuousOn.aestronglyMeasurable
    Metric.isOpen_ball.measurableSet) ?_
  filter_upwards [partial_ae hu.1 U.partialX, partial_ae hu.1 U.partialY] with z hx hy
  simp only [Pi.add_apply,hx,hy]
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [diskHopf,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4),
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  generalize fderiv ℝ U.u z 1 = X
  generalize fderiv ℝ U.u z Complex.I = Y
  have h := abs_real_inner_le_norm X Y
  rcases le_total (‖X‖^2) (‖Y‖^2) with h'|h'
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    nlinarith [sq_nonneg (‖X‖ - ‖Y‖)]

/-! ### Tangent polynomial tests and uniqueness from moments -/

def test (k : ℕ) (a z : ℂ) := a * z ^ (k+3) - conj a * conj z ^ (k+1)

lemma tangent_test (k : ℕ) (a : ℂ) : tangentField (test k a) := by
  constructor
  · change ContDiffOn ℝ ∞ (fun z : ℂ =>
      a * z ^ (k+3) - conj a * Complex.conjCLE z ^ (k+1)) _
    fun_prop
  intro z
  have h : (z : ℂ) * conj (z : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  have e : test k a z * conj (z : ℂ) =
      a * (z : ℂ) ^ (k+2) - conj (a * (z : ℂ) ^ (k+2)) := by
    unfold test
    rw [sub_mul, pow_succ _ (k+2), mul_assoc, mul_assoc, h, mul_one, map_mul, map_pow,
      pow_succ _ (k+1), mul_assoc, pow_succ _ (k+1)]
  rw [e,Complex.sub_re,Complex.conj_re,sub_self]

lemma dbar_test (k : ℕ) (a z : ℂ) :
    dbarField (test k a) z = (-(conj a * ((k:ℂ)+1))) * conj z ^ k := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) z).pow (k+3)).const_mul a).sub
    (((Complex.conjCLE.hasFDerivAt (x := z)).pow (k+1)).const_mul (conj a))
  unfold dbarField test
  erw [h.fderiv]
  simp [nsmul_eq_mul]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma moments_of_stationary (q : ℂ → ℂ)
    (h : ∀ k a, (∫ z in interiorDisk, q z * dbarField (test k a) z).re = 0)
    (k : ℕ) : (∫ z in interiorDisk, q z * conj z ^ k) = 0 := by
  let M := ∫ z in interiorDisk, q z * conj z ^ k
  have e (a : ℂ) : (-(conj a * ((k:ℂ)+1)) * M).re = 0 := by
    have hh := h k a
    simp_rw [dbar_test, mul_left_comm (q _) (-(conj a * ((k:ℂ)+1))), integral_const_mul] at hh
    exact hh
  have hp : (k:ℝ)+1 ≠ 0 := by positivity
  change M = 0
  apply Complex.ext
  · have hh := e 1
    simp at hh
    exact hh.resolve_left (by linarith [Nat.cast_nonneg (α := ℝ) k])
  · have hh := e Complex.I
    simp [hp] at hh
    exact hh


lemma polar_zero (F : ℂ → ℂ) (h : ∀ r : ℝ, 0 < r → r < 1 →
    Real.circleAverage F 0 r = 0) : (∫ z in interiorDisk, F z) = 0 := by
  let G := interiorDisk.indicator F
  let H := fun p : ℝ × ℝ => p.1 • G (Complex.polarCoord.symm p)
  rw [← integral_indicator Metric.isOpen_ball.measurableSet, ← Complex.integral_comp_polarCoord_symm]
  change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-π) π, H p) = 0
  rw [Measure.volume_eq_prod]
  by_cases hi : IntegrableOn H (Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-π) π) (volume.prod volume)
  · rw [setIntegral_prod _ hi]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro r hr
    have hr' : 0 < r := hr
    have hg : Real.circleAverage G 0 r = 0 := by
      by_cases h1 : r < 1
      · refine Eq.trans ?_ (h r hr' h1)
        apply Real.circleAverage_congr_sphere
        intro z hz
        exact Set.indicator_of_mem (Metric.mem_ball.mpr
          ((Metric.mem_sphere.mp hz).trans_lt (by rwa [abs_of_pos hr']))) F
      · refine Eq.trans ?_ (Real.circleAverage_const (0:ℂ) 0 r)
        apply Real.circleAverage_congr_sphere
        intro z hz
        apply Set.indicator_of_notMem
        simpa [Metric.mem_ball, interiorDisk, Metric.mem_sphere.mp hz, abs_of_pos hr'] using h1
    rw [Real.circleAverage_eq_integral_add (-π),
      intervalIntegral.integral_comp_add_right (fun t => G (circleMap 0 r t)), zero_add,
      show 2*π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ← restrict_Ioo_eq_restrict_Ioc] at hg
    have hh := (smul_eq_zero.mp hg).resolve_left (by positivity)
    have eq (t : ℝ) : Complex.polarCoord.symm (r,t) = circleMap 0 r t := by
      simp [circleMap,Complex.exp_mul_I]
    simp only [H,eq,integral_smul,hh,smul_zero]
  exact integral_undef hi

lemma factor_disk (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q interiorDisk)
    (hn : ¬ Set.EqOn q 0 interiorDisk) :
    ∃ (k : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g interiorDisk ∧ g 0 ≠ 0 ∧
      ∀ z ∈ interiorDisk, q z = z ^ k * g z := by
  have ha := hq.analyticOnNhd Metric.isOpen_ball
  have h0 : (0:ℂ) ∈ interiorDisk := Metric.mem_ball_self zero_lt_one
  obtain ⟨k,v,hv,hv0,ev⟩ := (ha 0 h0).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (fun he => hn (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball _ _).isPreconnected h0 he))
  simp only [sub_zero,smul_eq_mul] at ev
  let g := fun z : ℂ => if z = 0 then v z else q z / z^k
  refine ⟨k,g,?_,by simpa [g] using hv0,?_⟩
  · intro z hz
    by_cases ez : z = 0
    · subst z
      apply DifferentiableAt.differentiableWithinAt
      apply hv.differentiableAt.congr_of_eventuallyEq
      filter_upwards [ev] with x hx
      by_cases ex : x = 0
      · simp [g,ex]
      simp [g,ex,hx,mul_div_cancel_left₀ _ (pow_ne_zero k ex)]
    apply DifferentiableAt.differentiableWithinAt
    apply ((ha z hz).differentiableAt.div ((differentiableAt_id (𝕜 := ℂ) (x := z)).pow k)
      (pow_ne_zero k ez)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds ez] with x hx
    simp [g,hx]
  intro z _
  by_cases ez : z = 0
  · subst z
    simpa [g] using ev.self_of_nhds
  simp [g,ez,mul_div_cancel₀ _ (pow_ne_zero k ez)]

lemma moment_unique (q : ℂ → ℂ) (hq : DifferentiableOn ℂ q interiorDisk)
    (hi : IntegrableOn q interiorDisk)
    (hm : ∀ k : ℕ, (∫ z in interiorDisk, q z * conj z ^ k) = 0) :
    Set.EqOn q 0 interiorDisk := by
  by_contra hn
  obtain ⟨k,g,hg,h0,eg⟩ := factor_disk q hq hn
  let w := fun z : ℂ => (‖z‖^2)^k
  have iw : IntegrableOn w interiorDisk :=
    ((show Continuous w by unfold w; fun_prop).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have nz : (∫ z in interiorDisk, w z) ≠ 0 := by
    intro h
    have ha := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun z => show 0 ≤ w z by unfold w; positivity) iw).mp h
    have : NeZero (volume.restrict interiorDisk) :=
      ⟨by intro hzero
          have e := Measure.restrict_apply_univ (μ := (volume : Measure ℂ)) (s := interiorDisk)
          rw [hzero,Measure.coe_zero,Pi.zero_apply] at e
          exact (Metric.measure_ball_pos volume (0:ℂ) zero_lt_one).ne e⟩
    have hx : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
    obtain ⟨z,hz,hz'⟩ := (ha.and (ae_restrict_of_ae hx)).exists
    exact (pow_ne_zero k (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz'))) hz
  have iq : IntegrableOn (fun z => q z * conj z ^ k) interiorDisk := by
    apply Integrable.mul_bdd (c := 1) hi (by fun_prop)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    simp only [norm_pow,Complex.norm_conj]
    exact pow_le_one₀ (norm_nonneg _) (by simpa [Metric.mem_ball,interiorDisk] using
      (Metric.mem_ball.mp hz).le)
  let F := fun z => q z * conj z ^ k - (w z : ℂ) * g 0
  have hf : (∫ z in interiorDisk, F z) = 0 := by
    apply polar_zero
    intro r hr hr1
    have dh : DiffContOnCl ℂ (fun z => g z - g 0) (Metric.ball 0 |r|) := by
      apply DifferentiableOn.diffContOnCl
      apply (hg.sub_const (g 0)).mono
      exact Metric.closure_ball_subset_closedBall.trans
        (Metric.closedBall_subset_ball (by rwa [abs_of_pos hr]))
    refine (Real.circleAverage_congr_sphere (f₂ := fun z =>
        ((r:ℂ)^2)^k • (g z - g 0)) ?_).trans ?_
    · intro z hz
      have ez : ‖z‖ = r := by simpa [Metric.mem_sphere,abs_of_pos hr] using hz
      have hz' : z ∈ interiorDisk := by simpa [interiorDisk,Metric.mem_ball,ez] using hr1
      have hzz : z^k * conj z ^ k = ((r:ℂ)^2)^k := by
        rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,ez,Complex.ofReal_pow]
      simp only [F,eg z hz',w,ez, Complex.ofReal_pow,smul_eq_mul]
      rw [mul_right_comm _ (g z), hzz,mul_sub]
    rw [Real.circleAverage_fun_smul,dh.circleAverage,sub_self,smul_zero]
  unfold F at hf
  erw [integral_sub iq (iw.ofReal.mul_const (g 0)), hm, integral_mul_const,
    integral_complex_ofReal, zero_sub,neg_eq_zero,mul_eq_zero] at hf
  exact nz (Complex.ofReal_eq_zero.mp (hf.resolve_right h0))

lemma conformal_of_moments (h : Specs.IndexGeometry.GEO12.DiskLimit.hopfMoments) :
    Specs.IndexGeometry.GEO12.DiskLimit.conformality := by
  intro m Γ U hu
  obtain ⟨hd,hi,hm⟩ := h Γ U hu
  filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet,
    partial_ae hu.2.1.1 U.partialX, partial_ae hu.2.1.1 U.partialY] with z hz hx hy
  have he := moment_unique _ hd hi hm hz
  have hr := congrArg Complex.re he
  have hi' := congrArg Complex.im he
  simp only [diskHopf,Pi.zero_apply,Complex.zero_re,Complex.zero_im,← hx,← hy] at hr hi'
  exact ⟨by nlinarith [norm_nonneg (U.dx z),norm_nonneg (U.dy z)],by linarith⟩

lemma moments_of_tests (ht : ∀ {m} (Γ : JordanCurve m) (U : Disk m), minimizing Γ U →
    ∀ (k : ℕ) (a : ℂ), (∫ z in interiorDisk, diskHopf U z * dbarField (test k a) z).re = 0) :
    Specs.IndexGeometry.GEO12.DiskLimit.hopfMoments := by
  intro m Γ U hu
  refine ⟨holomorphic U hu.2.1,hopf_integrable U hu.2.1,?_⟩
  intro k
  exact moments_of_stationary _ (ht Γ U hu) k

lemma stationary_of_moments (h : Specs.IndexGeometry.GEO12.DiskLimit.hopfMoments) :
    Specs.IndexGeometry.GEO12.DiskLimit.stationarity := by
  intro m Γ U hu V _
  obtain ⟨hd,hi,hm⟩ := h Γ U hu
  rw [setIntegral_eq_zero_of_forall_eq_zero fun z hz =>
    mul_eq_zero_of_left (moment_unique _ hd hi hm hz) _]
  rfl

open private denom_ne denom_slit mob numerator denominator mob_closed mob_open mob_boundary lift_mono
  from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.DiskMinimization

/-! ### Variations of the domain

Use the inverse of the deformation below as the change of variables in the competitor.
The parameter of the Möbius map depends on the point, so injectivity and regularity
of the inverse will be proved separately. -/

def perturb (k : ℕ) (a : ℂ) (t : ℝ) (z : ℂ) := -(t:ℂ) * conj a * conj z ^ (k+1)
def deform (k : ℕ) (a : ℂ) (t : ℝ) (z : ℂ) := mob 1 (perturb k a t z) z

def speed (k : ℕ) (a : ℂ) (t : ℝ) (z : ℂ) :=
  test k a z / (1 - (t:ℂ) * a * z^(k+2))

abbrev EndC := ℂ →L[ℝ] ℂ
def jac (L : EndC) := (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im

lemma jac_det (L : EndC) : L.det = jac L := by
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix Complex.basisOneI,Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,Complex.coe_basisOneI_repr,Complex.coe_basisOneI,jac]

def step (t : ℝ) (D : EndC) := ContinuousLinearMap.id ℝ ℂ + t • D

structure Good (f : ℂ → ℂ) : Prop where
  smooth : ∀ z ∈ closedDisk, ContDiffAt ℝ ∞ f z
  small : ∀ z ∈ closedDisk, ‖fderiv ℝ f z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/2
  inv : ∀ z ∈ closedDisk, (fderiv ℝ f z).IsInvertible
  pos : ∀ z ∈ closedDisk, 0 < jac (fderiv ℝ f z)

lemma Good.inj {f} (h : Good f) : Set.InjOn f closedDisk := by
  have hd (z) (hz : z ∈ closedDisk) := (h.smooth z hz).differentiableAt (by simp)
  intro x hx y hy e
  have hb : ∀ z ∈ closedDisk, ‖fderiv ℝ (fun w => f w - w) z‖ ≤ 1/2 := by
    intro z hz
    erw [fderiv_fun_sub (hd z hz) differentiableAt_id, fderiv_id]
    exact h.small z hz
  have hh := (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (hd z hz).sub differentiableAt_id) hb hx hy
  simp only [Pi.sub_apply,id_eq] at hh
  rw [e,show f y - y - (f y - x) = -(y-x) by abel,norm_neg] at hh
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y-x)] : ‖y-x‖ = 0))).symm

lemma Good.open_image {f} (h : Good f) : IsOpen (f '' interiorDisk) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨L,hL⟩ := h.inv z (Metric.ball_subset_closedBall hz)
  have hs := h.smooth z (Metric.ball_subset_closedBall hz)
  have hd : HasFDerivAt f (L : EndC) z := by
    rw [hL]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  rw [← (hs.hasStrictFDerivAt' hd (by simp)).map_nhds_eq_of_equiv]
  exact image_mem_map (Metric.isOpen_ball.mem_nhds hz)

lemma good_eventually (k : ℕ) (a : ℂ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Good (deform k a t) ∧
      ∀ z ∈ closedDisk, ‖perturb k a t z‖ < ‖(1:ℂ)‖ ∧
        fderiv ℝ (deform k a t) z = step t (fderiv ℝ (speed k a t) z) := by
  let P (t : ℝ) (z : ℂ) := ‖perturb k a t z‖ < ‖(1:ℂ)‖ ∧
    ContDiffAt ℝ ∞ (deform k a t) z ∧
    ‖fderiv ℝ (deform k a t) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/2 ∧
    (fderiv ℝ (deform k a t) z).IsInvertible ∧
    0 < jac (fderiv ℝ (deform k a t) z) ∧
    fderiv ℝ (deform k a t) z = step t (fderiv ℝ (speed k a t) z)
  suffices ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ closedDisk, P t z by
    filter_upwards [this] with t ht
    exact ⟨⟨fun z hz => (ht z hz).2.1,fun z hz => (ht z hz).2.2.1,
      fun z hz => (ht z hz).2.2.2.1,fun z hz => (ht z hz).2.2.2.2.1⟩,
      fun z hz => ⟨(ht z hz).1,(ht z hz).2.2.2.2.2⟩⟩
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro z _
  have cp : Continuous (fun p : ℝ × ℂ => ‖perturb k a p.1 p.2‖) := by
    unfold perturb; fun_prop
  have cd : Continuous (fun p : ℝ × ℂ => 1 - (p.1:ℂ) * a * p.2^(k+2)) := by fun_prop
  have hs : ContDiffAt ℝ ∞ (Function.uncurry (speed k a)) (0,z) := by
    unfold Function.uncurry speed test
    simp only [div_eq_mul_inv, ← Complex.conjCLE_apply, ← Complex.ofRealCLM_apply]
    fun_prop (disch := simp)
  let D := fun p : ℝ × ℂ => step p.1 (fderiv ℝ (speed k a p.1) p.2)
  have hD : ContinuousAt D (0,z) := by
    have h : ContDiffAt ℝ 1 (fun p : ℝ × ℂ => fderiv ℝ (speed k a p.1) p.2) (0,z) := by
      apply ContDiffAt.fderiv (n := ∞) _ (by fun_prop) (by simp)
      exact hs.comp ((0,z),z) (f := fun p : (ℝ × ℂ) × ℂ => (p.1.1,p.2)) (by fun_prop)
    exact continuousAt_const.add (continuousAt_fst.smul h.continuousAt)
  have d0 : D (0,z) = ContinuousLinearMap.id ℝ ℂ := by ext x; simp [D,step]
  have cj : Continuous jac := by unfold jac; fun_prop
  have hinv : (D (0,z)).IsInvertible := by rw [d0]; exact ⟨ContinuousLinearEquiv.refl ℝ ℂ,rfl⟩
  filter_upwards [cp.continuousAt.eventually (gt_mem_nhds (show ‖perturb k a 0 z‖ < ‖(1:ℂ)‖ by simp [perturb])),
    cd.continuousAt.eventually (eventually_ne_nhds (show 1 - ((0:ℝ):ℂ)*a*z^(k+2) ≠ 0 by simp)),
    hD.eventually hinv.eventually_nhds,
    (cj.continuousAt.comp hD).eventually (lt_mem_nhds (show 0 < jac (D (0,z)) by simp [d0,jac])),
    (hD.sub continuousAt_const).norm.eventually (gt_mem_nhds
      (show ‖D (0,z) - ContinuousLinearMap.id ℝ ℂ‖ < 1/2 by simp [d0]))] with p hp hn hi hj hb
  have he : deform k a p.1 =ᶠ[𝓝 p.2] fun w => w + p.1 • speed k a p.1 w := by
    filter_upwards [(show Continuous (fun w : ℂ => 1 - (p.1:ℂ)*a*w^(k+2)) by fun_prop).continuousAt.eventually
      (eventually_ne_nhds hn)] with w hw
    simp only [deform,mob,numerator,denominator,perturb,speed,test,map_mul,map_neg,
      starRingEnd_self_apply, map_pow,Complex.conj_ofReal,map_one, one_mul,Complex.real_smul]
    rw [show -(p.1:ℂ)*a*w^(k+1)*w+1 = 1 - (p.1:ℂ)*a*w^(k+2) by ring]
    field_simp
    ring
  have hsp : ContDiffAt ℝ ∞ (speed k a p.1) p.2 := by
    unfold speed test
    simp only [div_eq_mul_inv, ← Complex.conjCLE_apply]
    fun_prop (disch := exact hn)
  have eq : fderiv ℝ (deform k a p.1) p.2 = D p :=
    he.fderiv_eq.trans ((hasFDerivAt_id p.2).add
      (((hsp.differentiableAt (by simp)).hasFDerivAt).const_smul p.1)).fderiv
  unfold P
  rw [eq]
  exact ⟨hp,(contDiffAt_id.add (hsp.const_smul _)).congr_of_eventuallyEq he,hb.le,hi,hj,rfl⟩

lemma onto_disk {k : ℕ} {a : ℂ} {t : ℝ} (hf : Good (deform k a t))
    (hb : ∀ z ∈ closedDisk, ‖perturb k a t z‖ < ‖(1:ℂ)‖) :
    Set.BijOn (deform k a t) interiorDisk interiorDisk ∧
    Set.BijOn (deform k a t) closedDisk closedDisk := by
  let f := deform k a t
  have cf : ContinuousOn f closedDisk := fun z hz => (hf.smooth z hz).continuousAt.continuousWithinAt
  have hc := ((isCompact_closedBall _ _).image_of_continuousOn cf).isClosed
  have hmap : Set.MapsTo f interiorDisk interiorDisk :=
    fun z hz => mob_open (hb z (Metric.ball_subset_closedBall hz)) hz
  have hsub : interiorDisk ∩ (f '' closedDisk) ⊆ f '' interiorDisk := by
    rintro _ ⟨hy,z,hz,rfl⟩
    refine ⟨z,?_,rfl⟩
    rcases (Metric.mem_closedBall.mp hz).lt_or_eq with h|h
    · exact Metric.mem_ball.mpr h
    let x : Circle := ⟨z,Metric.mem_sphere.mpr h⟩
    obtain ⟨s,hs⟩ := Circle.exp_surjective x
    have he : (Circle.exp s : ℂ) = z := congrArg Subtype.val hs
    have hh := mob_boundary (hb z hz) s
    rw [he] at hh
    change mob 1 (perturb k a t z) z ∈ interiorDisk at hy
    rw [hh] at hy
    simp [interiorDisk,Metric.mem_ball] at hy
  have ho : interiorDisk ⊆ f '' interiorDisk := by
    intro y hy
    by_contra hn
    have hy' : y ∉ f '' closedDisk := fun hh => hn (hsub ⟨hy,hh⟩)
    have h0 : (0:ℂ) ∈ interiorDisk := Metric.mem_ball_self zero_lt_one
    obtain ⟨x,_,⟨z,hz,rfl⟩,hne⟩ := (convex_ball (0:ℂ) 1).isPreconnected
      (f '' interiorDisk) (f '' closedDisk)ᶜ hf.open_image hc.isOpen_compl
      (fun x hx => or_iff_not_imp_right.mpr fun h => hsub ⟨hx, not_not.mp h⟩)
      ⟨f 0,hmap h0,0,h0,rfl⟩ ⟨y,hy,hy'⟩
    exact hne ⟨z,Metric.ball_subset_closedBall hz,rfl⟩
  refine ⟨⟨hmap,hf.inj.mono Metric.ball_subset_closedBall,ho⟩,
    fun z hz => mob_closed (hb z hz) hz,hf.inj,?_⟩
  have hs := closure_minimal (ho.trans (Set.image_mono Metric.ball_subset_closedBall)) hc
  rwa [interiorDisk,closure_ball _ one_ne_zero] at hs

structure InverseDisk (f g : ℂ → ℂ) : Prop where
  left : Set.LeftInvOn g f closedDisk
  right : Set.LeftInvOn f g closedDisk
  closed : Set.MapsTo g closedDisk closedDisk
  inside : Set.MapsTo g interiorDisk interiorDisk
  cont : ContinuousOn g closedDisk

lemma inverse_disk {f} (hf : Good f) (ho : Set.BijOn f interiorDisk interiorDisk)
    (hc : Set.BijOn f closedDisk closedDisk) : ∃ g, InverseDisk f g := by
  let g := Function.invFunOn f closedDisk
  have hl : Set.LeftInvOn g f closedDisk := hc.invOn_invFunOn.1
  have mg : Set.MapsTo g closedDisk closedDisk := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := hc.surjOn hy
    rwa [hl hx]
  refine ⟨g,hl,hc.invOn_invFunOn.2,mg,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := ho.surjOn hy
    rwa [hl (Metric.ball_subset_closedBall hx)]
  let e : closedDisk ≃ closedDisk :=
    ⟨fun z => ⟨f z,hc.mapsTo z.property⟩,fun z => ⟨g z,mg z.property⟩,
      fun z => Subtype.ext (hl z.property),
      fun z => Subtype.ext (hc.invOn_invFunOn.2 z.property)⟩
  have cf : ContinuousOn f closedDisk :=
    fun z hz => (hf.smooth z hz).continuousAt.continuousWithinAt
  have ce : Continuous e := (continuousOn_iff_continuous_domRestrict.mp cf).subtype_mk _
  have : CompactSpace closedDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact continuousOn_iff_continuous_domRestrict.mpr
    (continuous_subtype_val.comp ce.homeoOfEquivCompactToT2.symm.continuous)

lemma inv_trace {k : ℕ} {a : ℂ} {t : ℝ} {g : ℂ → ℂ}
    (hb : ∀ z ∈ closedDisk, ‖perturb k a t z‖ < ‖(1:ℂ)‖)
    (hg : InverseDisk (deform k a t) g) {Γ : JordanCurve m} {U : Disk m}
    (hu : admissible Γ U) :
    admissibleTrace Γ (fun x : Circle => U.u (g x)) := by
  let w := fun s => g (Circle.exp s)
  have cw : Continuous w := hg.cont.comp_continuous (continuous_subtype_val.comp Circle.exp.continuous)
    (fun s => Metric.sphere_subset_closedBall (Circle.exp s).property)
  have hw (s) : w s ∈ closedDisk := hg.closed (Metric.sphere_subset_closedBall (Circle.exp s).property)
  have hs (s) : w s ∈ Metric.sphere 0 1 := by
    apply Metric.mem_sphere.mpr
    apply (Metric.mem_closedBall.mp (hw s)).eq_of_not_lt
    intro h
    have h1 : deform k a t (w s) ∈ interiorDisk := mob_open (hb _ (hw s)) (Metric.mem_ball.mpr h)
    unfold w at h1
    rw [hg.right (Metric.sphere_subset_closedBall (Circle.exp s).property)] at h1
    simp [interiorDisk,Metric.mem_ball] at h1
  let p := fun s => (denominator 1 (perturb k a t (w s)) (w s)).arg
  have cp : Continuous p := by
    have cd : Continuous (fun s => denominator 1 (perturb k a t (w s)) (w s)) := by
      unfold denominator perturb; fun_prop
    exact continuous_iff_continuousAt.mpr fun s =>
      (Complex.continuousAt_arg (denom_slit (hb _ (hw s)) (by simp) ⟨w s,hs s⟩)).comp
        (f := fun s => denominator 1 (perturb k a t (w s)) (w s)) cd.continuousAt
  let θ := fun s => s + (p s + p s)
  have cθ : Continuous θ := continuous_id.add (cp.add cp)
  have pθ (s) : θ (s+2*π) = θ s + 2*π := by
    unfold θ p w
    rw [Circle.periodic_exp s]
    ring
  have eθ (s) : g (Circle.exp s) = (Circle.exp (θ s) : ℂ) := by
    obtain ⟨r,hr⟩ := Circle.exp_surjective (⟨w s,hs s⟩ : Circle)
    have er : (Circle.exp r : ℂ) = w s := congrArg Subtype.val hr
    have e := mob_boundary (hb _ (hw s)) r
    rw [er] at e
    change deform k a t (w s) = (Circle.exp (r - (p s + p s)) : ℂ) at e
    have el : Circle.exp s = Circle.exp (r - (p s + p s)) :=
      Subtype.ext ((hg.right (Metric.sphere_subset_closedBall (Circle.exp s).property)).symm.trans e)
    change w s = (Circle.exp (s + (p s+p s)) : ℂ)
    rw [Circle.exp_add, el, ← Circle.exp_add, sub_add_cancel,er]
  have mθ := lift_mono hg.right.injOn cθ pθ eθ
  obtain ⟨φ,cφ,mφ,pφ,eφ⟩ := hu
  refine ⟨φ ∘ θ,cφ.comp cθ,mφ.comp mθ,fun s => by simp only [Function.comp_apply,pθ,pφ],fun s => ?_⟩
  dsimp only
  rw [eθ]
  exact eφ _

lemma inverse_smooth {f g} (hf : Good f) (hg : InverseDisk f g) :
    ContDiffOn ℝ ∞ g interiorDisk := by
  intro y hy
  let x := g y
  have hx : x ∈ interiorDisk := hg.inside hy
  have he : f x = y := hg.right (Metric.ball_subset_closedBall hy)
  obtain ⟨L,hL⟩ := hf.inv x (Metric.ball_subset_closedBall hx)
  have hs := hf.smooth x (Metric.ball_subset_closedBall hx)
  have hd : HasFDerivAt f (L : EndC) x := by
    rw [hL]
    exact (hs.differentiableAt (by simp)).hasFDerivAt
  have hi : ∀ᶠ w in 𝓝 x, g (f w) = w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with w hw
    exact hg.left (Metric.ball_subset_closedBall hw)
  suffices ContDiffAt ℝ ∞ g (f x) by rw [he] at this; exact this.contDiffWithinAt
  exact (hs.to_localInverse hd (by simp)).congr_of_eventuallyEq
    ((hs.hasStrictFDerivAt' hd (by simp)).localInverse_unique hi)

/-! ### Exact change in Dirichlet density under inverse reparametrization -/

def gram (X Y : Target m) (a b : ℝ) := a^2 * ‖X‖^2 + b^2 * ‖Y‖^2 + 2*a*b*⟪X,Y⟫

lemma gram_sq (X Y : Target m) (a b : ℝ) : ‖a • X + b • Y‖^2 = gram X Y a b := by
  rw [norm_add_sq_real,norm_smul,norm_smul,inner_smul_left,inner_smul_right]
  simp only [Real.norm_eq_abs,mul_pow,sq_abs, conj_trivial,gram]
  ring

def ax (t : ℝ) (D : EndC) :=
  let a := (D 1).re
  let d := (D Complex.I).im
  let b := (D Complex.I).re
  (d-a + t*(d^2 + b^2 - jac D)) / (2*jac (step t D))

def ay (t : ℝ) (D : EndC) :=
  let a := (D 1).re
  let d := (D Complex.I).im
  let c := (D 1).im
  (a-d + t*(a^2 + c^2 - jac D)) / (2*jac (step t D))

def cross (t : ℝ) (D : EndC) :=
  let a := (D 1).re
  let d := (D Complex.I).im
  let b := (D Complex.I).re
  let c := (D 1).im
  (-(b+c + t*(d*c+a*b)) / jac (step t D))

def rate (t : ℝ) (D : EndC) (X Y : Target m) :=
  ax t D * ‖X‖^2 + ay t D * ‖Y‖^2 + cross t D * ⟪X,Y⟫

lemma energy_algebra (t : ℝ) (D : EndC) (L R : ℂ →L[ℝ] Target m)
    (he : ∀ z, R (step t D z) = L z) (hj : 0 < jac (step t D)) :
    jac (step t D) * ((‖R 1‖^2 + ‖R Complex.I‖^2)/2) =
      (‖L 1‖^2 + ‖L Complex.I‖^2)/2 + t * rate t D (L 1) (L Complex.I) := by
  let A := step t D
  have h (z : ℂ) : L z = (A z).re • R 1 + (A z).im • R Complex.I := by
    rw [← he z,← map_smul,← map_smul,← map_add]
    simp [A]
  have hx : jac A • R 1 = (A Complex.I).im • L 1 + (-(A 1).im) • L Complex.I := by
    rw [h 1,h Complex.I,jac]
    module
  have hy : jac A • R Complex.I = (-(A Complex.I).re) • L 1 + (A 1).re • L Complex.I := by
    rw [h 1,h Complex.I,jac]
    module
  have ex := congrArg (fun v => ‖v‖^2) hx
  have ey := congrArg (fun v => ‖v‖^2) hy
  simp only [gram_sq,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at ex ey
  change jac A * _ = _
  unfold rate ax ay cross
  dsimp only
  change _ = _ + t * ((_ / (2 * jac A)) * _ + (_ / (2 * jac A)) * _ + (_ / jac A) * _)
  have hn : jac A ≠ 0 := hj.ne'
  field_simp
  simp only [gram,A,jac,step,add_apply,ContinuousLinearMap.id_apply,
    smul_apply,Complex.add_re,Complex.add_im,Complex.one_re,
    Complex.one_im, Complex.I_re,Complex.I_im,Complex.smul_re,Complex.smul_im,
    smul_eq_mul] at ex ey ⊢
  linear_combination ex + ey

def dir (u : ℂ → Target m) (z : ℂ) :=
  (‖fderiv ℝ u z 1‖^2 + ‖fderiv ℝ u z Complex.I‖^2)/2

lemma dir_int (U : Disk m) (hu : harmonicInterior U.u) :
    IntegrableOn (dir U.u) interiorDisk := by
  have ix := (memLp_two_iff_integrable_sq_norm U.partialX.1.aestronglyMeasurable).mp U.partialX.1
  have iy := (memLp_two_iff_integrable_sq_norm U.partialY.1.aestronglyMeasurable).mp U.partialY.1
  apply ((ix.add iy).div_const 2).congr
  filter_upwards [partial_ae hu.1 U.partialX,partial_ae hu.1 U.partialY] with z hx hy
  simp only [dir,Pi.add_apply,hx,hy]

lemma bound_by_competitor {Γ : JordanCurve m} (U : Disk m) (hu : minimizing Γ U)
    {f g : ℂ → ℂ} (hf : Good f) (ho : Set.BijOn f interiorDisk interiorDisk)
    (hg : InverseDisk f g) (ha : admissibleTrace Γ (fun x : Circle => U.u (g x)))
    (R : ℂ → ℝ) (hi : IntegrableOn R interiorDisk)
    (hb : ∀ z ∈ interiorDisk, jac (fderiv ℝ f z) * dir (U.u ∘ g) (f z) ≤ R z) :
    (∫ z in interiorDisk, dir U.u z) ≤ ∫ z in interiorDisk, R z := by
  have hj (z) (hz : z ∈ interiorDisk) := hf.pos z (Metric.ball_subset_closedBall hz)
  have hr (z) (hz : z ∈ interiorDisk) : 0 ≤ R z := by
    refine le_trans ?_ (hb z hz)
    exact mul_nonneg (hj z hz).le (by unfold dir; positivity)
  have hr' : 0 ≤ᵐ[volume.restrict interiorDisk] R :=
    (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono hr
  have hh := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume Metric.isOpen_ball.measurableSet
    (f' := fderiv ℝ f) (fun z hz => ((hf.smooth z (Metric.ball_subset_closedBall hz)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt) ho.injOn
    (fun y => ENNReal.ofReal (dir (U.u ∘ g) y))
  rw [ho.image_eq] at hh
  have he : classicalEnergy (U.u ∘ g) ≤ ENNReal.ofReal (∫ z in interiorDisk, R z) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hr']
    refine hh.le.trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with z hz
    rw [jac_det,abs_of_pos (hj z hz),← ENNReal.ofReal_mul (hj z hz).le]
    exact ENNReal.ofReal_le_ofReal (hb z hz)
  obtain ⟨W,hw,ew⟩ := disk_of_finite_energy (U.continuous.comp hg.cont hg.closed)
    (hu.2.1.1.comp (inverse_smooth hf hg) hg.inside) (he.trans_lt ENNReal.ofReal_lt_top)
  have had : admissible Γ W := by unfold admissible; rw [hw]; exact ha
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hr'),
    ofReal_integral_eq_lintegral_ofReal (dir_int U hu.2.1)
      (Eventually.of_forall fun z => by unfold dir; positivity)]
  exact (classical_energy_eq U hu.2.1).le.trans ((hu.2.2 W had).trans (ew.le.trans he))

/-- Uniform upper estimate for the difference quotient. The three coefficients of the
Gram matrix converge uniformly, even though the gradient may grow near the circle. -/
lemma rate_near (k : ℕ) (a : ℂ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ z ∈ closedDisk, ∀ X Y : Target m,
      rate t (fderiv ℝ (speed k a t) z) X Y ≤
        rate 0 (fderiv ℝ (test k a) z) X Y + 4 * ε * ((‖X‖^2+‖Y‖^2)/2) := by
  apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
  intro z _
  let D := fun p : ℝ × ℂ => fderiv ℝ (speed k a p.1) p.2
  have hs : ContDiffAt ℝ ∞ (Function.uncurry (speed k a)) (0,z) := by
    unfold Function.uncurry speed test
    simp only [div_eq_mul_inv, ← Complex.conjCLE_apply, ← Complex.ofRealCLM_apply]
    fun_prop (disch := simp)
  have hD : ContDiffAt ℝ 1 D (0,z) := by
    apply ContDiffAt.fderiv (n := ∞) _ (by fun_prop) (by simp)
    exact hs.comp ((0,z),z) (f := fun p : (ℝ × ℂ) × ℂ => (p.1.1,p.2)) (by fun_prop)
  have h (b : ℝ → EndC → ℝ) (hb : ContinuousAt (fun p : ℝ × EndC => b p.1 p.2)
      (0,D (0,z))) :
      ∀ᶠ p : ℝ × ℂ in 𝓝 (0,z), |b p.1 (D p) - b 0 (fderiv ℝ (test k a) p.2)| < ε := by
    have c1 : ContinuousAt (fun p : ℝ × ℂ => b p.1 (D p)) (0,z) :=
      hb.comp (x := (0,z)) (g := fun p : ℝ × EndC => b p.1 p.2) (f := fun p : ℝ × ℂ => (p.1,D p)) (continuousAt_fst.prodMk hD.continuousAt)
    have c2 : ContinuousAt (fun p : ℝ × ℂ => b 0 (D (0,p.2))) (0,z) :=
      c1.comp (x := (0,z)) (g := fun p : ℝ × ℂ => b p.1 (D p)) (f := fun p : ℝ × ℂ => ((0:ℝ),p.2)) (continuousAt_const.prodMk continuousAt_snd)
    have eq : speed k a 0 = test k a := by funext w; simp [speed]
    have ht := (c1.sub c2).abs.eventually (gt_mem_nhds (by simpa using he :
      |b 0 (D (0,z)) - b 0 (D (0,z))| < ε))
    simpa only [D,eq,Pi.sub_apply] using ht
  have hj : jac (step 0 (D (0,z))) ≠ 0 := by simp [jac,step]
  filter_upwards [h ax (by unfold ax; dsimp only; apply ContinuousAt.div <;>
      first | exact mul_ne_zero two_ne_zero hj | (try unfold jac); (try unfold step); fun_prop),
    h ay (by unfold ay; dsimp only; apply ContinuousAt.div <;>
      first | exact mul_ne_zero two_ne_zero hj | (try unfold jac); (try unfold step); fun_prop),
    h cross (by unfold cross; dsimp only; apply ContinuousAt.div <;>
      first | exact hj | (try unfold jac); (try unfold step); fun_prop)] with p hx hy hc X Y
  have hx' := mul_le_mul_of_nonneg_right (le_of_abs_le hx.le) (sq_nonneg ‖X‖)
  have hy' := mul_le_mul_of_nonneg_right (le_of_abs_le hy.le) (sq_nonneg ‖Y‖)
  have hi : |⟪X,Y⟫| ≤ ‖X‖^2+‖Y‖^2 :=
    (abs_real_inner_le_norm X Y).trans (by nlinarith [sq_nonneg (‖X‖-‖Y‖)])
  have hci := mul_le_mul hc.le hi (abs_nonneg _) he.le
  rw [← abs_mul] at hci
  unfold rate
  linarith only [hx',hy',le_of_abs_le hci]

def first (U : Disk m) (k : ℕ) (a : ℂ) (z : ℂ) :=
  rate 0 (fderiv ℝ (test k a) z) (fderiv ℝ U.u z 1) (fderiv ℝ U.u z Complex.I)

lemma first_eq (U : Disk m) (k : ℕ) (a z : ℂ) :
    first U k a z = -4 * (diskHopf U z * dbarField (test k a) z).re := by
  simp [first,rate,ax,ay,cross,jac,step,diskHopf,dbarField]
  ring

lemma test_int (U : Disk m) (hu : harmonicInterior U.u) (k : ℕ) (a : ℂ) :
    IntegrableOn (fun z => diskHopf U z * dbarField (test k a) z) interiorDisk := by
  have hc : Continuous (dbarField (test k a)) := by
    simp_rw [show dbarField (test k a) = fun z => -(conj a * ((k:ℂ)+1)) * conj z ^ k
      from funext (dbar_test k a)]
    fun_prop
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hc.continuousOn
  exact Integrable.mul_bdd (c := C) (hopf_integrable U hu) hc.aestronglyMeasurable
    ((ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun z hz =>
      hC z (Metric.ball_subset_closedBall hz))

lemma deformed_bound {Γ : JordanCurve m} (U : Disk m) (hu : minimizing Γ U)
    (k : ℕ) (a : ℂ) (ε : ℝ) (he : 0 < ε) :
    0 ≤ (∫ z in interiorDisk, first U k a z) + 4 * ε * (∫ z in interiorDisk, dir U.u z) := by
  obtain ⟨t,ht,⟨hf,hd⟩,hr⟩ := (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ _ from
    (show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and (((good_eventually k a).and
      (rate_near (m := m) k a ε he)).filter_mono nhdsWithin_le_nhds)).exists
  have hb := fun z hz => (hd z hz).1
  obtain ⟨ho,hc⟩ := onto_disk hf hb
  obtain ⟨g,hg⟩ := inverse_disk hf ho hc
  have ha := inv_trace hb hg hu.1
  have ii := dir_int U hu.2.1
  have iF : IntegrableOn (first U k a) interiorDisk := by
    have e : first U k a = fun z => -4 * (diskHopf U z * dbarField (test k a) z).re :=
      funext (first_eq U k a)
    rw [e]
    exact (test_int U hu.2.1 k a).re.const_mul _
  let R := fun z => dir U.u z + t * (first U k a z + 4*ε * dir U.u z)
  have iR : IntegrableOn R interiorDisk := ii.add ((iF.add (ii.const_mul _)).const_mul _)
  have h := bound_by_competitor U hu hf ho hg ha R iR
  have hh : (∫ z in interiorDisk, dir U.u z) ≤ ∫ z in interiorDisk, R z := by
    apply h
    intro z hz
    let f := deform k a t
    have hc' := Metric.ball_subset_closedBall hz
    have df := (hf.smooth z hc').differentiableAt (by simp)
    have dv := ((hu.2.1.1.comp (inverse_smooth hf hg) hg.inside).contDiffAt
      (Metric.isOpen_ball.mem_nhds (ho.mapsTo hz))).differentiableAt (by simp)
    have e : (U.u ∘ g) ∘ f =ᶠ[𝓝 z] U.u := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact congrArg U.u (hg.left (Metric.ball_subset_closedBall hw))
    have hj := hf.pos z hc'
    rw [(hd z hc').2] at hj
    have eq := (dv.hasFDerivAt.comp z df.hasFDerivAt).fderiv.symm.trans (e.fderiv_eq (𝕜 := ℝ))
    rw [(hd z hc').2] at eq
    rw [(hd z hc').2]
    refine (energy_algebra t _ (fderiv ℝ U.u z) (fderiv ℝ (U.u ∘ g) (f z))
      (fun w => DFunLike.congr_fun eq w) hj).le.trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hr z hc' _ _) ht.le) _
  unfold R at hh
  erw [integral_add ii ((iF.add (ii.const_mul (4*ε))).const_mul t),integral_const_mul,
    integral_add iF (ii.const_mul (4*ε)),integral_const_mul] at hh
  exact nonneg_of_mul_nonneg_right (by linarith only [hh]) ht

lemma test_nonpos {Γ : JordanCurve m} (U : Disk m) (hu : minimizing Γ U)
    (k : ℕ) (a : ℂ) :
    (∫ z in interiorDisk, diskHopf U z * dbarField (test k a) z).re ≤ 0 := by
  have hl : Tendsto (fun ε : ℝ => (∫ z in interiorDisk, first U k a z) +
      4*ε * (∫ z in interiorDisk, dir U.u z)) (𝓝[>] 0) (𝓝 (∫ z in interiorDisk, first U k a z)) := by
    simpa using (tendsto_const_nhds (x := ∫ z in interiorDisk, first U k a z)).add
      (((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 4).mul_const
        (∫ z in interiorDisk, dir U.u z))
  have h : 0 ≤ ∫ z in interiorDisk, first U k a z :=
    ge_of_tendsto hl (Eventually.mono self_mem_nhdsWithin (fun ε he => deformed_bound U hu k a ε he))
  simp_rw [first_eq,integral_const_mul] at h
  erw [integral_re (test_int U hu.2.1 k a)] at h
  exact nonpos_of_mul_nonneg_right h (by norm_num : (-4:ℝ) < 0)

theorem hopfMoments : Specs.IndexGeometry.GEO12.DiskLimit.hopfMoments := by
  apply moments_of_tests
  intro m Γ U hu k a
  refine le_antisymm (test_nonpos U hu k a) ?_
  have h := test_nonpos U hu k (-a)
  have e (z : ℂ) : dbarField (test k (-a)) z = -dbarField (test k a) z := by
    simp [dbar_test]
  simp_rw [e,mul_neg,integral_neg,Complex.neg_re,neg_nonpos] at h
  exact h

theorem stationarity : Specs.IndexGeometry.GEO12.DiskLimit.stationarity :=
  stationary_of_moments hopfMoments

theorem conformality : Specs.IndexGeometry.GEO12.DiskLimit.conformality :=
  conformal_of_moments hopfMoments

end IndexGeometry.GEO12.DiskLimit
