import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GraphInteriorApprox
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GraphTrace
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.NormalSymbol
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.BoundaryAdjoint
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Mollify

noncomputable section
open MeasureTheory TopologicalSpace Set Filter Metric
open scoped ContDiff Topology ComplexConjugate Convolution
namespace FourVolumes.AN05.D01_GRAPH.InteriorApprox
open GraphTrace NormalSymbol FormCalculus
variable {n q : ℕ} {Ω : Opens (Cn n)} {φ r : Cn n → ℝ}
local notation "M" => volume.restrict (Ω : Set (Cn n))
local notation "W" => weightedMeasure Ω φ

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : Cn n → E} (k : GlobalTest n ℝ)

def avg (Ω : Opens (Cn n)) (f : Cn n → E) (x : Cn n) :=
  ∫ y in Ω, k (x-y) • f y

lemma avg_eq (Ω : Opens (Cn n)) (f : Cn n → E) :
    avg k Ω f = (k ⋆[ContinuousLinearMap.lsmul ℝ ℝ] ((Ω : Set (Cn n)).indicator f)) := by
  funext x
  rw [convolution_lsmul_swap, avg, ← integral_indicator Ω.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ Ω <;> simp [h]

lemma avg_smooth (hf : MemLp f 2 M) : ContDiff ℝ ∞ (avg k Ω f) := by
  rw [avg_eq]
  exact k.hasCompactSupport.contDiff_convolution_left _ k.contDiff
    ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hf |>.locallyIntegrable (by norm_num))

lemma avg_line (hf : MemLp f 2 M) (x d : Cn n) :
    lineDeriv ℝ (avg k Ω f) x d = ∫ y in Ω, fderiv ℝ k (x-y) d • f y := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  have hg := ((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hf).locallyIntegrable
    (by norm_num)
  have hd := k.hasCompactSupport.hasFDerivAt_convolution_left L
    (k.contDiff.of_le (by simp)) hg x
  rw [avg_eq, (hd.hasLineDerivAt d).lineDeriv, convolution_eq_swap,
    ContinuousLinearMap.integral_apply, ← integral_indicator Ω.isOpen.measurableSet]
  · apply integral_congr_ae
    filter_upwards with y
    change fderiv ℝ k (x-y) d • (Ω : Set (Cn n)).indicator f y = _
    by_cases h : y ∈ Ω <;> simp [h]
  · exact (k.hasCompactSupport.fderiv ℝ).convolutionExists_right
      (L.precompL (Cn n)).flip hg (k.contDiff.continuous_fderiv (by simp)) x

lemma avg_limit [CompleteSpace E] {μ : Measure (Cn n)} (hμ : Dominated μ M) (hΩ : SmoothBoundedDomain (n := n) Ω)
    {ρ : GlobalTest n ℝ} (hρ : ProbabilityKernel ρ)
    (hf : MemLp f 2 M) :
    ∃ (a : ℝ → Lp E 2 μ) (b : Lp E 2 μ), Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 b) ∧
      (∀ ε, ⇑(a ε) =ᵐ[μ] avg (scaledKernel ℝ ρ ε) Ω f) ∧ ⇑b =ᵐ[μ] f := by
  obtain ⟨d,hd,hb⟩ := normBound hμ E
  obtain ⟨c,hc,hle⟩ := hμ
  have hw : MemLp f 2 μ := hf.of_measure_le_smul (c := c) hc hle
  let g := fun ε => avg (scaledKernel ℝ ρ ε) Ω f
  have hg (ε) : MemLp (g ε) 2 μ := by
    let : IsFiniteMeasure M := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hΩ.2.1.isCompact_closure.measure_lt_top⟩
    have ht : Continuous (g ε) := (avg_smooth _ hf).continuous
    obtain ⟨C,hC⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn ht.continuousOn
    have hi : MemLp (g ε) 2 M := MemLp.of_bound ht.aestronglyMeasurable C
      ((ae_restrict_mem Ω.isOpen.measurableSet).mono fun x hx => hC x (subset_closure hx))
    exact hi.of_measure_le_smul hc hle
  refine ⟨fun ε => (hg ε).toLp _, hw.toLp _, ?_, fun ε => (hg ε).coeFn_toLp, hw.coeFn_toLp⟩
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hg f hw).mpr
  let F := (Ω : Set (Cn n)).indicator f
  have hF : MemLp F 2 volume := (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hf
  have h := ((Mollify.mollifyLp (U := ⊤) ρ hρ 2 (by norm_num) (by simp) F
    (fun _ _ _ => hF.restrict _)).2 _ hΩ.2.1.isCompact_closure (subset_univ _)).2
  simp only [lebesgueVolume] at h
  have ht := ENNReal.Tendsto.const_mul (a := d) h (Or.inr hd)
  rw [mul_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun ε => (hb _).trans (mul_le_mul_right ?_ _))
  have he : f =ᵐ[M] F := by
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    exact (indicator_of_mem hx f).symm
  rw [eLpNorm_congr_ae (EventuallyEq.rfl.sub he), show g ε = _ from avg_eq _ Ω f]
  simp_rw [show (fun x => ∫ y, scaledKernel ℝ ρ ε (x-y) • F y ∂volume) =
    (scaledKernel ℝ ρ ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ] F) from
      funext fun x => (convolution_lsmul_swap (x := x)).symm]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono_set _ subset_closure)
end

def reflected (k : GlobalTest n ℝ) (x y : Cn n) : ℂ := k (x-y)

lemma refl_smooth (k : GlobalTest n ℝ) (x : Cn n) :
    ContDiff ℝ ∞ (reflected k x) :=
  Complex.ofRealCLM.contDiff.comp (k.contDiff.comp (contDiff_const.sub contDiff_id))

lemma refl_line (k : GlobalTest n ℝ) (x y d : Cn n) :
    lineDeriv ℝ (reflected k x) y d = -(fderiv ℝ k (x-y) d : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp y
    (((k.contDiff.differentiable (by simp)) (x-y)).hasFDerivAt.comp y
      ((hasFDerivAt_const (𝕜 := ℝ) x y).sub (hasFDerivAt_id (𝕜 := ℝ) y)))
  change lineDeriv ℝ (Complex.ofRealCLM ∘ k ∘ (HSub.hSub x)) y d = _
  rw [(h.hasLineDerivAt d).lineDeriv]
  simp

lemma dir_avg (hΩ : SmoothBoundedDomain (n := n) Ω) {f : Cn n → ℂ}
    (hf : MemLp f 2 M) (k : GlobalTest n ℝ) (s : ℂ) (j : Fin n) (x : Cn n) :
    direction s j (avg k Ω f) x = -(∫ y in Ω, direction s j (reflected k x) y * f y) := by
  have hi (d : Cn n) : IntegrableOn (fun y => fderiv ℝ k (x-y) d • f y) Ω volume := by
    simp_rw [Complex.real_smul]
    exact integrable_product hΩ (Complex.continuous_ofReal.comp
      (((k.contDiff.continuous_fderiv (by simp)).comp
      (continuous_const.sub continuous_id)).clm_apply continuous_const)) hf
  simp only [direction, partialX, partialY, avg_line k hf, refl_line, div_eq_mul_inv]
  rw [← integral_const_mul, ← integral_add (hi _) ((hi _).const_mul _),
    ← integral_mul_const, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  simp only [Complex.real_smul]
  ring

def cutSource (s : ℂ) (χ : Cn n → ℂ) (F : Fin n → Cn n → ℂ) (b : Cn n → ℂ) (y : Cn n) :=
  (∑ j, direction s j χ y * F j y) + χ y * b y

lemma source_mem (hΩ : SmoothBoundedDomain (n := n) Ω) {s : ℂ} {p : Prop}
    {F : Fin n → Cn n → ℂ} {b χ : Cn n → ℂ} (hw : WeakEquation Ω p s F b)
    (hχ : ContDiff ℝ ∞ χ) : MemLp (cutSource s χ F b) 2 M :=
  (memLp_finsetSum (f := fun j y => direction s j χ y * F j y) Finset.univ
    fun j _ => lp_continuous_mul hΩ (dir_continuous s j hχ).continuousOn (hw.1 j)).add
    (lp_continuous_mul hΩ hχ.continuous.continuousOn hw.2.1)

/-- Test the original equation against the cutoff times the reflected kernel.
The derivative on the kernel changes sign, leaving the cutoff product rule. -/
lemma cut_eq (hΩ : SmoothBoundedDomain (n := n) Ω) {s : ℂ} {p : Prop}
    {F : Fin n → Cn n → ℂ} {b χ : Cn n → ℂ} (hw : WeakEquation Ω p s F b)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (k : GlobalTest n ℝ) (x : Cn n) :
    (∑ j, direction s j (avg k Ω (fun y => χ y * F j y)) x) =
      avg k Ω (cutSource s χ F b) x := by
  let t := reflected k x
  have ht := refl_smooth k x
  have he := hw.2.2 (χ * t) (hχ.mul ht) (hc.mul_right)
    (fun _ => tsupport_mul_subset_left.trans hs)
  have hf (j) := lp_continuous_mul hΩ hχ.continuous.continuousOn (hw.1 j)
  simp_rw [dir_avg hΩ (hf _) k s _ x]
  rw [Finset.sum_neg_distrib, ← integral_finsetSum _ (fun j _ =>
    integrable_product hΩ (dir_continuous s j ht) (hf j))]
  apply neg_eq_iff_add_eq_zero.mpr
  unfold avg
  simp_rw [Complex.real_smul]
  erw [← integral_add (integrable_finsetSum Finset.univ (fun j _ =>
    integrable_product hΩ (dir_continuous s j ht) (hf j)))
    (integrable_product hΩ ht.continuous (source_mem hΩ hw hχ))]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards with y
  change (∑ j, direction s j t y * (χ y * F j y)) + t y * cutSource s χ F b y =
    integrand s F b (fun z => χ z * t z) y
  simp only [cutSource,integrand,Patch.direction_mul s _
    (hχ.differentiable (by simp) y) (show DifferentiableAt ℝ t y from ht.differentiable (by simp) y),
    mul_add,Finset.mul_sum,← Finset.sum_add_distrib,← add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · ring

def flux (q : ℕ) (j : Fin n) (I J : Finset (Fin n)) :=
  (antiCoord (q+1) I J).comp (raiseForm q j)

lemma flux_val (j : Fin n) (K : AntiIndex n (q+1)) (u : Cn n → AntiFiber n q) :
    (fun z => flux q j ∅ K.val (u z)) = upperFlux u K j := by
  funext z
  simp only [upperFlux, flux, ContinuousLinearMap.comp_apply,raise_apply, createBar,expand]

lemma flux_test (v : Cn n → AntiFiber n q) (U : DistributionForm Ω)
    (hu : ∀ A B (t : SmoothTest Ω ℂ), U A B t = ∫ z in Ω, t z * antiCoord q A B (v z))
    (j : Fin n) (I J : Finset (Fin n)) (t : SmoothTest Ω ℂ) :
    leftWedge (dzBar j) (fun A B => distZBar j (U A B)) I J t =
      -(∫ z in Ω, testZBar j t z * flux q j I J (v z)) := by
  simp only [flux,ContinuousLinearMap.comp_apply,raise_apply, createBar]
  by_cases hj : j ∈ J
  · simp only [hj,ite_true,smul_apply,smul_eq_mul,distBar_apply,hu]
    simp_rw [mul_left_comm (testZBar j t _) ((-1 : ℂ)^_ * _)]
    rw [integral_const_mul,mul_neg]
  · simp [hj]

/-- Verify the maximal graph by testing all bidegrees, including the zero
coefficients when the output degree exceeds the ambient dimension. -/
lemma upper_graph (hφ : ContinuousOn φ Ω) {v : WeightedL2 Ω φ q}
    {b : WeightedL2 Ω φ (q+1)} {f : Cn n → AntiFiber n q}
    (hf : ContDiff ℝ ∞ f) (hv : ⇑v =ᵐ[W] f)
    (hb : ∀ᵐ z ∂W, ∀ K, b z K = ∑ j, partialZBar j (upperFlux f K j) z) :
    (v,b) ∈ (maximalDelBar Ω φ q).graph := by
  rw [Maximal.graphEq hφ,Maximal.graphIff hφ]
  funext I J
  ext t
  simp only [Maximal.evalEmbed,distDelBar,formDerivative, Finset.sum_apply,
    _root_.sum_apply,lebesgueVolume,flux_test v _ (Maximal.evalEmbed hφ v)]
  let a := fun j z => flux q j I J (f z)
  have ha (j) : ContDiff ℝ 1 (a j) :=
    ((flux q j I J).restrictScalars ℝ).contDiff.comp (hf.of_le (by simp))
  have he : ∀ᵐ z ∂M, antiCoord (q+1) I J (b z) = ∑ j, partialZBar j (a j) z := by
    filter_upwards [(Maximal.aeW hφ).mp hb] with z hz
    by_cases h : I = ∅ ∧ J.card = q+1
    · obtain ⟨rfl,hJ⟩ := h
      let K : AntiIndex n (q+1) := ⟨J,hJ⟩
      change expand (b z) ∅ K.val = ∑ j, partialZBar j (fun y => flux q j ∅ K.val (f y)) z
      simp only [expand_apply,flux_val,hz]
    · have he (j) : a j = 0 := by
        funext y
        simp [a, flux,antiCoord,h]
      simp [antiCoord,h,he,partialZBar,partialX,partialY,lineDeriv,deriv_const]
  refine (integral_congr_ae (he.mono fun z hz => congrArg (t z * ·) hz)).trans ?_
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ =>
    (BoundaryAdjoint.testMulInt t (BoundaryAdjoint.barCont (ha j) j)).restrict)]
  apply Finset.sum_congr rfl
  intro j _
  rw [BoundaryAdjoint.ambientIBP (ha j)]
  congr 1
  apply integral_congr_ae
  filter_upwards [(Maximal.aeW hφ).mp hv] with z hz
  rw [hz]

lemma avg_map {f : Cn n → AntiFiber n q} (hf : MemLp f 2 M) (k : GlobalTest n ℝ)
    (L : AntiFiber n q →L[ℂ] ℂ) (x : Cn n) :
    L (avg k Ω f x) = avg k Ω (fun y => L (f y)) x := by
  rw [avg_eq, convolution_lsmul_swap]
  have hi := k.hasCompactSupport.convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ (E := AntiFiber n q)).flip
    (((memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).mpr hf).locallyIntegrable
      (by norm_num)) k.continuous x
  erw [← L.integral_comp_comm hi, avg, ← integral_indicator Ω.isOpen.measurableSet]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ Ω
  · simp only [indicator_of_mem hy]
    exact (L.restrictScalars ℝ).map_smul _ _
  · simp [hy]

variable {χ : Cn n → ℂ} {u : Cn n → AntiFiber n q}

lemma smul_mem (hΩ : SmoothBoundedDomain (n := n) Ω)
    (hχ : ContDiff ℝ ∞ χ) (hu : MemLp u 2 M) : MemLp (fun y => χ y • u y) 2 M :=
  MemLp.of_eval_piLp fun I => lp_continuous_mul hΩ hχ.continuous.continuousOn (hu.eval_piLp I)

lemma flux_eq (hΩ : SmoothBoundedDomain (n := n) Ω) {s : ℂ} {p : Prop}
    {b : Cn n → ℂ} (L : Fin n → AntiFiber n q →L[ℂ] ℂ)
    (hw : WeakEquation Ω p s (fun j y => L j (u y)) b)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (hu : MemLp u 2 M) (k : GlobalTest n ℝ) (x : Cn n) :
    (∑ j, direction s j (fun z => L j (avg k Ω (fun y => χ y • u y) z)) x) =
      avg k Ω (cutSource s χ (fun j y => L j (u y)) b) x := by
  simp only [avg_map (smul_mem hΩ hχ hu),map_smul,smul_eq_mul]
  exact cut_eq hΩ hw hχ hc hs k x

lemma assemble_correction {μ : Measure (Cn n)} {D : Cn n → Cn n}
    (hm : ∀ j : Fin n, ∃ B : Lp (AntiFiber n q) 2 μ →L[ℂ] Lp (AntiFiber n q) 2 μ,
      ∀ v, ∀ᵐ z ∂μ, B v z = conj (D z j) • v z) :
    ∃ A : Lp (AntiFiber n (q+1)) 2 μ →L[ℂ] Lp (AntiFiber n q) 2 μ,
      ∀ v, ∀ᵐ z ∂μ, A v z = contract (D z) (v z) := by
  let L : Fin n → AntiFiber n (q+1) →L[ℂ] AntiFiber n q := fun j =>
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : AntiIndex n q => ℂ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun I => signedCoeff j I)
  choose B hB using hm
  let T : Fin n → Lp (AntiFiber n (q+1)) 2 μ →L[ℂ] Lp (AntiFiber n q) 2 μ := fun j => (B j).comp ((L j).compLpL 2 μ)
  refine ⟨∑ j, T j, fun v => ?_⟩
  rw [_root_.sum_apply]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j => T j v),
    ae_all_iff.mpr (fun j => hB j ((L j).compLpL 2 μ v)),
    ae_all_iff.mpr (fun j => (L j).coeFn_compLpL v)] with z hz hb hl
  rw [hz,Finset.sum_apply]
  apply PiLp.ext; intro I
  simp only [T,ContinuousLinearMap.comp_apply,hb,hl]
  exact map_sum (EuclideanSpace.proj I : AntiFiber n q →L[ℂ] ℂ) (fun j => conj (D z j) • L j (v z)) Finset.univ

lemma correction_map (q : ℕ) (hΩ : SmoothBoundedDomain (n := n) Ω)
    (hφ : UpToClosure 2 Ω φ) {D : Cn n → Cn n}
    (hd : ContinuousOn D (closure (Ω : Set (Cn n)))) :
    ∃ A : WeightedL2 Ω φ (q+1) →L[ℂ] WeightedL2 Ω φ q,
      ∀ v, ∀ᵐ z ∂W, A v z = contract (D z) (v z) := by
  have hm (j : Fin n) : ∃ B : WeightedL2 Ω φ q →L[ℂ] WeightedL2 Ω φ q,
      ∀ v, ∀ᵐ z ∂W, B v z = conj (D z j) • v z := by
    have h : ContinuousOn (fun z => conj (D z j)) (closure (Ω : Set (Cn n))) :=
      Complex.continuous_conj.comp_continuousOn (continuousOn_pi.mp hd j)
    obtain ⟨c,hc⟩ := hΩ.2.1.isCompact_closure.exists_bound_of_continuousOn h
    exact multiplier (Ω := Ω) (φ := φ) (hφ.1.mono subset_closure) (h.mono subset_closure)
      ⟨c,fun z hz => hc z (subset_closure hz)⟩ q
  exact assemble_correction hm

lemma weight_deriv (hφ : UpToClosure 2 Ω φ) {D : Cn n → Cn n}
    (he : EqOn (dBarScalar (fun x => (φ x : ℂ))) D Ω) {z : Cn n} (hz : z ∈ Ω) (j : Fin n) :
    partialZ j (fun x => (φ x : ℂ)) z = conj (D z j) := by
  rw [← he hz]
  have hd := (hφ.2.1.differentiableOn (by norm_num)).differentiableAt (Ω.isOpen.mem_nhds hz)
  have hh (v : Cn n) : lineDeriv ℝ (fun x => (φ x : ℂ)) z v = (fderiv ℝ φ z v : ℂ) :=
    ((Complex.ofRealCLM.hasFDerivAt.comp z hd.hasFDerivAt).hasLineDerivAt v).lineDeriv
  simp [partialZ,dBarScalar,partialZBar,partialX,partialY,hh,map_ofNat,sub_eq_add_neg]

lemma kernel_exists (n : ℕ) : ∃ ρ : GlobalTest n ℝ, ProbabilityKernel ρ := by
  have hc : Continuous (euclideanDist (n := n) · 0) := by
    unfold euclideanDist euclideanLength
    fun_prop
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt (x := 0)
    (gt_mem_nhds (show euclideanDist (0 : Cn n) 0 < 1 by simp [euclideanDist,euclideanLength])))
  obtain ⟨ρ,hρ,hk,hb,hn,hi⟩ := BoundaryAdjoint.smoothKernel n hs
  refine ⟨⟨ρ,hρ,hk,subset_univ _⟩, hn,?_,hi⟩
  exact closure_minimal (fun z hz => (show euclideanDist z 0 < 1 from hs' (hb hz)).le)
    (isClosed_le hc continuous_const)

lemma vanishes {ρ : GlobalTest n ℝ} (hρ : ProbabilityKernel ρ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) (u : Cn n → AntiFiber n q) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ frontier (Ω : Set (Cn n)),
      avg (scaledKernel ℝ ρ ε) Ω (fun y => χ y • u y) z = 0 := by
  obtain ⟨s,hsp,hsub⟩ := hc.exists_cthickening_subset_open Ω.isOpen hs
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds hsp)] with ε he he'
  intro z hz
  apply integral_eq_zero_of_ae
  filter_upwards with y
  by_cases hy : χ y = 0
  · simp [hy]
  by_cases hk : scaledKernel ℝ ρ ε (z-y) = 0
  · simp [hk]
  have hm := Mollify.scaled_support ℝ hρ he (subset_tsupport _ hk)
  rw [mem_closedBall,dist_zero_right,← dist_eq_norm] at hm
  exact ((show z ∉ Ω from fun h => hz.2 (Ω.isOpen.interior_eq.symm ▸ h)) (hsub
    (mem_cthickening_of_dist_le z y s _ (subset_tsupport _ hy) (hm.trans (le_of_lt he'))))).elim

lemma smooth_mem (hq : q+1 ≤ n) (hΩ : SmoothBoundedDomain (n := n) Ω)
    (hr : IsDefiningFunction ∞ Ω r) (hφ : UpToClosure 2 Ω φ)
    {v : WeightedL2 Ω φ (q+1)} {a : WeightedL2 Ω φ q} {b : WeightedL2 Ω φ (q+2)}
    {f : Cn n → AntiFiber n (q+1)} (hf : ContDiff ℝ ∞ f)
    (hz : ∀ z ∈ frontier (Ω : Set (Cn n)), f z = 0)
    (hv : ⇑v =ᵐ[W] f) (ha : ⇑a =ᵐ[W] formalAdjoint φ f)
    (hb : ∀ᵐ z ∂W, ∀ K, b z K = ∑ j, partialZBar j (upperFlux f K j) z) :
    (v,a,b) ∈ smoothGraph Ω φ q := by
  have hs (I) : ContDiff ℝ ∞ (fun z => f z I) :=
    ((EuclideanSpace.proj I : AntiFiber n (q+1) →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hf
  obtain ⟨hm,hd,hi,he⟩ := BoundaryAdjoint.smoothAdjoint Ω r φ hq hΩ hr hφ f
    (fun I => ⟨(hs I).continuous.continuousOn,(hs I).contDiffOn,fun j hj =>
      ⟨_,((hs I).continuous_iteratedFDeriv hj).continuousOn, fun _ _ => rfl⟩⟩)
  have ev : hm.toLp f = v := Lp.ext (hm.coeFn_toLp.trans hv.symm)
  refine ⟨⟨?_,upper_graph (hφ.1.mono subset_closure) hf hv hb⟩, f,hs,hm,ev⟩
  have h := hi.mpr (by intro z h I; simp [hz z h])
  exact (LinearPMap.mem_graph_iff _).mpr
    ⟨⟨_,h⟩,ev,(he h).trans (Lp.ext (hd.coeFn_toLp.trans ha.symm))⟩

lemma principal {m : ℕ} (hΩ : SmoothBoundedDomain (n := n) Ω)
    {s : ℂ} {p : Prop} (L : AntiIndex n m → Fin n → AntiFiber n q →L[ℂ] ℂ)
    {b : AntiIndex n m → Cn n → ℂ}
    (hw : ∀ I, WeakEquation Ω p s (fun j y => L I j (u y)) (b I))
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω)
    (hu : MemLp u 2 M) :
    ∃ B : Cn n → AntiFiber n m, MemLp B 2 M ∧ ∀ k : GlobalTest n ℝ, ∀ x I,
      avg k Ω B x I = ∑ j, direction s j
        (fun z => L I j (avg k Ω (fun y => χ y • u y) z)) x := by
  let B : Cn n → AntiFiber n m := fun y => WithLp.toLp 2 fun I =>
    cutSource s χ (fun j y => L I j (u y)) (b I) y
  have hB : MemLp B 2 M := MemLp.of_eval_piLp fun I => source_mem hΩ (hw I) hχ
  refine ⟨B,hB, fun k x I => ?_⟩
  exact (avg_map hB k (EuclideanSpace.proj I) x).trans
    (flux_eq hΩ (L I) (hw I) hχ hc hs hu k x).symm

/-- The scalar equations give both constant-coefficient images. The adjoint
requires adding the continuous weight contraction after smoothing. -/
lemma images (hΩ : SmoothBoundedDomain (n := n) Ω) (hφ : UpToClosure 2 Ω φ)
    (v : WeightedL2 Ω φ (q+1)) (ha : v ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    (hb : v ∈ (maximalDelBar Ω φ (q+1)).domain)
    {D : Cn n → Cn n} (hd : ContinuousOn D (closure (Ω : Set (Cn n))))
    (he : EqOn (dBarScalar (fun x => (φ x : ℂ))) D Ω)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∃ (A : Cn n → AntiFiber n q) (B : Cn n → AntiFiber n (q+2)),
      MemLp A 2 M ∧ MemLp B 2 M ∧ ∀ k : GlobalTest n ℝ,
      let f := avg k Ω (fun y => χ y • v y)
      (∀ x ∈ Ω, formalAdjoint φ f x = contract (D x) (f x) - avg k Ω A x) ∧
      (∀ x K, avg k Ω B x K = ∑ j, partialZBar j (upperFlux f K j) x) := by
  have hv := memLp_unweighted hΩ hφ (Lp.memLp v)
  obtain ⟨A,hA,eA⟩ := principal hΩ (fun I j => signedCoeff j I)
    (lower_equation hΩ hφ v ha hd he) hχ hc hs hv
  let L := fun (K : AntiIndex n (q+2)) j => flux (q+1) j ∅ K.val
  have hw (K : AntiIndex n (q+2)) :
      WeakEquation Ω True Complex.I (fun j y => L K j (v y))
        (fun y => maximalDelBar Ω φ (q+1) ⟨v,hb⟩ y K) := by
    rw [show (fun j y => L K j (v y)) = upperFlux v K from funext fun j => flux_val j K v]
    exact upper_equation hΩ hφ v hb K
  obtain ⟨B,hB,eB⟩ := principal hΩ L hw hχ hc hs hv
  refine ⟨A,B,hA,hB,fun k => ⟨?_,?_⟩⟩
  · intro x hx
    apply PiLp.ext
    intro I
    simp only [formalAdjoint,WithLp.ofLp_toLp,weightedD,weight_deriv hφ he hx]
    simp only [
      PiLp.sub_apply,contract,eA, direction,partialZ,neg_mul,← sub_eq_add_neg,
      Finset.sum_sub_distrib,neg_sub]
  · intro x K
    simpa only [L,flux_val,direction,partialZBar] using eB k x K

/-- Closedness identifies the two limits as graph images of the localized input. -/
lemma approx_limit (hφ : ContinuousOn φ Ω) {x : Triple Ω φ q} {g : ℝ → Triple Ω φ q}
    (ht : Tendsto g (𝓝[>] 0) (𝓝 x))
    (hg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), g ε ∈ smoothGraph Ω φ q) :
    x.1 ∈ approximable Ω φ q := by
  have hT := LinearPMap.adjoint_isClosed (Maximal.maximalProperties Ω φ hφ q).2.1
  have hS := (Maximal.maximalProperties Ω φ hφ (q+1)).2.2.1
  have hcl : IsClosed (jointGraph Ω φ q : Set (Triple Ω φ q)) :=
    (IsClosed.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) hT).inter
      (hS.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  exact ⟨x.2.1,x.2.2,hcl.mem_of_tendsto ht (hg.mono fun _ h => h.1),
    mem_closure_of_tendsto ht hg⟩

set_option maxHeartbeats 500000 in
lemma approximate (hq : q+1 ≤ n) (hΩ : SmoothBoundedDomain (n := n) Ω)
    (hr : IsDefiningFunction ∞ Ω r) (hφ : UpToClosure 2 Ω φ)
    (v : WeightedL2 Ω φ (q+1)) (ha : v ∈ (hilbertDelBarAdjoint Ω φ q).domain)
    (hb : v ∈ (maximalDelBar Ω φ (q+1)).domain)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ Ω) :
    ∃ u ∈ approximable Ω φ q, ∀ᵐ z ∂W, u z = χ z • v z := by
  obtain ⟨D,hd,he⟩ := weight_extension hφ
  obtain ⟨A,B,hA,hB,himg⟩ := images hΩ hφ v ha hb hd he hχ hc hs
  obtain ⟨ρ,hρ⟩ := kernel_exists n
  obtain ⟨C,hC⟩ := correction_map q hΩ hφ hd
  have hw := (weightBounds Ω.isOpen hΩ.2.1.isCompact_closure hφ.1).1
  have hu := smul_mem hΩ hχ (memLp_unweighted hΩ hφ (Lp.memLp v))
  obtain ⟨u,u₀,tu,eu,eu₀⟩ := avg_limit hw hΩ hρ hu
  obtain ⟨a,a₀,ta,ea,_⟩ := avg_limit hw hΩ hρ hA
  obtain ⟨b,b₀,tb,eb,_⟩ := avg_limit hw hΩ hρ hB
  let g : ℝ → Triple Ω φ q := fun ε => (u ε,C (u ε) - a ε,b ε)
  let x : Triple Ω φ q := (u₀,C u₀ - a₀,b₀)
  have ht : Tendsto g (𝓝[>] 0) (𝓝 x) :=
    tu.prodMk_nhds (((C.continuous.tendsto _ |>.comp tu).sub ta).prodMk_nhds tb)
  refine ⟨u₀,approx_limit (hφ.1.mono subset_closure) ht ?_,eu₀⟩
  filter_upwards [vanishes hρ hc hs v] with ε hz
  let k := scaledKernel ℝ ρ ε
  obtain ⟨hl,hr'⟩ := himg k
  apply smooth_mem hq hΩ hr hφ (avg_smooth k hu) hz (eu ε)
  · filter_upwards [Lp.coeFn_sub (C (u ε)) (a ε), hC (u ε), eu ε, ea ε,
      (Maximal.aeW (hφ.1.mono subset_closure)).mpr (ae_restrict_mem Ω.isOpen.measurableSet)]
      with z hz' hcz hue hae hzo
    exact hz'.trans (by rw [Pi.sub_apply,hcz,hue,hae]; exact (hl z hzo).symm)
  · filter_upwards [eb ε] with z hze
    rw [hze]
    exact hr' z

end FourVolumes.AN05.D01_GRAPH.InteriorApprox

namespace FourVolumes.AN05.D01_GRAPH

theorem interior_local_conditional : Expected.interior_local := by
  intro n q Ω r φ hq hΩ hr hφ x hx p hp
  have ht : (x.1,x.2.1) ∈ (hilbertDelBarAdjoint Ω φ q).graph := hx.1
  have hs : (x.1,x.2.2) ∈ (maximalDelBar Ω φ (q+1)).graph := hx.2
  obtain ⟨y,hy,_⟩ := (LinearPMap.mem_graph_iff _).mp ht
  obtain ⟨z,hz,_⟩ := (LinearPMap.mem_graph_iff _).mp hs
  have ha : x.1 ∈ (hilbertDelBarAdjoint Ω φ q).domain := hy ▸ y.property
  have hb : x.1 ∈ (maximalDelBar Ω φ (q+1)).domain := hz ▸ z.property
  refine ⟨Ω,Ω.isOpen,hp,fun χ hχ hsub => ?_⟩
  let ψ := Complex.ofRealCLM ∘ χ
  have hψ : tsupport ψ ⊆ Ω :=
    (closure_mono (show Function.support ψ ⊆ Function.support χ from
      fun w hw he => hw (by simp [ψ,he]))).trans hsub
  have hc : HasCompactSupport ψ := hΩ.2.1.isCompact_closure.of_isClosed_subset
    (isClosed_tsupport _) (hψ.trans subset_closure)
  obtain ⟨u,hu,he⟩ := InteriorApprox.approximate hq hΩ hr hφ x.1 ha hb
    (Complex.ofRealCLM.contDiff.comp hχ) hc hψ
  refine ⟨u,hu,?_⟩
  filter_upwards [he] with w hw
  exact hw.trans (Complex.coe_smul (χ w) (x.1 w))

end FourVolumes.AN05.D01_GRAPH

theorem _root_.«FourVolumes».«AN05».«D01_GRAPH».«interior_local» : _root_.«FourVolumes».«AN05».«D01_GRAPH».«Expected».«interior_local» :=
  @_root_.«FourVolumes».«AN05».«D01_GRAPH».«interior_local_conditional»
