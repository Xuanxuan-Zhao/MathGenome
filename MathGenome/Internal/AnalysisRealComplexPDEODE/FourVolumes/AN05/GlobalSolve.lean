import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GlobalSolve
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.D01_EXHAUST
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.WeakLimit
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Maximal

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SmoothSolve
noncomputable section
open MeasureTheory TopologicalSpace Filter Set
open scoped Topology ENNReal ContDiff ComplexOrder
namespace FourVolumes.AN05.GlobalSolve
open FourVolumes.AN05.Maximal SmoothSolve
open private repAdd repSmul from MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Weighted
open private Hess barDeriv traceH Q Qsum traceCriterion perturb leviTrace from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C04_LEVI
variable {n q : ℕ} {D U : Opens (Cn n)} {φ χ : Cn n → ℝ}
local notation "V" => lebesgueVolume n
set_option maxHeartbeats 300000

private lemma eval_local (hd : ContinuousOn φ D) (hu : ContinuousOn χ U)
    (sub : U ≤ D) (x : WeightedL2 (D : Set (Cn n)) φ q) (y : WeightedL2 (U : Set (Cn n)) χ q)
    (e : ⇑y =ᵐ[(V).restrict U] ⇑x) (I J : Finset (Fin n))
    (t : SmoothTest D ℂ) (s : SmoothTest U ℂ) (et : ⇑t = ⇑s) :
    embed (q := q) hd x I J t = embed (q := q) hu y I J s := by
  rw [evalEmbed, evalEmbed, et]
  have aux (A : Set (Cn n)) (h : (U : Set (Cn n)) ⊆ A) :
      (∫ z in A, s z * antiCoord q I J (x z) ∂V) =
        ∫ z, s z * antiCoord q I J (x z) ∂V := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [show s z = 0 from not_ne_iff.mp fun h' =>
      hz (h (s.tsupport_subset (subset_tsupport _ h'))), zero_mul]
  rw [aux _ sub, ← aux _ Subset.rfl]
  apply integral_congr_ae
  filter_upwards [e] with z hz using by rw [hz]

private lemma local_equation (hd : ContinuousOn φ D) (hu : ContinuousOn χ U)
    (sub : U ≤ D) (x : WeightedL2 (D : Set (Cn n)) φ q) (y : WeightedL2 (U : Set (Cn n)) χ q)
    (e : ⇑y =ᵐ[(V).restrict U] ⇑x) (I J : Finset (Fin n))
    (t : SmoothTest D ℂ) (s : SmoothTest U ℂ) (et : ⇑t = ⇑s) :
    distDelBar (embed (q := q) hd x) I J t = distDelBar (embed (q := q) hu y) I J s := by
  simp only [distDelBar, formDerivative, Finset.sum_apply, FormCalculus.createBar, sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  split
  · have a := eval_local hd hu sub x y e I (J.erase j) (testX j t) (testX j s)
      (by funext z; simp only [testX, TestFunction.lineDerivCLM_apply, et])
    have b := eval_local hd hu sub x y e I (J.erase j) (testY j t) (testY j s)
      (by funext z; simp only [testY, TestFunction.lineDerivCLM_apply, et])
    simp only [smul_apply, distZBar, distX, distY, distDeriv, add_apply, neg_apply,
      ContinuousLinearMap.comp_apply]
    unfold testX at a
    unfold testY at b
    rw [a,b]
  · rfl

private lemma restrict_graph (hd : ContinuousOn φ D) (hu : ContinuousOn χ U)
    (sub : U ≤ D) {f : WeightedL2 (D : Set (Cn n)) φ q} {g : WeightedL2 (U : Set (Cn n)) χ q}
    (e : ⇑g =ᵐ[(V).restrict U] ⇑f) (hf : (f,0) ∈ maximalGraph D φ q) :
    (g,0) ∈ maximalGraph U χ q := by
  rw [graphIff hd, embed_zero] at hf
  rw [graphIff hu, embed_zero]
  ext I J s
  let t : SmoothTest D ℂ := ⟨s, s.contDiff, s.hasCompactSupport, s.tsupport_subset.trans sub⟩
  rw [← local_equation hd hu sub f g e I J t s rfl, ← hf]
  rfl

private lemma weak_eval (hd : ContinuousOn φ D) {x : ℕ → WeightedL2 (D : Set (Cn n)) φ q}
    {y : WeightedL2 (D : Set (Cn n)) φ q} (hw : WeakLimit.Weak (H := WeightedL2 (D : Set (Cn n)) φ q) x y)
    (I J : Finset (Fin n)) (t : SmoothTest D ℂ) :
    Tendsto (fun i => embed (q := q) hd (x i) I J t) atTop (𝓝 (embed (q := q) hd y I J t)) := by
  let L : WeightedL2 (D : Set (Cn n)) φ q →L[ℂ] ℂ :=
    { toFun := fun u => embed (q := q) hd u I J t
      map_add' := by
        intro a b
        rw [← uniqueRep hd _ (repAdd (rep hd a) (rep hd b))]
        rfl
      map_smul' := by
        intro c a
        rw [← uniqueRep hd _ (repSmul c (rep hd a))]
        rfl
      cont := contEval hd I J t }
  have a := (hw (Complex.reCLM.comp (L.restrictScalars ℝ))).ofReal
  have b := (hw (Complex.imCLM.comp (L.restrictScalars ℝ))).ofReal
  have h := a.add (b.mul_const Complex.I)
  simpa only [ContinuousLinearMap.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im] using! h

private lemma weak_db (hd : ContinuousOn φ D) {x : ℕ → WeightedL2 (D : Set (Cn n)) φ q}
    {y : WeightedL2 (D : Set (Cn n)) φ q} (hw : WeakLimit.Weak (H := WeightedL2 (D : Set (Cn n)) φ q) x y)
    (I J : Finset (Fin n)) (t : SmoothTest D ℂ) :
    Tendsto (fun i => distDelBar (embed (q := q) hd (x i)) I J t) atTop
      (𝓝 (distDelBar (embed (q := q) hd y) I J t)) := by
  simp only [distDelBar, formDerivative, Finset.sum_apply, FormCalculus.createBar, sum_apply]
  apply tendsto_finsetSum
  intro j _
  split
  · simp only [smul_apply, distZBar, distX, distY, distDeriv, add_apply, neg_apply,
      ContinuousLinearMap.comp_apply]
    exact tendsto_const_nhds.smul (tendsto_const_nhds.smul
      ((weak_eval hd hw I (J.erase j) (testX j t)).neg.add
        (tendsto_const_nhds.smul (weak_eval hd hw I (J.erase j) (testY j t)).neg)))
  · exact tendsto_const_nhds

private lemma restrictW (sub : U ≤ D) :
    (weightedMeasure D φ).restrict U = weightedMeasure U φ := by
  rw [weightedMeasure, restrict_withDensity U.isOpen.measurableSet,
    Measure.restrict_restrict U.isOpen.measurableSet, inter_eq_self_of_subset_left sub]
  rfl

private lemma compareW {δ : ℝ} (h : ∀ z ∈ U, φ z - χ z ≤ δ) :
    weightedMeasure U χ ≤ ENNReal.ofReal (Real.exp δ) • weightedMeasure U φ := by
  unfold weightedMeasure
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem U.isOpen.measurableSet] with z hz
  simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [h z hz]))

private lemma sq_int {μ : Measure (Cn n)} (x : Lp (AntiFiber n q) 2 μ) :
    Integrable (fun z => ‖x z‖ ^ 2) μ :=
  MemLp.integrable_norm_pow (p := 2) (by simpa using Lp.memLp x) (by decide)

private lemma sq_eq {μ : Measure (Cn n)} (x : Lp (AntiFiber n q) 2 μ) :
    ‖x‖ ^ 2 = ∫ z, ‖x z‖ ^ 2 ∂μ := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner x x)]
  simp only [inner_self_eq_norm_sq]

private lemma change_weight {μ ν : Measure (Cn n)} (δ : ℝ)
    (h : ν ≤ ENNReal.ofReal (Real.exp δ) • μ) (x : Lp (AntiFiber n q) 2 μ) :
    ∃ y : Lp (AntiFiber n q) 2 ν, ⇑y =ᵐ[ν] ⇑x ∧ ‖y‖ ^ 2 ≤ Real.exp δ * ‖x‖ ^ 2 := by
  have hy := (Lp.memLp x).of_measure_le_smul ENNReal.ofReal_ne_top h
  refine ⟨hy.toLp _, hy.coeFn_toLp, ?_⟩
  rw [sq_eq, sq_eq, integral_congr_ae (show (fun z => ‖hy.toLp _ z‖ ^ 2) =ᵐ[ν]
    (fun z => ‖x z‖ ^ 2) from hy.coeFn_toLp.mono fun z hz => by simp only [hz])]
  apply (integral_mono_measure h (ae_of_all _ fun z => sq_nonneg ‖x z‖)
    ((sq_int x).smul_measure ENNReal.ofReal_ne_top)).trans
  rw [integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]

private lemma extendW (sub : U ≤ D) (x : WeightedL2 (U : Set (Cn n)) φ q) :
    ∃ y : WeightedL2 (D : Set (Cn n)) φ q, ⇑y =ᵐ[weightedMeasure U φ] ⇑x ∧ ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
  have hm := U.isOpen.measurableSet
  have h : MemLp ((U : Set (Cn n)).indicator ⇑x) 2 (weightedMeasure D φ) := by
    rw [memLp_indicator_iff_restrict hm.nullMeasurableSet, restrictW sub]
    exact Lp.memLp x
  refine ⟨h.toLp _, ?_, ?_⟩
  · rw (occs := .pos [1]) [← restrictW (φ := φ) sub]
    filter_upwards [ae_restrict_of_ae h.coeFn_toLp, ae_restrict_mem hm] with z hz hu
    rw [hz, indicator_of_mem hu]
  · rw [sq_eq, sq_eq]
    have eq (F : Cn n → ℝ) : (∫ z, F z ∂weightedMeasure U φ) =
        ∫ z in U, F z ∂weightedMeasure D φ := by rw [restrictW sub]
    rw [eq]
    rw [← integral_indicator hm]
    apply integral_congr_ae
    filter_upwards [h.coeFn_toLp] with z hz
    by_cases hu : z ∈ U <;> simp [hz, indicator, hu]

private lemma coercive (lo : SmoothSolve.Expected.lower) {z : Cn n}
    (hz : HessianLower φ z) (v : AntiFiber n (q+1)) :
    ‖v‖ ^ 2 ≤ (inner ℂ v (hessianOperator q φ z v)).re := by
  have h := (Complex.le_def.mp (lo hz v)).1
  rw [Complex.ofReal_re] at h
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (sq_nonneg ‖v‖)]

private lemma unitB (lo : SmoothSolve.Expected.lower) {z : Cn n}
    (hz : HessianLower φ z) : IsUnit (hessianOperator q φ z) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have h : Function.Injective (hessianOperator q φ z) := by
    intro x y e
    have h := coercive lo hz (x-y)
    rw [map_sub, e, sub_self, inner_zero_right, Complex.zero_re] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x-y)]))
  exact ⟨h, (LinearMap.injective_iff_surjective (f := (hessianOperator q φ z).toLinearMap)).mp h⟩

private lemma inv_bound (lo : SmoothSolve.Expected.lower) {z : Cn n}
    (hz : HessianLower φ z) (v : AntiFiber n (q+1)) :
    0 ≤ (inner ℂ v ((hessianOperator q φ z).inverse v)).re ∧
      (inner ℂ v ((hessianOperator q φ z).inverse v)).re ≤ ‖v‖ ^ 2 := by
  let B := hessianOperator q φ z
  let w := B.inverse v
  have hw : B w = v := by
    change B (B.inverse v) = v
    rw [← ContinuousLinearMap.ringInverse_eq_inverse]
    have hu : IsUnit B := unitB lo hz
    change (B * Ring.inverse B) v = v
    rw [← hu.unit_spec, Ring.inverse_unit, Units.mul_inv]
    rfl
  have h : ‖w‖ ^ 2 ≤ (inner ℂ w (B w)).re := coercive lo hz w
  rw [hw, ← inner_conj_symm, Complex.conj_re] at h
  have h' := (Complex.re_le_norm (inner ℂ v w)).trans (norm_inner_le_norm v w)
  change 0 ≤ (inner ℂ v w).re ∧ (inner ℂ v w).re ≤ ‖v‖ ^ 2
  exact ⟨(sq_nonneg _).trans h, by nlinarith [sq_nonneg (‖v‖ - ‖w‖)]⟩

private lemma inv_cont (lo : SmoothSolve.Expected.lower) (hc : ContDiffOn ℝ 2 φ D)
    (hl : ∀ z ∈ D, HessianLower φ z) :
    ContinuousOn (fun z => (hessianOperator q φ z).inverse) D := by
  have h2 : ContinuousOn (Hess φ) D := by
    intro z hz
    exact (((hc.contDiffAt (D.isOpen.mem_nhds hz)).fderiv_right (m := 1)
      (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt.continuousWithinAt
  have hb : ContinuousOn (hessianOperator q φ) D := by
    unfold hessianOperator
    refine continuousOn_finsetSum _ fun J _ => continuousOn_finsetSum _ fun j _ =>
      continuousOn_finsetSum _ fun k _ => ContinuousOn.smul (f := fun z => partialZ j (partialZBar k (fun x => (φ x : ℂ))) z) ?_ continuousOn_const
    have hh (x : Cn n) :
        ContinuousOn (fun z => lineDeriv ℝ (partialZBar k (fun w => (φ w : ℂ))) z x) D := by
      have he (y : Cn n) := Complex.continuous_ofReal.comp_continuousOn
        ((h2.clm_apply (continuousOn_const (c := x))).clm_apply (continuousOn_const (c := y)))
      exact ((he (Pi.single k 1) |>.add (continuousOn_const.mul (he (Pi.single k Complex.I)))).div_const
        2).congr fun z hz => barDeriv (hc.contDiffAt (D.isOpen.mem_nhds hz)) x k
    exact ((hh (Pi.single j 1)).sub (continuousOn_const.mul (hh (Pi.single j Complex.I)))).div_const 2
  intro z hz
  rw [← ContinuousLinearMap.ringInverse_eq_inverse]
  have hu : IsUnit (hessianOperator q φ z) := unitB lo (hl z hz)
  have ht := NormedRing.inverse_continuousAt hu.unit
  rw [hu.unit_spec] at ht
  exact ht.comp_continuousWithinAt (hb z hz)

private lemma energy_data (lo : SmoothSolve.Expected.lower) (hc : ContDiffOn ℝ 2 φ D)
    (hl : ∀ z ∈ D, HessianLower φ z) (f : WeightedL2 (D : Set (Cn n)) φ (q+1)) :
    let F := fun z => (inner ℂ (f z) ((hessianOperator q φ z).inverse (f z))).re
    Integrable F (weightedMeasure D φ) ∧
    (0 ≤ᵐ[weightedMeasure D φ] F) ∧ inverseEnergy f ≤ ‖f‖ ^ 2 := by
  intro F
  have ha : ∀ᵐ z ∂weightedMeasure D φ, 0 ≤ F z ∧ F z ≤ ‖f z‖ ^ 2 := by
    rw [aeW hc.continuousOn]
    filter_upwards [ae_restrict_mem D.isOpen.measurableSet] with z hz
    exact inv_bound lo (hl z hz) _
  have hm : AEStronglyMeasurable (fun z => (hessianOperator q φ z).inverse)
      (weightedMeasure D φ) :=
    ((inv_cont lo hc hl).aestronglyMeasurable D.isOpen.measurableSet).mono_ac
      (withDensity_absolutelyContinuous _ _)
  have hf := Lp.aestronglyMeasurable f
  have hv := (Continuous.clm_apply (𝕜 := ℂ) (E := AntiFiber n (q+1)) (F := AntiFiber n (q+1)) continuous_fst continuous_snd).comp_aestronglyMeasurable
    (hm.prodMk hf)
  have hi : Integrable F (weightedMeasure D φ) := by
    refine (sq_int f).mono' (Complex.continuous_re.comp_aestronglyMeasurable (hf.inner hv)) ?_
    filter_upwards [ha] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  rw [sq_eq]
  exact ⟨hi, ha.mono fun _ h => h.1, integral_mono_ae hi (sq_int f) (ha.mono fun _ h => h.2)⟩

private lemma approximate {ψ : Cn n → ℝ} (hc : ContinuousOn ψ D)
    (hp : IsPlurisubharmonicOn D (fun z => (ψ z : EReal)))
    {K : Set (Cn n)} (hk : IsCompact K) (hs : K ⊆ D) {δ : ℝ} (hd : 0 < δ) :
    ∃ χ : Cn n → ℝ, (∀ z ∈ K, ContDiffAt ℝ 2 χ z) ∧
      (∀ z ∈ K, HessianLower χ z) ∧ (∀ z ∈ K, |Q z + ψ z - χ z| ≤ δ) := by
  obtain ⟨ρ,hρ⟩ := Exhaust.kernel (n := n)
  have H := (regularization hp (fun x hx =>
    ⟨x,mem_connectedComponentIn hx, EReal.coe_ne_bot _⟩)).2 hρ
  obtain ⟨hsmall,ht⟩ := H.2.2 K hk hs
  have hv := (ht (continuous_coe_real_ereal.comp_continuousOn (hc.mono hs))).2
    (fun x _ => EReal.coe_ne_bot _)
  obtain ⟨ε,⟨he,hkε⟩,herr⟩ := ((eventually_mem_nhdsWithin.and hsmall).and
    (Metric.tendstoUniformlyOn_iff.mp hv δ hd)).exists
  let g := Regularization.conv (fun x => (ψ x : EReal)) ρ ε
  have ho := Regularization.region_open hp.1 (show 0 < ε from he)
  have hg : ContDiffOn ℝ 2 g (smoothingRegion D ε) := (H.1 ε he).1.of_le (by simp)
  let χ := g - (-1 : ℝ) • Q
  have hχ (z) (hz : z ∈ K) : ContDiffAt ℝ 2 χ z :=
    (hg.contDiffAt (ho.mem_nhds (hkε hz))).sub
      (contDiffAt_const.smul (Exhaust.smoothQ.of_le (by simp)).contDiffAt)
  refine ⟨χ,hχ,?_,?_⟩
  · intro z hz v
    have ht' : 0 ≤ traceH g z v := by
      by_cases h : v = 0
      · simp [h,traceH]
      exact (traceCriterion ho hg).mp (H.1 ε he).2 z (hkε hz) v h
    rw [leviTrace (hχ z hz)]
    unfold χ
    rw [perturb (hg.contDiffAt (ho.mem_nhds (hkε hz))), Qsum, Complex.le_def]
    norm_num [Complex.div_re, Complex.div_im]
    linarith
  · intro z hz
    have h : |ψ z - g z| < δ := by
      simpa only [g,Regularization.conv,EReal.toReal_coe,Real.dist_eq] using herr z hz
    simp only [χ,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    convert h.le using 2
    ring

private lemma globalize (hd : ContinuousOn φ D)
    (pc : IsPseudoconvex (D : Set (Cn n))) (f : WeightedL2 (D : Set (Cn n)) φ (q+1))
    (A : ℕ → ℝ) (B : ℝ) (ht : Tendsto A atTop (𝓝 B))
    (localSol : ∀ (i : ℕ) (U : Opens (Cn n)) (r : Cn n → ℝ),
      IsCompact (closure (U : Set (Cn n))) → closure (U : Set (Cn n)) ⊆ D →
      IsDefiningFunction ∞ U r → BoundaryLevi U r →
      ∃ x : WeightedL2 (D : Set (Cn n)) φ q, ‖x‖ ^ 2 ≤ A i ∧
        ∀ (I J : Finset (Fin n)) (t : SmoothTest D ℂ), tsupport t ⊆ U →
          distDelBar (embed (q := q) hd x) I J t = embed (q := q+1) hd f I J t) :
    ∃ u : WeightedL2 (D : Set (Cn n)) φ q, (u,f) ∈ maximalGraph D φ q ∧ ‖u‖ ^ 2 ≤ B := by
  obtain ⟨ρ,hρ⟩ := pc
  -- Empty initial levels are allowed, including for the empty open set.
  have step (i : ℕ) : ∃ (U : Opens (Cn n)) (r : Cn n → ℝ),
      {z ∈ (D : Set (Cn n)) | ρ z ≤ 4 * i} ⊆ U ∧
      IsCompact (closure (U : Set (Cn n))) ∧ closure (U : Set (Cn n)) ⊆ D ∧
      IsDefiningFunction ∞ U r ∧ BoundaryLevi U r := by
    by_cases h : {z ∈ (D : Set (Cn n)) | ρ z ≤ 4 * i}.Nonempty
    · obtain ⟨G,hG,hu,hk,r,hr,hl⟩ := Exhaust.step hρ _ h
      refine ⟨⟨G,hr.1⟩,r,hG,hk,fun z hz => (hu hz).1,hr,?_⟩
      intro z hz w _
      by_cases hw : w = 0
      · simp [hw, leviForm]
      exact (hl z hz w hw).2.le
    · refine ⟨⊥,0,fun z hz => (h ⟨z,hz⟩).elim,?_⟩
      simp [IsDefiningFunction, BoundaryLevi]
  choose U r hsub hk hs hr hb using step
  choose x hx he using fun i => localSol i (U i) (r i) (hk i) (hs i) (hr i) (hb i)
  obtain ⟨C,hC⟩ := ht.bddAbove_range
  obtain ⟨s,hs,y,hw⟩ := WeakLimit.extract x (Real.sqrt C)
    (fun i => Real.le_sqrt_of_sq_le ((hx i).trans (hC (mem_range_self i))))
  refine ⟨y, (graphIff hd y f).mpr ?_, ?_⟩
  · ext I J t
    obtain ⟨M,hM⟩ := t.hasCompactSupport.exists_bound_of_continuousOn
      (hρ.1.mono t.tsupport_subset)
    obtain ⟨j,hj⟩ := exists_nat_gt M
    symm
    apply tendsto_nhds_unique (weak_db hd hw I J t)
    apply tendsto_const_nhds.congr'
    filter_upwards [hs.tendsto_atTop.eventually (eventually_ge_atTop j)] with i hi
    refine (he (s i) I J t (fun z hz => hsub _ ⟨t.tsupport_subset hz,?_⟩)).symm
    have hij : (j : ℝ) ≤ s i := by exact_mod_cast hi
    linarith [(le_abs_self (ρ z)).trans (hM z hz), Nat.cast_nonneg (α := ℝ) j]
  · obtain ⟨L,hL,e⟩ := exists_dual_vector'' ℝ y
    change L y = ‖y‖ at e
    rw [← e]
    apply le_of_tendsto_of_tendsto ((hw L).pow 2) (ht.comp hs.tendsto_atTop)
    exact Eventually.of_forall fun i =>
      (sq_le_sq.mpr (by rw [abs_norm]; simpa using L.le_of_opNorm_le hL (x (s i)))).trans (hx (s i))

private lemma local_bound (sol : SmoothSolve.Expected.solve)
    (hd : ContinuousOn φ D) (hn : q+1 ≤ n)
    (f : WeightedL2 (D : Set (Cn n)) φ (q+1)) (hf : (f,0) ∈ maximalGraph D φ (q+1))
    (hk : IsCompact (closure (U : Set (Cn n)))) (hs : closure (U : Set (Cn n)) ⊆ D)
    {r : Cn n → ℝ} (hr : IsDefiningFunction ∞ U r) (hb : BoundaryLevi U r)
    (hc : ∀ z ∈ closure (U : Set (Cn n)), ContDiffAt ℝ 2 χ z)
    (hl : ∀ z ∈ U, HessianLower χ z) (δ A : ℝ)
    (herr : ∀ z ∈ U, |φ z - χ z| ≤ δ)
    (bound : ∀ g : WeightedL2 (U : Set (Cn n)) χ (q+1), ⇑g =ᵐ[weightedMeasure U χ] ⇑f →
      ‖g‖ ^ 2 ≤ Real.exp δ * ‖f‖ ^ 2 → Real.exp δ * inverseEnergy g ≤ A) :
    ∃ x : WeightedL2 (D : Set (Cn n)) φ q, ‖x‖ ^ 2 ≤ A ∧
      ∀ (I J : Finset (Fin n)) (t : SmoothTest D ℂ), tsupport t ⊆ U →
        distDelBar (embed (q := q) hd x) I J t = embed (q := q+1) hd f I J t := by
  have sub : U ≤ D := subset_closure.trans hs
  have hu : ContinuousOn χ U := fun z hz =>
    (hc z (subset_closure hz)).continuousAt.continuousWithinAt
  have hle : weightedMeasure U χ ≤ ENNReal.ofReal (Real.exp δ) • weightedMeasure D φ := by
    apply (compareW (φ := φ) (χ := χ) (U := U)
      (fun z hz => (le_abs_self _).trans (herr z hz))).trans
    have h : weightedMeasure U φ ≤ weightedMeasure D φ :=
      (restrictW sub).ge.trans Measure.restrict_le_self
    intro s
    simp only [Measure.smul_apply, smul_eq_mul]
    exact mul_le_mul_right (h s) _
  obtain ⟨g,eg,hg⟩ := change_weight δ hle f
  have eg' := (aeW hu).mp eg
  obtain ⟨u,eu,bu⟩ := sol U r χ hn (hk.isBounded.subset subset_closure) hr hb hc hl g
    (restrict_graph hd hu sub eg' hf)
  have hrev := compareW (U := U) (φ := χ) (χ := φ) (δ := δ)
    (fun z hz => by rw [← neg_sub]; exact (neg_le_abs _).trans (herr z hz))
  obtain ⟨v,ev,bv⟩ := change_weight δ hrev u
  obtain ⟨x,ex,bx⟩ := extendW sub v
  refine ⟨x, bx.le.trans (bv.trans ((mul_le_mul_of_nonneg_left bu
    (Real.exp_pos _).le).trans (bound g eg hg))), ?_⟩
  intro I J t ht
  let s : SmoothTest U ℂ := ⟨t,t.contDiff,t.hasCompactSupport,ht⟩
  have hxu := (aeW (hd.mono (show (U : Set (Cn n)) ⊆ D from sub))).mp (ex.trans ev)
  rw [local_equation hd hu sub x u (EventuallyEq.symm hxu) I J t s rfl,
    eval_local hd hu sub f g eg' I J t s rfl, (graphIff hu u g).mp eu]

theorem solve_conditional (lo : SmoothSolve.Expected.lower) (sol : SmoothSolve.Expected.solve) :
    FourVolumes.AN05.GlobalSolve.Expected.solve := by
  intro n q D φ hn pc hc hl f hf
  obtain ⟨hi,hp,_⟩ := energy_data lo hc hl f
  apply globalize hc.continuousOn pc f (fun _ => inverseEnergy f) _ tendsto_const_nhds
  intro i U r hk hs hr hb
  refine local_bound (χ := φ) sol hc.continuousOn hn f hf hk hs hr hb
    (fun z hz => hc.contDiffAt (D.isOpen.mem_nhds (hs hz)))
    (fun z hz => hl z (hs (subset_closure hz))) 0 _ (by simp) ?_
  intro g eg _
  rw [Real.exp_zero, one_mul]
  have h : weightedMeasure U φ ≤ weightedMeasure D φ :=
    (restrictW (show U ≤ D from subset_closure.trans hs)).ge.trans Measure.restrict_le_self
  apply le_trans _ (integral_mono_measure h hp hi)
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards [eg] with z hz
  simp only [hz]

theorem continuousPSH_conditional (lo : SmoothSolve.Expected.lower)
    (sol : SmoothSolve.Expected.solve) : FourVolumes.AN05.GlobalSolve.Expected.continuousPSH := by
  intro n q D ψ hn pc hc hp φ f hf
  have hd : ContinuousOn φ D := Exhaust.smoothQ.continuous.continuousOn.add hc
  let δ := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ha : Tendsto (fun i => Real.exp (δ i) * (Real.exp (δ i) * ‖f‖ ^ 2))
      atTop (𝓝 (‖f‖ ^ 2)) := by
    simpa using ht.rexp.mul (ht.rexp.mul_const (‖f‖ ^ 2))
  suffices ∃ u : WeightedL2 (D : Set (Cn n)) φ q, (u,f) ∈ maximalGraph D φ q ∧ ‖u‖ ^ 2 ≤ ‖f‖ ^ 2 by
    obtain ⟨u,hu,b⟩ := this
    exact ⟨u,hu,by nlinarith [norm_nonneg f]⟩
  apply globalize hd pc f _ _ ha
  intro i U r hk hs hr hb
  obtain ⟨χ,hχ,hl,he⟩ := approximate hc hp hk hs (show 0 < δ i by unfold δ; positivity)
  refine local_bound sol hd hn f hf hk hs hr hb hχ (fun z hz => hl z (subset_closure hz))
    (δ i) _ (fun z hz => he z (subset_closure hz)) ?_
  intro g _ hg
  have h2 : ContDiffOn ℝ 2 χ U := fun z hz => (hχ z (subset_closure hz)).contDiffWithinAt
  exact mul_le_mul_of_nonneg_left (((energy_data lo h2
    (fun z hz => hl z (subset_closure hz)) g).2.2).trans hg) (Real.exp_pos _).le

end FourVolumes.AN05.GlobalSolve

theorem _root_.«FourVolumes».«AN05».«GlobalSolve».«continuousPSH» : _root_.«FourVolumes».«AN05».«GlobalSolve».«Expected».«continuousPSH» :=
  @_root_.«FourVolumes».«AN05».«GlobalSolve».«continuousPSH_conditional» (@_root_.«FourVolumes».«AN05».«SmoothSolve».«lower») (@_root_.«FourVolumes».«AN05».«SmoothSolve».«solve»)
theorem _root_.«FourVolumes».«AN05».«GlobalSolve».«solve» : _root_.«FourVolumes».«AN05».«GlobalSolve».«Expected».«solve» :=
  @_root_.«FourVolumes».«AN05».«GlobalSolve».«solve_conditional» (@_root_.«FourVolumes».«AN05».«SmoothSolve».«lower») (@_root_.«FourVolumes».«AN05».«SmoothSolve».«solve»)
