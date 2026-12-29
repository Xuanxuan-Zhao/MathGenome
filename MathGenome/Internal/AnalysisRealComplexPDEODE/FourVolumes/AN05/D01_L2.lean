import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D01_L2
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C05_LOCAL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C05_WEYL
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.Maximal

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GlobalSolve
noncomputable section
open MeasureTheory TopologicalSpace Filter
open scoped ContDiff Topology
namespace FourVolumes.AN05.D01_L2
open FormCalculus FourVolumes.AN05.Maximal
open private coeff sign smoothD from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.ProductPrimitive

theorem solve_conditional (h : GlobalSolve.Expected.solve) : Expected.solve := h
theorem continuousPSH_conditional (h : GlobalSolve.Expected.continuousPSH) :
    Expected.continuousPSH := h

variable {n : ℕ} {U V : Opens (Cn n)} {f g : Cn n → ℂ}
local notation "VOL" => lebesgueVolume n

private lemma li (h : ContDiffOn ℝ ∞ f U) : LocallyIntegrableOn f U VOL :=
  h.continuousOn.locallyIntegrableOn (μ := volume) U.isOpen.measurableSet

private def oneD (U : Opens (Cn n)) : ScalarDistribution U ℂ :=
  regularDistribution U (fun _ => 1) (li contDiffOn_const)

/- Applying the smooth multiplier action to the constant distribution gives a
linear map that commutes with Wirtinger differentiation on smooth inputs. -/
private def R (U : Opens (Cn n)) := (dualAction U).flip (oneD U)

private lemma regEq (h : ContDiffOn ℝ ∞ f U) :
    R U f = regularDistribution U f (li h) := by
  ext t
  change oneD U (mult U f t) = _
  simp only [oneD, regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral
    (li (U := U) (f := fun _ => 1) contDiffOn_const),
    TestFunction.integralAgainstBilinCLM_eq_integral (li h), mult_apply h,
    ContinuousLinearMap.mul_apply', one_mul, mul_comm]

private lemma oneDeriv (v : Cn n) : weakLine v (oneD U) = 0 := by
  ext t
  change -(oneD U (TestFunction.lineDerivCLM ℂ v t)) = 0
  have hd (x) := t.contDiff.differentiable (by simp) x
  have he (x) : (TestFunction.lineDerivCLM ℂ v t : SmoothTest U ℂ) x =
      fderiv ℝ t x v := by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp), (hd x).lineDeriv_eq_fderiv]
  have hi (s : SmoothTest U ℂ) : Integrable (fun x => s x * (1 : ℂ)) VOL :=
    s.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) (li (U := U) (f := fun _ => 1) contDiffOn_const)
  simp only [oneD, regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral
    (li (U := U) (f := fun _ => 1) contDiffOn_const), ContinuousLinearMap.mul_apply', he]
  unfold lebesgueVolume
  rw [← integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := ⇑t) (g := fun _ => (1 : ℂ)) (v := v) _ _ (hi t)
    (fun x _ => hd x) (fun _ _ => differentiableAt_const _)]
  · simp
  · simpa only [he, lebesgueVolume] using hi (TestFunction.lineDerivCLM ℂ v t)
  · simp

private lemma barReg (h : ContDiffOn ℝ ∞ f U) (j : Fin n) :
    distZBar j (R U f) = R U (partialZBar j f) := by
  have e (v : Cn n) : distDeriv v (R U f) = R U (lineF v f) := by
    change weakLine v (dualAction U f (oneD U)) = _
    rw [weak_line_rule h, oneDeriv, map_zero, add_zero]
    rfl
  have a : partialZBar j f = (2 : ℂ)⁻¹ • (partialX j f + Complex.I • partialY j f) := by
    funext x
    simp [partialZBar, div_eq_inv_mul]
  rw [distZBar, distX, distY, e, e, a, map_smul, map_add, map_smul]
  rfl


private lemma regSub (hf : LocallyIntegrableOn f U VOL) (hg : LocallyIntegrableOn g U VOL) :
    regularDistribution U (f-g) (hf.sub hg) =
    regularDistribution U f hf - regularDistribution U g hg := by
  ext t
  simp only [regularDistribution, sub_apply, TestFunction.integralAgainstBilinCLM_eq_integral hf,
    TestFunction.integralAgainstBilinCLM_eq_integral hg,
    TestFunction.integralAgainstBilinCLM_eq_integral (hf.sub hg), Pi.sub_apply, map_sub]
  exact integral_sub (t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hf)
    (t.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hg)

private lemma injectReg (hf : LocallyIntegrableOn f U VOL)
    (hz : regularDistribution U f hf = 0) : f =ᵐ[(VOL).restrict U] 0 := by
  apply (ae_restrict_iff' U.isOpen.measurableSet).2
  apply U.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hf
  intro g hd hc hs
  let t := realTest hd hc hs
  have e : regularDistribution U f hf t = 0 := by rw [hz]; rfl
  rw [regularDistribution, TestFunction.integralAgainstBilinCLM_eq_integral hf] at e
  refine Eq.trans ?_ e
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.real_smul]
  rfl

/- Distributional closedness implies pointwise closedness by testing each coefficient. -/
private lemma closedSmooth {a : FunctionForm n} (ha : SmoothFormOn U a)
    (hz : distDelBar (Ω := U) (fun I J => R U (a I J)) = 0) :
    agreesOn U (formDelBar a) 0 := by
  intro I J
  have e : R U (formDelBar a I J) = 0 := by
    have h := congrFun (congrFun hz I) J
    simp only [distDelBar, formDerivative, Finset.sum_apply, createBar, Pi.zero_apply] at h
    rw [← h]
    simp only [formDelBar, formDerivative, Finset.sum_apply, createBar, map_sum]
    apply Finset.sum_congr rfl
    intro j _
    split
    · rw [map_smul, barReg (ha _ _)]
    · exact map_zero _
  have hd := smoothD U.isOpen ha I J
  rw [regEq hd] at e
  exact Measure.eqOn_open_of_ae_eq (μ := volume) (injectReg (li hd) e) U.isOpen hd.continuousOn
    continuousOn_const

private lemma oneCoeff (T : DistributionForm U) (j : Fin n) :
    distDelBar T ∅ {j} = distZBar j (T ∅ ∅) := by
  simp [distDelBar, formDerivative, Finset.sum_apply, createBar, rankSign, Finset.filter_singleton]

private lemma localPrimitive {a : FunctionForm n} (ha : SmoothFormOn U a)
    (hb : HasBidegree 0 1 a) (hz : agreesOn U (formDelBar a) 0)
    (x : Cn n) (hx : x ∈ U) :
    ∃ V : Opens (Cn n), V ≤ U ∧ x ∈ V ∧ ∃ b : Cn n → ℂ, ContDiffOn ℝ ∞ b V ∧
      ∀ j, Set.EqOn (partialZBar j b) (a ∅ {j}) V := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (U.isOpen.mem_nhds hx)
  rw [ball_pi x hr] at hh
  let W := fun i => Metric.ball (x i) r
  let S := fun i => Metric.ball (x i) (r/2)
  have hv : ∀ i, IsOpen (S i) := fun _ => Metric.isOpen_ball
  have hs : ∀ i, closure (S i) ⊆ W i := fun _ =>
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (half_lt_self hr))
  have hc : ∀ i, IsCompact (closure (S i)) := fun _ =>
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure Metric.closure_ball_subset_closedBall
  obtain ⟨b,_,hd,he⟩ := ProductPrimitive.primitive W S (fun _ => Metric.isOpen_ball)
    hv hc hs (p := 0) (q := 1) le_rfl a hb (fun I J => (ha I J).mono hh)
      (fun I J => (hz I J).mono hh)
  let V : Opens (Cn n) := ⟨Set.univ.pi S,isOpen_set_pi Set.finite_univ fun i _ => hv i⟩
  refine ⟨V,fun y hy => hh (fun i hi => hs i (subset_closure (hy i hi))),
    fun _ _ => Metric.mem_ball_self (half_pos hr), b ∅ ∅, hd _ _, ?_⟩
  intro j y hy
  have h := he ∅ {j} hy
  simpa [coeff, sign, rankSign, Finset.filter_singleton] using h

private lemma applyReg (hf : LocallyIntegrableOn f U VOL) (t : SmoothTest U ℂ) :
    regularDistribution U f hf t = ∫ x, t x * f x ∂VOL :=
  TestFunction.integralAgainstBilinCLM_eq_integral hf

private lemma restrictEquation (hf : LocallyIntegrableOn f U VOL)
    (hg : ContDiffOn ℝ ∞ g U) (j : Fin n)
    (he : distZBar j (regularDistribution U f hf) = R U g)
    (hv : V ≤ U) {b : Cn n → ℂ} (hb : ContDiffOn ℝ ∞ b V)
    (hb' : Set.EqOn (partialZBar j b) g V) :
    distZBar j (regularDistribution V f (hf.mono_set hv)) = distZBar j (R V b) := by
  have hd : ContDiffOn ℝ ∞ (partialZBar j b) V :=
    ((line_smooth hb _).add (contDiffOn_const.mul (line_smooth hb _))).div_const _
  rw [barReg hb, regEq hd]
  rw [regEq hg] at he
  ext t
  let s : SmoothTest U ℂ := ⟨t,t.contDiff,t.hasCompactSupport,t.tsupport_subset.trans hv⟩
  have h := DFunLike.congr_fun he s
  have d (W : Opens (Cn n)) (T : ScalarDistribution W ℂ) (p : SmoothTest W ℂ) :
      distZBar j T p = -T (testZBar j p) := by
    simp [distZBar,distX,distY,distDeriv,testZBar,testX,testY]
    ring
  rw [d, applyReg, applyReg] at h ⊢
  have e : ⇑(testZBar j s) = ⇑(testZBar j t) := by
    rfl
  rw [e] at h
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change t x * g x = _
  by_cases hx : x ∈ V
  · rw [hb' hx]
  · rw [show t x = 0 from TestFunction.zero_on_compl t hx, zero_mul, zero_mul]

/- Subtract the local primitive and apply distributional holomorphicity. -/
private lemma patch (hf : LocallyIntegrableOn f U VOL) {a : FunctionForm n}
    (ha : SmoothFormOn U a) (hb : HasBidegree 0 1 a)
    (hz : agreesOn U (formDelBar a) 0)
    (he : ∀ j, distZBar j (regularDistribution U f hf) = R U (a ∅ {j}))
    (x : U) : ∃ V : Opens (Cn n), x.val ∈ V ∧ ∃ b : Cn n → ℂ,
      ContDiffOn ℝ ∞ b V ∧ b =ᵐ[(VOL).restrict V] f := by
  obtain ⟨V,hv,hx,b,hd,db⟩ := localPrimitive ha hb hz x x.property
  have hi : LocallyIntegrableOn f V VOL := hf.mono_set hv
  have h (j) : distZBar j (regularDistribution V (f-b) (hi.sub (li hd))) = 0 := by
    rw [regSub hi (li hd), ← regEq hd]
    have e := restrictEquation hf (ha ∅ {j}) j (he j) hv hd (db j)
    rw [show ∀ T S : ScalarDistribution V ℂ, distZBar j (T-S) = distZBar j T - distZBar j S by
      intro T S
      ext t
      simp [distZBar,distX,distY,distDeriv]
      ring, e, sub_self]
  obtain ⟨k,hk,hki,ek⟩ := distributionalHolomorphicity _ h
  refine ⟨V,hx,b+k,hd.add ((ManifoldForms.holoSmooth V.isOpen hk).restrict_scalars ℝ),?_⟩
  have eq := injectReg ((hi.sub (li hd)).sub hki) (by rw [regSub (hi.sub (li hd)) hki, ek, sub_self])
  filter_upwards [eq] with y hy
  change f y - b y - k y = 0 at hy
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hy)).symm

/- Continuity gives pointwise compatibility. A countable subcover suffices
for the final almost-everywhere assertion. -/
private lemma glue (h : ∀ x : U, ∃ V : Opens (Cn n), x.val ∈ V ∧ ∃ b : Cn n → ℂ,
    ContDiffOn ℝ ∞ b V ∧ b =ᵐ[(VOL).restrict V] f) :
    ∃ b : Cn n → ℂ, ContDiffOn ℝ ∞ b U ∧ b =ᵐ[(VOL).restrict U] f := by
  classical
  choose W hx b hd he using h
  let g : Cn n → ℂ := fun y => if hy : y ∈ U then b ⟨y,hy⟩ y else 0
  have eq (x : U) : Set.EqOn g (b x) ((U : Set _) ∩ W x) := by
    intro y hy
    let z : U := ⟨y,hy.1⟩
    have hh : b z =ᵐ[(VOL).restrict ((W z : Set _) ∩ W x)] b x :=
      ((he z).filter_mono (ae_mono <| Measure.restrict_mono_set _ Set.inter_subset_left)).trans
        ((he x).symm.filter_mono (ae_mono <| Measure.restrict_mono_set _ Set.inter_subset_right))
    rw [show g y = b z y by simp [g,show y ∈ U from hy.1,z]]
    exact Measure.eqOn_open_of_ae_eq (μ := volume) hh ((W z).isOpen.inter (W x).isOpen)
      ((hd z).continuousOn.mono Set.inter_subset_left)
      ((hd x).continuousOn.mono Set.inter_subset_right) ⟨hx z,hy.2⟩
  refine ⟨g,?_,?_⟩
  · intro y hy
    let x : U := ⟨y,hy⟩
    have hz := (W x).isOpen.mem_nhds (hx x)
    exact ((hd x).contDiffAt hz |>.congr_of_eventuallyEq
      (show g =ᶠ[𝓝 y] b x from Filter.eventually_of_mem
        (inter_mem (U.isOpen.mem_nhds hy) hz) (fun _ ht => eq x ht))).contDiffWithinAt
  · let A : U → Set (Cn n) := fun x => (U : Set _) ∩ W x
    obtain ⟨s,hs,hc⟩ := (HereditarilyLindelofSpace.isLindelof (U : Set _)).elim_countable_subcover
      A (fun x => U.isOpen.inter (W x).isOpen)
      (fun y hy => Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hy,hx ⟨y,hy⟩⟩)
    apply Filter.EventuallyEq.filter_mono _ (ae_mono (Measure.restrict_mono_set _ hc))
    apply (ae_restrict_biUnion_iff A hs _).2
    intro x _
    filter_upwards [ae_restrict_mem (U.isOpen.inter (W x).isOpen).measurableSet,
      (he x).filter_mono (ae_mono <| Measure.restrict_mono_set _ (show A x ⊆ W x from Set.inter_subset_right))]
      with y hy hey using (eq x hy).trans hey

theorem smoothRepresentative_conditional : Expected.smoothRepresentative := by
  intro n D φ hφ u f hg ha
  obtain ⟨a,ha,ea⟩ := ha
  obtain ⟨T,ht,hd⟩ := hg
  let A : FunctionForm n := fun I J x => antiCoord 1 I J (a x)
  have hA : SmoothFormOn D A := fun I J =>
    ((antiCoord 1 I J).restrictScalars ℝ).contDiff.comp_contDiffOn ha
  have hb : HasBidegree 0 1 A := by
    intro I J hn
    by_cases h : I = ∅ ∧ J.card = 1
    · exact ⟨by simp [h.1],h.2⟩
    · exact (hn (by funext x; simp [A,antiCoord,h])).elim
  have hr : RepresentsAnti D f (fun I J => R D (A I J)) := by
    intro I J
    refine ⟨A I J,li (hA I J),?_,regEq (hA I J)⟩
    filter_upwards [ea] with x hx using congrArg (antiCoord 1 I J) hx
  have eq : distDelBar T = fun I J => R D (A I J) :=
    (uniqueRep (q := 1) hφ f hd).trans (uniqueRep (q := 1) hφ f hr).symm
  have hz := closedSmooth (U := D) hA (by
    rw [← eq]
    exact (distributionIdentities T).2.2.2.1)
  obtain ⟨g,hg,eg,et⟩ := ht ∅ ∅
  have he (j : Fin n) : distZBar j (regularDistribution D g hg) = R D (A ∅ {j}) := by
    rw [← et, ← oneCoeff T j, eq]
  obtain ⟨b,hb,eb⟩ := glue (patch hg hA hb hz he)
  let c : AntiFiber n 0 := WithLp.toLp 2 (fun _ => 1)
  refine ⟨fun x => b x • c,hb.smul contDiffOn_const,?_⟩
  filter_upwards [(aeW hφ).2 eb,eg] with x hx hy
  ext J
  obtain ⟨J,hJ⟩ := J
  obtain rfl := Finset.card_eq_zero.mp hJ
  simp [c,hx,hy,antiCoord]
end FourVolumes.AN05.D01_L2

theorem _root_.«FourVolumes».«AN05».«D01_L2».«continuousPSH» : _root_.«FourVolumes».«AN05».«D01_L2».«Expected».«continuousPSH» :=
  @_root_.«FourVolumes».«AN05».«D01_L2».«continuousPSH_conditional» (@_root_.«FourVolumes».«AN05».«GlobalSolve».«continuousPSH»)
theorem _root_.«FourVolumes».«AN05».«D01_L2».«smoothRepresentative» : _root_.«FourVolumes».«AN05».«D01_L2».«Expected».«smoothRepresentative» :=
  @_root_.«FourVolumes».«AN05».«D01_L2».«smoothRepresentative_conditional»
theorem _root_.«FourVolumes».«AN05».«D01_L2».«solve» : _root_.«FourVolumes».«AN05».«D01_L2».«Expected».«solve» :=
  @_root_.«FourVolumes».«AN05».«D01_L2».«solve_conditional» (@_root_.«FourVolumes».«AN05».«GlobalSolve».«solve»)
