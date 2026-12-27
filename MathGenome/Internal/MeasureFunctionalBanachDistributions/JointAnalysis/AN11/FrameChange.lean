import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FrameChange
import Mathlib.Analysis.Calculus.Deriv.Abs

noncomputable section
open TopologicalSpace MeasureTheory Filter
open scoped ContDiff Distributions Matrix Topology
namespace JointAnalysis.AN11.FrameChange
open ManifoldTestsSpec FrameChangeSpec
variable {A : Atlas} {R : Type} [Fintype R] [DecidableEq R]

theorem regularAction : RegularAction := by
  intro X _ _ _ _ _ μ _ U v hv
  exact ⟨TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) μ v,
    fun _ => TestFunction.integralAgainstBilinCLM_eq_integral hv⟩

theorem representation : Representation := by
  intro A R _ _ B _ E _ _ _ _ T i U L _
  let e : R → ℂ →L[ℂ] (R → ℂ) := fun r => ContinuousLinearMap.single ℂ (fun _ : R => ℂ) r
  refine ⟨fun r => (T.comp L).comp (TestFunction.postcompCLM (e r)), fun ψ => ?_⟩
  change (T.comp L) ψ = ∑ r, (T.comp L) _
  rw [← map_sum]
  congr 1
  ext x r
  simp [e, Pi.single_apply]

lemma smoothChange (i j : A.I) (x : A.X) (hx : x ∈ overlap A i j) :
    ContDiffAt ℝ ∞ (change A i j) x := by
  change x ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.chart j).source at hx
  have h := A.smooth i j _ ((A.chart i).map_target hx.1) hx.2
  rw [(A.chart i).right_inv hx.1] at h
  exact h

theorem regular : Regular := by
  intro A R _ _ B _ _ _ μ _ i j v w hw ψ φ hp
  let F := change A i j
  have H : ∀ x ∈ F.source, HasFDerivAt F (fderiv ℝ F x) x :=
    fun x hx => ((smoothChange i j x hx).differentiableAt (by simp)).hasFDerivAt
  have eq : F.target = (overlap A j i : Set A.X) := rfl
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := F.target)
      (fun x hx => by rw [ψ.zero_on_compl (show x ∉ overlap A j i from hx), Pi.zero_apply, zero_dotProduct]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := F.source)
      (f := fun x => φ x ⬝ᵥ v x)
      (fun x hx => by rw [φ.zero_on_compl (show x ∉ overlap A i j from hx), Pi.zero_apply, zero_dotProduct]),
    integral_target_eq_integral_abs_det_fderiv_smul μ H]
  apply setIntegral_congr_fun F.open_source.measurableSet
  intro x hx
  change |(fderiv ℝ (change A i j) x).det| •
    (ψ (change A i j x) ⬝ᵥ w (change A i j x)) = φ x ⬝ᵥ v x
  rw [hw x hx, hp x hx, dualDensity, Matrix.smul_mulVec, smul_dotProduct,
    Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, jac,
    (A.chart i).right_inv hx.1, Complex.coe_smul]
  rfl

theorem duality : Duality := by
  intro A R _ _ B _ E _ _ _ T i j L N hL hN ψ φ h
  apply congrArg T
  apply Subtype.ext
  funext k p
  by_cases hk : p ∈ (A.chart k).source
  · by_cases hi : p ∈ (A.chart i).source
    · rw [(L φ).property.2.2.1 i k p hi hk, (hL φ p).1 hi]
      by_cases hj : p ∈ (A.chart j).source
      · have hx : A.chart i p ∈ overlap A i j :=
          ⟨(A.chart i).map_source hi, by simpa [(A.chart i).left_inv hi] using
            (show (A.chart i).symm (A.chart i p) ∈ (A.chart j).source by rwa [(A.chart i).left_inv hi])⟩
        rw [(N ψ).property.2.2.1 i k p hi hk, (N ψ).property.2.2.1 j i p hj hi,
          (hN ψ p).1 hj, h _ hx]
        change _ = _ *ᵥ (dualDensity B j i _ *ᵥ ψ (A.chart j ((A.chart i).symm (A.chart i p))))
        rw [(A.chart i).left_inv hi]
      · have hx : A.chart i p ∉ overlap A i j := fun hx => hj (by
          have t : (A.chart i).symm (A.chart i p) ∈ (A.chart j).source := hx.2
          rwa [(A.chart i).left_inv hi] at t)
        rw [(hN ψ p).2 hj, φ.zero_on_compl hx, Pi.zero_apply, Matrix.mulVec_zero]
    · rw [(hL φ p).2 hi]
      by_cases hj : p ∈ (A.chart j).source
      · have hx : A.chart j p ∉ overlap A j i := fun hx => hi (by
          have t : (A.chart j).symm (A.chart j p) ∈ (A.chart i).source := hx.2
          rwa [(A.chart j).left_inv hj] at t)
        rw [(N ψ).property.2.2.1 j k p hj hk, (hN ψ p).1 hj, ψ.zero_on_compl hx,
          Pi.zero_apply, Matrix.mulVec_zero]
      · exact (hN ψ p).2 hj k
  · rw [(N ψ).property.1 k p hk, (L φ).property.1 k p hk]

lemma jac_self {i : A.I} {p : A.M} (hi : p ∈ (A.chart i).source) :
    jac A i i p = 1 := by
  have he : (A.chart i) ∘ (A.chart i).symm =ᶠ[𝓝 (A.chart i p)] id :=
    ((A.chart i).open_target.eventually_mem ((A.chart i).map_source hi)).mono fun _ h =>
      (A.chart i).right_inv h
  rw [jac, he.fderiv_eq]
  simp

lemma jac_mul {i j k : A.I} {p : A.M} (hi : p ∈ (A.chart i).source)
    (hj : p ∈ (A.chart j).source) (hk : p ∈ (A.chart k).source) :
    jac A j k p * jac A i j p = jac A i k p := by
  let f := (A.chart j) ∘ (A.chart i).symm
  let g := (A.chart k) ∘ (A.chart j).symm
  have hf : f (A.chart i p) = A.chart j p := congrArg _ ((A.chart i).left_inv hi)
  have he : g ∘ f =ᶠ[𝓝 (A.chart i p)] (A.chart k) ∘ (A.chart i).symm := by
    have ht := (A.chart i).continuousAt_symm ((A.chart i).map_source hi)
    filter_upwards [ht.preimage_mem_nhds ((A.chart j).open_source.mem_nhds
      (show (A.chart i).symm (A.chart i p) ∈ (A.chart j).source by rwa [(A.chart i).left_inv hi]))]
      with x hx
    exact congrArg (A.chart k) ((A.chart j).left_inv hx)
  have hc := fderiv_comp (A.chart i p) (g := g) (f := f)
    (by rw [hf]; exact (A.smooth j k p hj hk).differentiableAt (by simp))
    ((A.smooth i j p hi hj).differentiableAt (by simp))
  rw [he.fderiv_eq, hf] at hc
  unfold jac
  rw [hc, ← Complex.ofReal_mul, ← abs_mul]
  exact congrArg (fun z : ℝ => (↑|z| : ℂ)) (LinearMap.det_comp _ _).symm

lemma smoothDet {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {f : X → X →L[ℝ] X} {x : X} (h : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun y => LinearMap.det (f y).toLinearMap) x := by
  let b := Module.finBasis ℝ X
  simp only [← LinearMap.det_toMatrix b, Matrix.det_apply', LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp x
    (h.clm_apply contDiffAt_const)

lemma smoothJac {i j : A.I} {p : A.M} (hi : p ∈ (A.chart i).source)
    (hj : p ∈ (A.chart j).source) :
    ContDiffAt ℝ ∞ (fun x => jac A i j ((A.chart i).symm x)) (A.chart i p) := by
  let f := (A.chart j) ∘ (A.chart i).symm
  have hn : LinearMap.det (fderiv ℝ f (A.chart i p)).toLinearMap ≠ 0 := by
    intro hz
    have h := (jac_mul hi hj hi).trans (jac_self hi)
    change jac A j i p * (↑|LinearMap.det (fderiv ℝ f (A.chart i p)).toLinearMap| : ℂ) = 1 at h
    simp [hz] at h
  have hd := (smoothDet ((A.smooth i j p hi hj).fderiv_right (m := ∞) (by simp))).abs hn
  apply (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hd).congr_of_eventuallyEq
  filter_upwards [(A.chart i).open_target.mem_nhds ((A.chart i).map_source hi)] with x hx
  rw [jac, (A.chart i).right_inv hx]
  rfl

theorem cocycle : Cocycle := by
  intro A R _ _ B hB
  refine ⟨fun i p hi => ?_, fun i j k p hi hj hk => ?_, fun i j p hi hj r s => ?_⟩
  · simp [dualDensity, jac_self hi, hB.1 i p hi]
  · rw [dualDensity, dualDensity, dualDensity, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_comm (jac A k j p), jac_mul hk hj hi,
      ← Matrix.transpose_mul, hB.2.1 k j i p hk hj hi]
  · have h := (smoothJac hj hi).mul (hB.2.2 j i p hj hi s r)
    have d := A.smooth i j p hi hj
    have e : ((A.chart j) ∘ (A.chart i).symm) (A.chart i p) = A.chart j p :=
      congrArg _ ((A.chart i).left_inv hi)
    rw [← e] at h
    apply (h.comp _ d).congr_of_eventuallyEq
    filter_upwards [(A.chart i).continuousAt_symm ((A.chart i).map_source hi)
      |>.preimage_mem_nhds ((A.chart j).open_source.mem_nhds
      (show (A.chart i).symm (A.chart i p) ∈ (A.chart j).source by rwa [(A.chart i).left_inv hi]))]
      with x hx
    simp only [Function.comp_apply, (A.chart j).left_inv
      (show (A.chart i).symm x ∈ (A.chart j).source from hx)]
    rfl
section Joint
variable {P X V W : Type} [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {f g : P → X → V} {x : X}

/-- All spatial jets vary continuously with the parameter and point. The common
    neighborhood of smoothness permits differentiation of local identities. -/
def Joint (f : P → X → V) (x : X) : Prop :=
  (∀ᶠ y in 𝓝 x, ∀ a, ContDiffAt ℝ ∞ (f a) y) ∧
  ∀ n : ℕ, ∀ a : P, ContinuousAt (fun z : P × X => iteratedFDeriv ℝ n (f z.1) z.2) (a,x)

lemma Joint.congr (h : Joint f x) (e : ∀ᶠ y in 𝓝 x, ∀ a, g a y = f a y) : Joint g x := by
  constructor
  · filter_upwards [h.1, eventually_eventually_nhds.mpr e] with y hy ey a
    exact (hy a).congr_of_eventuallyEq (ey.mono fun _ ht => ht a)
  intro n a
  apply (h.2 n a).congr
  filter_upwards [continuousAt_snd (p := (a,x)) |>.eventually
    (eventually_eventually_nhds.mpr e)] with z hz
  exact ((show f z.1 =ᶠ[𝓝 z.2] g z.1 from hz.mono fun _ ht => (ht z.1).symm).iteratedFDeriv
    (𝕜 := ℝ) n).eq_of_nhds

lemma Joint.deriv (h : Joint f x) : Joint (fun a => fderiv ℝ (f a)) x := by
  refine ⟨h.1.mono fun _ hy a => (hy a).fderiv_right (by simp), fun n a => ?_⟩
  have hc := (continuousMultilinearCurryRightEquiv' ℝ n X V).continuous.continuousAt.comp
    (h.2 (n+1) a)
  simpa only [Function.comp_def, iteratedFDeriv_succ_eq_comp_right,
    LinearIsometryEquiv.apply_symm_apply] using hc

/-- Differentiating a weighted composition gives two weighted compositions,
    one acting on the input derivative and one on the original input. -/
lemma joint_weighted_order (n : ℕ) {F : X → X} (hF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y)
    (h : Joint f (F x)) {L : X → V →L[ℝ] W} (hL : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ L y)
    (a : P) : ContinuousAt (fun z : P × X =>
      iteratedFDeriv ℝ n (fun y => L y (f z.1 (F y))) z.2) (a,x) := by
  have cF := hF.self_of_nhds.continuousAt
  induction n generalizing V W with
  | zero =>
    have hc := h.2 0 a
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def] at hc ⊢
    have hc' := (continuousMultilinearCurryFin0 ℝ X V).continuous.continuousAt.comp hc
    simp only [Function.comp_def, LinearIsometryEquiv.apply_symm_apply] at hc'
    exact (continuousMultilinearCurryFin0 ℝ X W).symm.continuous.continuousAt.comp
      ((hL.self_of_nhds.continuousAt.comp continuousAt_snd).clm_apply
        (Tendsto.comp hc' ((continuousAt_fst (p := (a,x))).prodMk_nhds (Tendsto.comp cF (continuousAt_snd (p := (a,x)))))))
  | succ n ih =>
    let M : X → (X →L[ℝ] V) →L[ℝ] X →L[ℝ] W := fun y =>
      (ContinuousLinearMap.compL ℝ X V W (L y)).comp
        ((ContinuousLinearMap.compL ℝ X X V).flip (fderiv ℝ F y))
    let flipMap : (X →L[ℝ] V →L[ℝ] W) →L[ℝ] V →L[ℝ] X →L[ℝ] W :=
      (ContinuousLinearMap.flipₗᵢ ℝ X V W).toContinuousLinearEquiv.toContinuousLinearMap
    let N : X → V →L[ℝ] X →L[ℝ] W := flipMap ∘ fderiv ℝ L
    have hm : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ M y := by
      filter_upwards [hL, hF] with y hy fy
      exact ((ContinuousLinearMap.compL ℝ X V W).contDiff.contDiffAt.comp y hy).clm_comp
        ((ContinuousLinearMap.compL ℝ X X V).flip.contDiff.contDiffAt.comp y
          (fy.fderiv_right (by simp)))
    have hn : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y := by
      filter_upwards [hL] with y hy
      have hflip : ContDiff ℝ ∞ flipMap := ContinuousLinearMap.contDiff _
      have ht := hflip.contDiffAt.comp y (hy.fderiv_right (m := ∞) (by simp))
      exact ht
    have H := (ih h.deriv hm).add (ih h hn)
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply]
    apply (continuousMultilinearCurryRightEquiv' ℝ n X W).symm.continuous.continuousAt.comp
      (f := fun z : P × X => iteratedFDeriv ℝ n
        (fderiv ℝ (fun y => L y (f z.1 (F y)))) z.2)
    apply H.congr
    have he := hL.and (hF.and (cF.eventually h.1))
    filter_upwards [(continuousAt_snd (p := (a,x))).eventually
      (eventually_eventually_nhds.mpr he), (continuousAt_snd (p := (a,x))).eventually hm,
      (continuousAt_snd (p := (a,x))).eventually hn] with z hz mz nz
    have d := hz.self_of_nhds.2.1
    have b := hz.self_of_nhds.2.2 z.1
    have eq : fderiv ℝ (fun y => L y (f z.1 (F y))) =ᶠ[𝓝 z.2]
        (fun y => M y (fderiv ℝ (f z.1) (F y))) + (fun y => N y (f z.1 (F y))) := by
      filter_upwards [hz] with y hy
      exact ((hy.1.differentiableAt (by simp)).hasFDerivAt.clm_apply
        (((hy.2.2 z.1).differentiableAt (by simp)).hasFDerivAt.comp y
          (hy.2.1.differentiableAt (by simp)).hasFDerivAt)).fderiv
    rw [(eq.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds]
    exact (iteratedFDeriv_add_apply
      ((mz.clm_apply ((b.fderiv_right (m := ∞) (by simp)).comp _ d)).of_le (by simp))
      ((nz.clm_apply (b.comp _ d)).of_le (by simp))).symm

lemma Joint.weighted {F : X → X} (h : Joint f (F x))
    (hF : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ F y)
    {L : X → V →L[ℝ] W} (hL : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ L y) :
    Joint (fun a y => L y (f a (F y))) x := by
  refine ⟨?_, fun n => joint_weighted_order n hF h hL⟩
  filter_upwards [hF, hL, hF.self_of_nhds.continuousAt.eventually h.1] with y hy ly fy a
  exact ly.clm_apply ((fy a).comp _ hy)

lemma joint_zero : Joint (fun _ : P => fun _ : X => (0 : V)) x := by
  refine ⟨Eventually.of_forall fun _ _ => contDiffAt_const, fun n a => ?_⟩
  exact ((contDiff_const (𝕜 := ℝ) (n := ∞) (c := (0 : V)) (E := X)).continuous_iteratedFDeriv
    (m := n) (by simp)).comp continuous_snd |>.continuousAt
end Joint

def matrixAction (R : Type) [Fintype R] :
    (R → R → ℂ) →L[ℝ] (R → ℂ) →L[ℝ] (R → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun m => ((Matrix.of m).mulVecLin.toContinuousLinearMap).restrictScalars ℝ
    map_add' := by
      intro m n
      ext v : 1
      exact Matrix.add_mulVec (Matrix.of m) (Matrix.of n) v
    map_smul' := by
      intro c m
      ext v : 1
      exact Matrix.smul_mulVec c (Matrix.of m) v }

lemma joint_change {P : Type} [TopologicalSpace P] {B : Transitions A R} (hB : IsBundle B)
    {i j : A.I} {x : A.X} (hx : x ∈ overlap A i j)
    {f : P → A.X → R → ℂ} (hf : Joint f (change A i j x)) :
    Joint (fun a y => (B j i ((A.chart i).symm y)).mulVec (f a (change A i j y))) x := by
  have ho := (overlap A i j).isOpen.eventually_mem hx
  apply hf.weighted (ho.mono fun y hy => smoothChange i j y hy)
    (L := fun y => matrixAction R (fun r s => B j i ((A.chart i).symm y) r s))
  filter_upwards [ho] with y hy
  apply (matrixAction R).contDiff.contDiffAt.comp y
  apply contDiffAt_pi.mpr
  intro r
  apply contDiffAt_pi.mpr
  intro s
  have h := hB.2.2 j i ((A.chart i).symm y) hy.2 ((A.chart i).map_target hy.1) r s
  have he : change A i j y = A.chart j ((A.chart i).symm y) := rfl
  rw [← he] at h
  apply (h.comp _ (smoothChange i j y hy)).congr_of_eventuallyEq
  filter_upwards [(overlap A i j).isOpen.eventually_mem hy] with z hz
  change _ = B j i ((A.chart j).symm (A.chart j ((A.chart i).symm z))) r s
  rw [(A.chart j).left_inv (show (A.chart i).symm z ∈ (A.chart j).source from hz.2)]

section Charts
variable {P : Type} [TopologicalSpace P] {B : Transitions A R} {K : Compacts A.M}
  {u : P → step B K}

omit [DecidableEq R] in
lemma continuous_step_of_joint
    (h : ∀ i x, x ∈ (A.chart i).target →
      Joint (fun a => localColumn (u a).val.val i) x) : Continuous u := by
  simp only [continuous_iInf_rng, continuous_induced_rng]
  intro i L hL n
  apply ContinuousMap.continuous_of_continuous_uncurry
  rw [continuous_iff_continuousAt]
  rintro ⟨a,y⟩
  exact Tendsto.comp ((h i y.val (hL y.property)).2 n a)
    ((continuousAt_fst (p := (a,y))).prodMk_nhds
      (continuous_subtype_val.comp continuous_snd).continuousAt)

omit [DecidableEq R] in
lemma joint_of_jets {i : A.I} (h : ∀ L hL n, Continuous (jet B K i L hL n ∘ u))
    {x : A.X} (hx : x ∈ (A.chart i).target) :
    Joint (fun a => localColumn (u a).val.val i) x := by
  refine ⟨((A.chart i).open_target.eventually_mem hx).mono fun y hy a =>
    (u a).val.property.2.1 i y hy, fun n a => ?_⟩
  obtain ⟨D,hD,hxD,hd⟩ := exists_compact_subset (A.chart i).open_target hx
  have hs : Prod.snd ⁻¹' D ∈ 𝓝 (a,x) :=
    continuousAt_snd.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp hxD)
  apply ContinuousWithinAt.continuousAt _ hs
  rw [continuousWithinAt_iff_continuousAt_domRestrict _ (mem_of_mem_nhds hs)]
  let t : (Prod.snd ⁻¹' D : Set (P × A.X)) → D := fun z => ⟨z.val.2,z.property⟩
  have ht : Continuous t := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  exact ((h ⟨D,hD⟩ hd n).comp (continuous_fst.comp continuous_subtype_val)).continuousAt.eval
    ht.continuousAt

lemma joint_cover (hB : IsBundle B) {S : Set A.I}
    (hc : ∀ p ∈ K, ∃ i ∈ S, p ∈ (A.chart i).source)
    (h : ∀ i ∈ S, ∀ L hL n, Continuous (jet B K i L hL n ∘ u)) :
    Continuous u := by
  apply continuous_step_of_joint
  intro i x hx
  by_cases hp : (A.chart i).symm x ∈ K
  · obtain ⟨j,hj,hp'⟩ := hc _ hp
    have ho : x ∈ overlap A i j := ⟨hx,hp'⟩
    apply (joint_change hB ho (joint_of_jets (h j hj) ((A.chart j).map_source hp'))).congr
    filter_upwards [(overlap A i j).isOpen.eventually_mem ho] with y hy a
    have hy' : (A.chart i).symm y ∈ (A.chart j).source := hy.2
    simp only [localColumn, Function.comp_apply, change, OpenPartialHomeomorph.trans_apply,
      (A.chart j).left_inv hy']
    exact (u a).val.property.2.2.1 j i _ hy' ((A.chart i).map_target hy.1)
  · apply joint_zero.congr
    filter_upwards [((A.chart i).continuousAt_symm hx).preimage_mem_nhds
      (K.isCompact.isClosed.isOpen_compl.mem_nhds hp)] with y hy a
    exact (u a).property _ hy i
end Charts

/-- On a common atlas, any subfamily covering the support compact generates
    the same topology. In particular one can use a finite subcover. -/
theorem atlasIndependence : AtlasIndependence := by
  intro A R _ _ B hb K S hS
  apply le_antisymm
  · exact le_iInf fun i => iInf_le _ i.val
  · let t : TopologicalSpace (step B K) := ⨅ i : S, ⨅ L, ⨅ h, ⨅ n,
      TopologicalSpace.induced (jet B K i.val L h n) inferInstance
    suffices @Continuous _ _ t (stepTopology B K) id by
      exact continuous_id_iff_le.mp this
    apply @joint_cover A R _ _ _ t B K id hb S hS
    intro i hi L hL n
    rw [continuous_iff_le_induced]
    exact iInf_le_of_le (⟨i,hi⟩ : S) <| iInf_le_of_le L <|
      iInf_le_of_le hL <| iInf_le _ n

lemma joint_fixed {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (K : Compacts X) (x : X) :
    Joint (fun f : 𝓓_{K}(X,V) => (f : X → V)) x := by
  refine ⟨Eventually.of_forall fun y f => f.contDiff.contDiffAt, fun n f => ?_⟩
  have h : Continuous (fun z : 𝓓_{K}(X,V) × X =>
      ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ n z.1 z.2) :=
    ((ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ n).continuous.comp continuous_fst).eval continuous_snd
  simpa only [ContDiffMapSupportedIn.structureMapCLM_top_apply] using h.continuousAt (x := (f,x))

open scoped Classical in
def extend (B : Transitions A R) (j : A.I) (f : A.X → R → ℂ) : Columns A R :=
  fun i p => if p ∈ (A.chart i).source ∧ p ∈ (A.chart j).source
    then (B j i p).mulVec (f (A.chart j p)) else 0

section Extend
variable {B : Transitions A R} {j i : A.I} {f : A.X → R → ℂ} {K : Compacts A.X}

omit [DecidableEq R] in
lemma extend_support (h : ∀ x, x ∉ K → f x = 0) {p : A.M}
    (hp : p ∉ (A.chart j).symm '' (K : Set A.X)) (i : A.I) :
    extend B j f i p = 0 := by
  unfold extend
  split
  next ht =>
    rw [h _ (fun hx => hp ⟨_, hx, (A.chart j).left_inv ht.2⟩), Matrix.mulVec_zero]
  next => rfl

lemma extend_joint {P : Type} [TopologicalSpace P] {v : P → A.X → R → ℂ}
    (hb : IsBundle B) (hk : (K : Set A.X) ⊆ (A.chart j).target)
    (hs : ∀ a x, x ∉ K → v a x = 0) (hv : ∀ y, Joint v y)
    {x : A.X} (hx : x ∈ (A.chart i).target) :
    Joint (fun a => localColumn (extend B j (v a)) i) x := by
  by_cases h : (A.chart i).symm x ∈ (A.chart j).source
  · have ho : x ∈ overlap A i j := ⟨hx,h⟩
    apply (joint_change hb ho (hv _)).congr
    filter_upwards [(overlap A i j).isOpen.eventually_mem ho] with y hy a
    exact ite_eq_left (And.intro ((A.chart i).map_target hy.1)
      (show (A.chart i).symm y ∈ (A.chart j).source from hy.2))
  · have hc := K.isCompact.image_of_continuousOn ((A.chart j).continuousOn_symm.mono hk)
    have hp : (A.chart i).symm x ∉ (A.chart j).symm '' (K : Set A.X) := by
      rintro ⟨z,hz,e⟩
      exact h (e ▸ (A.chart j).map_target (hk hz))
    apply joint_zero.congr
    filter_upwards [((A.chart i).continuousAt_symm hx).preimage_mem_nhds
      (hc.isClosed.isOpen_compl.mem_nhds hp)] with y hy a
    exact extend_support (hs a) hy i

lemma extend_mem (hb : IsBundle B) (hk : (K : Set A.X) ⊆ (A.chart j).target)
    (hs : ∀ x, x ∉ K → f x = 0) (hf : ContDiff ℝ ∞ f) :
    extend B j f ∈ tests B := by
  refine ⟨fun i p hp => ?_, fun i x hx => ?_, fun i k p hi hkp => ?_,
    ⟨_, K.isCompact.image_of_continuousOn ((A.chart j).continuousOn_symm.mono hk)⟩,
    fun _ hp => extend_support hs hp⟩
  · simp [extend, hp]
  · let v : 𝓓_{K}(A.X,R → ℂ) := ⟨f,hf,fun x hx => hs x hx⟩
    exact (extend_joint hb hk (fun a x hx => a.zero_on_compl hx)
      (joint_fixed K) hx).1.self_of_nhds v
  · by_cases hj : p ∈ (A.chart j).source
    · simp [extend, hi, hj, hkp, Matrix.mulVec_mulVec, hb.2.1 j i k p hj hi hkp]
    · simp [extend, hj]
end Extend

theorem extension : Extension := by
  intro A R _ _ B hb j U hu
  let D := dualDensity B
  have hd : IsBundle D := cocycle B hb
  let T : Local U R → tests D := fun ψ =>
    ⟨extend D j ψ, extend_mem (K := ⟨tsupport ψ,ψ.hasCompactSupport⟩) hd
      (ψ.tsupport_subset.trans hu) (fun x hx => image_eq_zero_of_notMem_tsupport hx) ψ.contDiff⟩
  let : ContinuousSMul ℝ (tests D) := ⟨by
    have h := (Complex.continuous_ofReal.comp
      (continuous_fst : Continuous (Prod.fst : ℝ × tests D → ℝ))).smul continuous_snd
    exact h.congr fun p => Complex.coe_smul p.1 p.2⟩
  have ha : ∀ f g, T (f + g) = T f + T g := by
    intro f g
    apply Subtype.ext
    funext i p
    change extend D j _ i p = extend D j f i p + extend D j g i p
    simp only [extend]
    split <;> simp [Matrix.mulVec_add]
  have hm : ∀ (c : ℂ) f, T (c • f) = c • T f := by
    intro c f
    apply Subtype.ext
    funext i p
    change extend D j _ i p = c • extend D j f i p
    simp only [extend]
    split <;> simp [Matrix.mulVec_smul]
  have hc : ∀ (K : Compacts A.X) (hk : (K : Set A.X) ⊆ U),
      Continuous (T ∘ TestFunction.ofSupportedIn hk) := by
    intro K hk
    let C : Compacts A.M := ⟨(A.chart j).symm '' (K : Set A.X),
      K.isCompact.image_of_continuousOn ((A.chart j).continuousOn_symm.mono (hk.trans hu))⟩
    let u : 𝓓_{K}(A.X,R → ℂ) → step D C := fun f =>
      ⟨T (TestFunction.ofSupportedIn hk f),
       fun p hp => extend_support (fun x hx => f.zero_on_compl hx) hp⟩
    have h : Continuous u := continuous_step_of_joint fun i _ hx =>
      extend_joint hd (hk.trans hu) (fun f x h => f.zero_on_compl h) (joint_fixed K) hx
    have hi : Continuous (step D C).subtype := by
      rw [continuous_iff_coinduced_le]
      exact le_sInf fun t ht => ht.1 C
    exact hi.comp h
  refine ⟨TestFunction.mkCLM ℂ T ha hm hc, fun ψ p => ?_⟩
  change (p ∈ (A.chart j).source → extend D j ψ j p = _) ∧
    (p ∉ (A.chart j).source → ∀ i, extend D j ψ i p = 0)
  constructor
  · intro hp
    simp [extend,hp,hd.1 j p hp]
  · intro hp i
    simp [extend,hp]

/-- On a fixed support, controlling the jets on the compact controls their
    global sup norms since every derivative vanishes off the compact. -/
lemma continuous_fixed {P X V : Type} [TopologicalSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Compacts X} {u : P → 𝓓_{K}(X,V)}
    (h : ∀ x, Joint (fun a => (u a : X → V)) x) : Continuous u := by
  rw [ContDiffMapSupportedIn.continuous_iff_comp]
  intro n
  let J : P → C(↥K, X [×n]→L[ℝ] V) := fun a =>
    ⟨fun y => iteratedFDeriv ℝ n (u a) y.val,
      ((u a).contDiff.continuous_iteratedFDeriv (by simp)).comp continuous_subtype_val⟩
  have hj : Continuous J := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    rw [continuous_iff_continuousAt]
    rintro ⟨a,y⟩
    exact Tendsto.comp ((h y.val).2 n a) ((continuousAt_fst (p := (a,y))).prodMk_nhds
      (continuous_subtype_val.comp continuous_snd).continuousAt)
  rw [continuous_iff_continuousAt]
  intro a
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ht : Tendsto J (𝓝 a) (𝓝 (J a)) := hj.continuousAt
  filter_upwards [ht (Metric.ball_mem_nhds (J a) hε)] with b hb
  change dist (J b) (J a) < ε at hb
  apply lt_of_le_of_lt _ hb
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro x
  simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
  by_cases hx : x ∈ K
  · exact (ContinuousMap.dist_le (f := J b) (g := J a) (C := dist (J b) (J a)) dist_nonneg).mp le_rfl (⟨x,hx⟩ : K)
  · rw [(u b).iteratedFDeriv_zero_on_compl hx, (u a).iteratedFDeriv_zero_on_compl hx,
      dist_self]
    exact dist_nonneg

open scoped Classical in
def pull (D : Transitions A R) (i j : A.I) (f : A.X → R → ℂ) (x : A.X) : R → ℂ :=
  if x ∈ overlap A i j then (D j i ((A.chart i).symm x)).mulVec (f (change A i j x)) else 0

section Pull
variable {D : Transitions A R} {i j : A.I} {K : Compacts A.X}
def moved (hk : (K : Set A.X) ⊆ overlap A j i) : Compacts A.X :=
  ⟨change A j i '' (K : Set A.X),
    K.isCompact.image_of_continuousOn ((change A j i).continuousOn.mono hk)⟩

lemma moved_sub (hk : (K : Set A.X) ⊆ overlap A j i) :
    (moved hk : Set A.X) ⊆ overlap A i j := by
  rintro x ⟨y,hy,rfl⟩
  exact (change A j i).map_source (hk hy)

omit [DecidableEq R] in
lemma pull_support (hk : (K : Set A.X) ⊆ overlap A j i) {f : A.X → R → ℂ}
    (hs : ∀ y, y ∉ K → f y = 0) (x : A.X) (hx : x ∉ moved hk) :
    pull D i j f x = 0 := by
  unfold pull
  split
  next ht =>
    rw [hs _ (fun hy => hx ⟨_, hy, (change A i j).left_inv ht⟩), Matrix.mulVec_zero]
  next => rfl

lemma joint_pull (hb : IsBundle D) (hk : (K : Set A.X) ⊆ overlap A j i) (x : A.X) :
    Joint (fun f : 𝓓_{K}(A.X,R → ℂ) => pull D i j f) x := by
  by_cases hx : x ∈ overlap A i j
  · apply (joint_change hb hx (joint_fixed K _)).congr
    filter_upwards [(overlap A i j).isOpen.eventually_mem hx] with y hy a
    exact ite_eq_left (show y ∈ overlap A i j from hy)
  · apply joint_zero.congr
    filter_upwards [(moved hk).isCompact.isClosed.isOpen_compl.mem_nhds
      (show x ∉ moved hk from fun h => hx (moved_sub hk h))] with y hy a
    exact pull_support hk (fun z hz => a.zero_on_compl hz) y hy

def pullFixed (hb : IsBundle D) (hk : (K : Set A.X) ⊆ overlap A j i)
    (f : 𝓓_{K}(A.X,R → ℂ)) : 𝓓_{moved hk}(A.X,R → ℂ) :=
  ⟨pull D i j f, contDiff_iff_contDiffAt.mpr fun x => (joint_pull hb hk x).1.self_of_nhds f,
    fun x hx => pull_support hk (fun _ hz => f.zero_on_compl hz) x hx⟩

def pullTest (hb : IsBundle D) (i j : A.I) (f : Local (overlap A j i) R) :
    Local (overlap A i j) R :=
  let K : Compacts A.X := ⟨tsupport f, f.hasCompactSupport⟩
  let hk : (K : Set A.X) ⊆ overlap A j i := f.tsupport_subset
  TestFunction.ofSupportedIn (moved_sub hk) (pullFixed hb hk
    ⟨f,f.contDiff,fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩)

def pullCLM (hb : IsBundle D) (i j : A.I) :
    Local (overlap A j i) R →L[ℂ] Local (overlap A i j) R := by
  refine TestFunction.mkCLM ℂ (pullTest hb i j) ?_ ?_ ?_
  · intro f g
    apply TestFunction.ext
    intro x
    change pull D i j (⇑(f+g)) x = pull D i j f x + pull D i j g x
    unfold pull
    split <;> simp [Matrix.mulVec_add]
  · intro c f
    apply TestFunction.ext
    intro x
    change pull D i j (⇑(c • f)) x = c • pull D i j f x
    unfold pull
    split <;> simp [Matrix.mulVec_smul]
  · intro K hk
    have hc : Continuous (pullFixed hb hk) := continuous_fixed (joint_pull hb hk)
    exact (TestFunction.continuous_ofSupportedIn (moved_sub hk)).comp hc

lemma pull_eq (hb : IsBundle D) (f : Local (overlap A j i) R) {x : A.X}
    (hx : x ∈ overlap A i j) : pullCLM hb i j f x =
      (D j i ((A.chart i).symm x)).mulVec (f (change A i j x)) :=
  ite_eq_left hx

lemma pull_inverse (hb : IsBundle D) (i j : A.I) :
    Function.LeftInverse (pullCLM hb j i) (pullCLM hb i j) := by
  intro f
  apply TestFunction.ext
  intro y
  by_cases hy : y ∈ overlap A j i
  · have hx : change A j i y ∈ overlap A i j := (change A j i).map_source hy
    rw [pull_eq hb _ hy, pull_eq hb _ hx]
    have he : change A i j (change A j i y) = y := (change A j i).left_inv hy
    have hp : (A.chart j).symm y ∈ (A.chart i).source := hy.2
    have ep : (A.chart i).symm (change A j i y) = (A.chart j).symm y :=
      (A.chart i).left_inv hp
    have hj := (A.chart j).map_target (show y ∈ (A.chart j).target from hy.1)
    rw [he, ep, Matrix.mulVec_mulVec, hb.2.1 j i j _ hj hp hj, hb.1 j _ hj, Matrix.one_mulVec]
  · rw [(pullCLM hb j i _).zero_on_compl hy, f.zero_on_compl hy]
end Pull

theorem coordinateChange : CoordinateChange := by
  intro A R _ _ B hb i j
  have hd := cocycle B hb
  let L : Local (overlap A j i) R ≃L[ℂ] Local (overlap A i j) R :=
    { (pullCLM hd i j).toLinearMap with
      invFun := pullCLM hd j i
      left_inv := pull_inverse hd i j
      right_inv := pull_inverse hd j i
      continuous_toFun := (pullCLM hd i j).continuous
      continuous_invFun := (pullCLM hd j i).continuous }
  exact ⟨L, fun ψ _ hx => pull_eq hd ψ hx, fun φ _ hx => pull_eq hd φ hx⟩

end JointAnalysis.AN11.FrameChange
