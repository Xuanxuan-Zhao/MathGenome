import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.KernelPairing
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.TestComparison
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.FrameChange

noncomputable section
open TopologicalSpace JointAnalysis.AN07 JointAnalysis.AN11.FrameChange Filter
open scoped ContDiff Topology
namespace JointExpansions.AN19.KernelPairing
set_option maxHeartbeats 800000

variable {n m : ℕ} {U : Opens (E n)} {V : Opens (E m)}

lemma split_concat (x : E n) (y : E m) : splitCoords n m (concat x y) = (x,y) := by
  apply Prod.ext
  · ext i
    change Fin.append (fun j => x j) (fun j => y j) (i.castAdd m) = x i
    simp
  · ext i
    change Fin.append (fun j => x j) (fun j => y j) (Fin.natAdd n i) = y i
    simp

theorem euclidean : EuclideanSpec := by
  intro n m U V B
  rw [Separate, (JointAnalysis.AN11.D04_01.euclidean n m U V).1 B]
  apply existsUnique_congr
  intro K
  constructor
  · intro h v u φ he
    apply h v u φ
    intro z
    have eq : concat (splitCoords n m z).1 (splitCoords n m z).2 = z :=
      (splitCoords n m).injective (split_concat _ _)
    exact (congrArg φ eq.symm).trans (he _ _)
  · intro h v u φ he
    apply h v u φ
    intro x y
    rw [he, split_concat]

def flatten : RectangleTest U V →L[ℂ] TestSpace (productOpen U V) :=
  pullTest ℂ (splitCoords n m) (fun _ h => h)

def expand : TestSpace (productOpen U V) →L[ℂ] RectangleTest U V :=
  pullTest ℂ (splitCoords n m).symm (fun z h => by
    change splitCoords n m ((splitCoords n m).symm z) ∈ rectangle U V at h
    rwa [ContinuousLinearEquiv.apply_symm_apply] at h)

lemma expand_flatten (φ : RectangleTest U V) : expand (flatten φ) = φ := by
  exact TestFunction.ext fun z => congrArg φ ((splitCoords n m).apply_symm_apply z)

lemma rectangle_ext (K L : RectangleTest U V →L[ℂ] ℂ)
    (h : ∀ v u, K (productTest v u) = L (productTest v u)) : K = L := by
  have e : K.comp expand = L.comp expand := by
    apply kernelUniqueness n m U V
    intro v u φ he
    have ht : expand φ = productTest v u := by
      apply TestFunction.ext
      intro z
      change φ ((splitCoords n m).symm z) = v z.1 * u z.2
      rw [he, ContinuousLinearEquiv.apply_symm_apply]
    change K (expand φ) = L (expand φ)
    rw [ht, h]
  apply ContinuousLinearMap.ext
  intro φ
  simpa only [ContinuousLinearMap.comp_apply, expand_flatten] using
    DFunLike.congr_fun e (flatten φ)

theorem rectangleForms : RectangleSpec := by
  intro n m U V B
  rw [Separate, (JointAnalysis.AN11.D04_01.euclidean n m U V).1 B]
  constructor
  · rintro ⟨K,hK,_⟩
    have h : ∀ v u, B v u = (K.comp flatten) (productTest v u) :=
      fun v u => hK v u _ (fun _ => rfl)
    exact ⟨_,h,fun L hl => rectangle_ext _ _ fun v u => (hl v u).symm.trans (h v u)⟩
  · rintro ⟨K,hK,_⟩
    have h : JointAnalysis.AN07.Expected.Represents (fun v u => B v u) (K.comp expand) := by
      intro v u φ he
      change B v u = _
      rw [hK, ContinuousLinearMap.comp_apply]
      congr 1
      apply TestFunction.ext
      intro z
      change v z.1 * u z.2 = φ ((splitCoords n m).symm z)
      rw [he, ContinuousLinearEquiv.apply_symm_apply]
    exact ⟨_,h,fun L hl => kernelUniqueness n m U V _ _ fun v u φ he =>
      (hl v u φ he).symm.trans (h v u φ he)⟩

section Transport
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {W T : Opens Z}

lemma transport (e : OpenPartialHomeomorph Z Z) (hs : e.source ⊆ T)
    (ht : (W : Set Z) ⊆ e.target)
    (he : ContDiffOn ℝ ∞ e e.source) (w : Z → ℂ) (hw : ContDiffOn ℝ ∞ w e.source) :
    ∃ A : TestFunction W ℂ ⊤ →L[ℂ] TestFunction T ℂ ⊤,
      ∀ f, ⇑(A f) = e.source.indicator (fun x => w x * f (e x)) := by
  let P := fun (f : Z → ℂ) => e.source.indicator (fun x => w x * f (e x))
  have stage (K : Compacts Z) (hk : (K : Set Z) ⊆ W) :
      ∃ A : ContDiffMapSupportedIn Z ℂ ⊤ K →L[ℂ] TestFunction T ℂ ⊤,
        ∀ f, ⇑(A f) = P f := by
    let L : Compacts Z := ⟨e.symm '' (K : Set Z),
      K.isCompact.image_of_continuousOn (e.symm.continuousOn.mono (hk.trans ht))⟩
    have sub : (L : Set Z) ⊆ e.source := by
      rintro _ ⟨x,hx,rfl⟩
      exact e.map_target (ht (hk hx))
    have zero (f : ContDiffMapSupportedIn Z ℂ ⊤ K) (x : Z) (hx : x ∉ L) : P f x = 0 := by
      by_cases h : x ∈ e.source
      · rw [show P f x = _ from Set.indicator_of_mem h _, f.zero_on_compl
          (show e x ∉ (K : Set Z) from fun hy => hx ⟨_,hy,e.left_inv h⟩), Pi.zero_apply,mul_zero]
      · exact Set.indicator_of_notMem h _
    have hj (x : Z) : Joint (fun f : ContDiffMapSupportedIn Z ℂ ⊤ K => P f) x := by
      by_cases h : x ∈ e.source
      · let M := (ContinuousLinearMap.mul ℝ ℂ)
        have hM : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ (fun z => M (w z)) y :=
          (e.open_source.eventually_mem h).mono fun y hy =>
            M.contDiff.contDiffAt.comp y (hw.contDiffAt (e.open_source.mem_nhds hy))
        have hE : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ e y :=
          (e.open_source.eventually_mem h).mono fun y hy =>
            he.contDiffAt (e.open_source.mem_nhds hy)
        apply ((joint_fixed (V := ℂ) K (e x)).weighted hE hM).congr
        filter_upwards [e.open_source.eventually_mem h] with y hy f
        exact Set.indicator_of_mem hy _
      · apply joint_zero.congr
        filter_upwards [L.isCompact.isClosed.isOpen_compl.mem_nhds
          (show x ∉ L from fun hx => h (sub hx))] with y hy f
        exact zero f y hy
    let A : ContDiffMapSupportedIn Z ℂ ⊤ K →ₗ[ℂ] ContDiffMapSupportedIn Z ℂ ⊤ L :=
      { toFun := fun f => ⟨P f,contDiff_iff_contDiffAt.mpr fun x => (hj x).1.self_of_nhds f,zero f⟩
        map_add' := by
          intro f g
          apply ContDiffMapSupportedIn.ext
          intro x
          change P (⇑(f+g)) x = P f x + P g x
          by_cases hx : x ∈ e.source <;> simp [P,hx,mul_add]
        map_smul' := by
          intro c f
          apply ContDiffMapSupportedIn.ext
          intro x
          change P (⇑(c • f)) x = c * P f x
          by_cases hx : x ∈ e.source <;> simp [P,hx,mul_left_comm] }
    exact ⟨(TestFunction.ofSupportedInCLM ℂ (sub.trans hs)).comp
      (⟨A,continuous_fixed hj⟩ : ContDiffMapSupportedIn Z ℂ ⊤ K →L[ℂ]
        ContDiffMapSupportedIn Z ℂ ⊤ L), fun _ => rfl⟩
  choose A hA using stage
  have ex (f : TestFunction W ℂ ⊤) : ∃ g : TestFunction T ℂ ⊤, ⇑g = P f := by
    let K : Compacts Z := ⟨tsupport f,f.hasCompactSupport⟩
    let g : ContDiffMapSupportedIn Z ℂ ⊤ K :=
      ⟨f,f.contDiff,fun _ hx => image_eq_zero_of_notMem_tsupport hx⟩
    exact ⟨_, hA K f.tsupport_subset g⟩
  choose B hB using ex
  refine ⟨TestFunction.limitCLM ℂ B A ?_,hB⟩
  intro K hk f
  exact TestFunction.ext fun x => congrFun ((hB _).trans (hA K hk f).symm) x

end Transport

variable {p q : ℕ} {X : SmoothAtlas n} {Y : SmoothAtlas m}
  {D : FrameBundle Y q} {R : FrameBundle X p}

abbrev tr (X : SmoothAtlas n) (i k : X.Index) := (X.chart k).symm.trans (X.chart i)
abbrev ov (X : SmoothAtlas n) (i k : X.Index) : Opens (E n) :=
  ⟨overlap X i k, (tr X i k).open_source⟩

lemma jac_inv {i k : X.Index} {x : E n} (hx : x ∈ overlap X i k) :
    absJacobian (transition X k i) (transition X i k x) *
      absJacobian (transition X i k) x = 1 := by
  have hy : transition X i k x ∈ overlap X k i := (tr X i k).map_source hx
  have he : transition X k i ∘ transition X i k =ᶠ[𝓝 x] id :=
    ((tr X i k).open_source.eventually_mem hx).mono fun _ h => (tr X i k).left_inv h
  have hc := fderiv_comp x (g := transition X k i) (f := transition X i k)
    (((X.smooth k i).contDiffAt ((ov X k i).isOpen.mem_nhds hy)).differentiableAt (by simp))
    (((X.smooth i k).contDiffAt ((ov X i k).isOpen.mem_nhds hx)).differentiableAt (by simp))
  rw [he.fderiv_eq, fderiv_id] at hc
  unfold absJacobian
  rw [← abs_mul, ← LinearMap.det_comp]
  change |LinearMap.det (ContinuousLinearMap.comp _ _).toLinearMap| = _
  rw [← hc]
  simp

lemma smoothOut (R : FrameBundle X p) (i k : X.Index) (a c : Fin p) :
    ContDiffOn ℝ ∞ (outWeight R i k a c) (overlap X i k) := by
  apply (R.smooth i k a c).mul
  intro x hx
  have hn : LinearMap.det (fderiv ℝ (transition X i k) x).toLinearMap ≠ 0 := by
    intro h
    have hh := jac_inv hx
    simp [absJacobian,h] at hh
  have h : ContDiffAt ℝ ∞ (transition X i k) x :=
    (X.smooth i k).contDiffAt ((ov X i k).isOpen.mem_nhds hx)
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((smoothDet (h.fderiv_right (m := ∞) (by simp))).abs hn)).contDiffWithinAt

lemma smoothIn (D : FrameBundle Y q) (j l : Y.Index) (b d : Fin q) :
    ContDiffOn ℝ ∞ (inWeight D j l b d) (overlap Y j l) :=
  (D.smooth l j d b).comp (Y.smooth j l) (fun _ h => (tr Y j l).map_source h)

theorem half : HalfSpec := by
  intro n m p q X Y D H R G hD hR i j k l a b c d x y hx hy
  have hi := hR k i (transition X i k x) ((tr X i k).map_source hx)
  have he : transition X k i (transition X i k x) = x := (tr X i k).left_inv hx
  rw [he] at hi
  have hr : Real.sqrt (absJacobian (transition X k i) (transition X i k x)) *
      absJacobian (transition X i k) x = Real.sqrt (absJacobian (transition X i k) x) := by
    have hJ : 0 ≤ absJacobian (transition X i k) x := abs_nonneg _
    conv_lhs => rhs; rw [← Real.mul_self_sqrt hJ]
    rw [← mul_assoc, ← Real.sqrt_mul (show 0 ≤ absJacobian (transition X k i) (transition X i k x) from abs_nonneg _), jac_inv hx, Real.sqrt_one, one_mul]
  unfold outWeight inWeight
  rw [hi,hD j l y hy,Real.sqrt_mul (show 0 ≤ absJacobian (transition X i k) x from abs_nonneg _)]
  simp only [Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  have ec := congrArg Complex.ofReal hr
  rw [Complex.ofReal_mul] at ec
  rw [← ec]
  ring

lemma tensor_change {i k : X.Index} {j l : Y.Index} {a c : Fin p} {b d : Fin q}
    {v : E n → ℂ} {u : E m → ℂ} {w : E n → ℂ} {t : E m → ℂ}
    (hw : w = (overlap X i k).indicator (fun x =>
      outWeight R i k a c x * v (transition X i k x)))
    (ht : t = (overlap Y j l).indicator (fun y =>
      inWeight D j l b d y * u (transition Y j l y))) :
    (fun z : E n × E m => w z.1 * t z.2) =
      (overlap X i k ×ˢ overlap Y j l).indicator (fun z =>
        R.S i k z.1 a c * D.S l j (transition Y j l z.2) d b *
        (v (transition X i k z.1) * u (transition Y j l z.2)) *
        (absJacobian (transition X i k) z.1 : ℂ)) := by
  funext z
  rw [hw,ht]
  by_cases hx : z.1 ∈ overlap X i k <;> by_cases hy : z.2 ∈ overlap Y j l <;>
    simp [Set.indicator, Set.mem_prod,hx,hy,outWeight,inWeight]
  ring

abbrev LocalKernels (X : SmoothAtlas n) (Y : SmoothAtlas m) (p q : ℕ) :=
  (i : X.Index) → (j : Y.Index) → Fin p → Fin q →
    RectangleTest (patch X i) (patch Y j) →L[ℂ] ℂ

variable {B : LocalForms (X := X) (Y := Y) (p := p) (q := q)}

lemma compatible_of_kernel (K : BundleKernel D R)
    (h : ∀ i j a b v u, B i j a b v u = K.val i j a b (productTest v u)) :
    Compatible D R B := by
  intro i j k l a b v u hv hu w t hw ht
  have hs : tsupport (productTest v u) ⊆ overlap X k i ×ˢ overlap Y l j := by
    apply Set.Subset.trans _ (Set.prod_mono hv hu)
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro z hz
    change v z.1 * u z.2 ≠ 0 at hz
    exact ⟨subset_tsupport v (left_ne_zero_of_mul hz),subset_tsupport u (right_ne_zero_of_mul hz)⟩
  obtain ⟨ψ,hψ,eq⟩ := K.glue i j k l a b _ hs
  rw [h,eq]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [h]
  exact congrArg (K.val k l c d) (TestFunction.ext fun z =>
    congrFun ((hψ c d).trans (tensor_change (hw c) (ht d)).symm) z)

lemma movePair (D : FrameBundle Y q) (R : FrameBundle X p)
    (i : X.Index) (j : Y.Index) (k : X.Index) (l : Y.Index)
    (a : Fin p) (b : Fin q) (c : Fin p) (d : Fin q) :
    ∃ A : RectangleTest (ov X k i) (ov Y l j) →L[ℂ] RectangleTest (patch X k) (patch Y l),
      ∀ φ, ⇑(A φ) = (overlap X i k ×ˢ overlap Y j l).indicator (fun z =>
        R.S i k z.1 a c * D.S l j (transition Y j l z.2) d b *
        φ (transition X i k z.1, transition Y j l z.2) *
        (absJacobian (transition X i k) z.1 : ℂ)) := by
  let e := (tr X i k).prod (tr Y j l)
  have he : ContDiffOn ℝ ∞ e e.source :=
    ((X.smooth i k).comp contDiffOn_fst (fun _ h => h.1)).prodMk
      ((Y.smooth j l).comp contDiffOn_snd (fun _ h => h.2))
  let w := fun z : E n × E m => outWeight R i k a c z.1 * inWeight D j l b d z.2
  have hw : ContDiffOn ℝ ∞ w e.source :=
    ((smoothOut R i k a c).comp contDiffOn_fst (fun _ h => h.1)).mul
      ((smoothIn D j l b d).comp contDiffOn_snd (fun _ h => h.2))
  obtain ⟨A,hA⟩ := transport (W := rectangle (ov X k i) (ov Y l j))
    (T := rectangle (patch X k) (patch Y l)) e (fun _ h => ⟨h.1.1,h.2.1⟩)
    (fun _ h => h) he w hw
  refine ⟨A, fun φ => (hA φ).trans ?_⟩
  apply congrArg (Set.indicator (overlap X i k ×ˢ overlap Y j l))
  funext z
  change outWeight R i k a c z.1 * inWeight D j l b d z.2 *
    φ (transition X i k z.1, transition Y j l z.2) = _
  unfold outWeight inWeight
  ring

def assemble (D : FrameBundle Y q) (R : FrameBundle X p)
    (L : LocalKernels X Y p q)
    (h : ∀ i j a b v u, B i j a b v u = L i j a b (productTest v u))
    (hc : Compatible D R B) : BundleKernel D R where
  val := L
  glue := by
    intro i j k l a b φ hs
    choose A hA using movePair D R i j k l a b
    let W := ov X k i
    let T := ov Y l j
    let I : RectangleTest W T →L[ℂ] RectangleTest (patch X i) (patch Y j) :=
      pullTest ℂ (ContinuousLinearEquiv.refl ℝ _) (fun _ hz => ⟨hz.1.1,hz.2.1⟩)
    let M := ∑ c, ∑ d, (L k l c d).comp (A c d)
    have eval (f : RectangleTest W T) : M f = ∑ c, ∑ d, L k l c d (A c d f) := by
      simp only [M,sum_apply,ContinuousLinearMap.comp_apply]
    have eq : (L i j a b).comp I = M := by
      apply rectangle_ext
      intro v u
      let v' : TestSpace (patch X i) :=
        ⟨v,v.contDiff,v.hasCompactSupport,fun _ hx => (v.tsupport_subset hx).1⟩
      let u' : TestSpace (patch Y j) :=
        ⟨u,u.contDiff,u.hasCompactSupport,fun _ hx => (u.tsupport_subset hx).1⟩
      choose P hP using fun c => transport (W := W) (T := patch X k) (tr X i k)
        (fun _ hx => hx.1) (fun _ hx => hx) (X.smooth i k) _ (smoothOut R i k a c)
      choose Q hQ using fun d => transport (W := T) (T := patch Y l) (tr Y j l)
        (fun _ hx => hx.1) (fun _ hx => hx) (Y.smooth j l) _ (smoothIn D j l b d)
      have ht := hc i j k l a b v' u' v.tsupport_subset u.tsupport_subset
        (fun c => P c v) (fun d => Q d u) (fun c => hP c v) (fun d => hQ d u)
      rw [eval]
      change L i j a b (productTest v' u') = _
      rw [← h,ht]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      rw [h]
      apply congrArg (L k l c d)
      apply TestFunction.ext
      intro z
      exact congrFun ((tensor_change (R := R) (D := D) (i := i) (k := k) (j := j) (l := l)
        (a := a) (c := c) (b := b) (d := d) (v := v) (u := u)
        (hP c v) (hQ d u)).trans (hA c d (productTest v u)).symm) z
    let f : RectangleTest W T := ⟨φ,φ.contDiff,φ.hasCompactSupport,hs⟩
    exact ⟨fun c d => A c d f,fun c d => hA c d f,(DFunLike.congr_fun eq f).trans (eval f)⟩

theorem patched : PatchedSpec := by
  intro n m p q X Y D R B
  constructor
  · rintro ⟨hs,hc⟩
    choose L hL using fun i j a b =>
      ((rectangleForms n m _ _ (B i j a b)).mp (hs i j a b)).exists
    refine ⟨assemble D R L hL hc,hL,?_⟩
    intro K hK
    have e : K.val = L := by
      funext i j a b
      exact rectangle_ext _ _ fun v u => (hK i j a b v u).symm.trans (hL i j a b v u)
    cases K with | mk val glue =>
      change val = L at e
      subst val
      rfl
  · rintro ⟨K,hK,_⟩
    refine ⟨?_,compatible_of_kernel K hK⟩
    intro i j a b
    apply (rectangleForms n m _ _ _).mpr
    exact ⟨K.val i j a b,hK i j a b,fun L hL => rectangle_ext _ _ fun v u =>
      (hL v u).symm.trans (hK i j a b v u)⟩

/-- In the reverse direction every bundle kernel supplies the local forms,
without needing any bilinearity or continuity data from the caller. -/
theorem forms_of_kernel (K : BundleKernel D R) :
    ∃! B : LocalForms (X := X) (Y := Y) (p := p) (q := q),
      (∀ i j a b, Separate (B i j a b)) ∧ Compatible D R B ∧
      ∀ i j a b v u, B i j a b v u = K.val i j a b (productTest v u) := by
  let tensor (U : Opens (E n)) (V : Opens (E m)) :
      TestSpace U →ₗ[ℂ] TestSpace V →ₗ[ℂ] RectangleTest U V :=
    LinearMap.mk₂ ℂ productTest
      (fun _ _ _ => TestFunction.ext fun _ => add_mul _ _ _)
      (fun _ _ _ => TestFunction.ext fun _ => mul_assoc _ _ _)
      (fun _ _ _ => TestFunction.ext fun _ => mul_add _ _ _)
      (fun _ _ _ => TestFunction.ext fun _ => mul_left_comm _ _ _)
  let B : LocalForms (X := X) (Y := Y) (p := p) (q := q) := fun i j a b =>
    (tensor (patch X i) (patch Y j)).compr₂ (K.val i j a b).toLinearMap
  have h : ∀ i j a b v u, B i j a b v u = K.val i j a b (productTest v u) :=
    fun _ _ _ _ _ _ => rfl
  refine ⟨B,⟨?_,compatible_of_kernel K h,h⟩,?_⟩
  · intro i j a b
    apply (rectangleForms n m _ _ _).mpr
    exact ⟨K.val i j a b,h i j a b,fun L hL => rectangle_ext _ _ fun v u =>
      (hL v u).symm.trans (h i j a b v u)⟩
  · intro C hc
    funext i j a b
    exact LinearMap.ext fun v => LinearMap.ext fun u =>
      (hc.2.2 i j a b v u).trans (h i j a b v u).symm

end JointExpansions.AN19.KernelPairing
