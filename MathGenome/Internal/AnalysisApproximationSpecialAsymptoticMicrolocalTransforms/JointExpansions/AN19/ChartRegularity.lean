import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ChartRegularity
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.Deriv.Abs

noncomputable section
open Filter Topology MeasureTheory TopologicalSpace
open scoped ContDiff
namespace JointExpansions.AN19.ChartRegularity
open ChartTransport
variable {n q : ℕ} {A : SmoothAtlas n} {D : FrameBundle A q}
  {i j l : A.Index} {f g : A.Base → ℂ} {K : Kernel (patch A i)} {T : BundleKernel D D}

private lemma vanish (ht : Lifted D i f g K T) (a b : Fin q)
    (φ : RectangleTest (patch A j) (patch A l))
    (h : ∀ z ∈ tsupport φ, ((A.chart j).symm z.1,(A.chart l).symm z.2) ∉
      tsupport f ×ˢ tsupport g) : T.val j l a b φ = 0 := by
  obtain ⟨ψ,e,r⟩ := ht j l a b φ
  rw [r]
  apply Finset.sum_eq_zero
  intro c _
  suffices ψ c c = 0 by rw [this,map_zero]
  ext z
  rw [e]
  by_cases hz : z ∈ overlap A j i ×ˢ overlap A l i
  · rw [Set.indicator_of_mem hz]
    let w := (transition A j i z.1,transition A l i z.2)
    have he : φ w * f ((A.chart j).symm w.1) * g ((A.chart l).symm w.2) = 0 := by
      by_contra hn
      exact h w (subset_tsupport φ (left_ne_zero_of_mul (left_ne_zero_of_mul hn)))
        ⟨subset_tsupport f (right_ne_zero_of_mul (left_ne_zero_of_mul hn)),
         subset_tsupport g (right_ne_zero_of_mul hn)⟩
    rw [he,mul_zero,zero_mul]
    rfl
  exact Set.indicator_of_notMem hz _

private lemma boundedSupport (ht : Lifted D i f g K T) :
    bundleKernelSupport T ⊆ tsupport f ×ˢ tsupport g := by
  intro z hz
  by_contra hn
  obtain ⟨j,hj⟩ := A.cover z.1
  obtain ⟨l,hl⟩ := A.cover z.2
  let e := (A.chart j).prod (A.chart l)
  have hm : z ∈ e.source := ⟨hj,hl⟩
  have ho := ((isClosed_tsupport f).prod (isClosed_tsupport g)).isOpen_compl
  exact hz ⟨j,l,_,hj,hl,e.symm.isOpen_inter_preimage ho,
    ⟨e.map_source hm,by change e.symm (e z) ∉ tsupport f ×ˢ tsupport g; rwa [e.left_inv hm]⟩,
    fun _ h => h.1,fun a b φ hs => vanish ht a b φ fun _ h => (hs h).2⟩

private theorem closedSupport (K : BundleKernel D D) : IsClosed (bundleKernelSupport K) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro z hz
  change ¬ ¬ _ at hz
  obtain ⟨i,j,W,hi,hj,ho,hw,hs,hv⟩ := not_not.mp hz
  have hc : ContinuousAt (fun y : A.Base × A.Base => (A.chart i y.1,A.chart j y.2)) z :=
    ((A.chart i).continuousAt hi |>.comp continuousAt_fst).prodMk_nhds
      ((A.chart j).continuousAt hj |>.comp continuousAt_snd)
  filter_upwards [continuousAt_fst ((A.chart i).open_source.mem_nhds hi),
    continuousAt_snd ((A.chart j).open_source.mem_nhds hj), hc (ho.mem_nhds hw)]
    with y hyi hyj hy
  exact fun hn => hn ⟨i,j,W,hyi,hyj,ho,hy,hs,hv⟩


private lemma rapidZero {U V : Opens (E n)} {L : Kernel U} (h : V ≤ U)
    (he : ∀ φ : KernelTest V, L (extendKernelTest h φ) = 0)
    {x ξ : E n} (hx : x ∈ V) (hn : ξ ≠ 0) : KernelRapidAt L (x,ξ) := by
  have hp (ds : List (E n × E n)) : partials ds (0 : Sym n) = 0 := by
    induction ds with
    | nil => rfl
    | cons v vs ih =>
      change (fun z => fderiv ℝ (partials vs (0 : Sym n)) z v) = _
      rw [ih]
      ext z
      simp
  have hs : IsSymbol (V : Set (E n)) 0 0 := by
    refine ⟨V.isOpen,contDiffOn_const,fun _ _ _ α β => ⟨0,le_rfl,?_⟩⟩
    intros
    simp [mixed,hp]
  refine ⟨V,0,0,(V : Set _) ×ˢ {η | η ≠ 0},
    ⟨0,⟨h,he⟩,hs,0,?_,?_⟩,⟨hx,hn⟩,⟨0,hs⟩,
    ⟨V.isOpen.prod isOpen_ne,fun z hz => ⟨hz.1,hz.2,fun t ht =>
      ⟨hz.1,smul_ne_zero ht.ne' hz.2⟩⟩⟩,?_⟩
  · intro χ _ φ
    simp [kernelPairing,cutoffKernel,inverseFourier]
  · exact ⟨0,contDiffOn_const,fun φ => by simp [kernelPairing]⟩
  · intro s _ C B _ _ _ _ α β
    refine ⟨0,le_rfl,?_⟩
    intros
    simp [mixed,hp]

private lemma outside (ht : Lifted D i f g K T) (p : PuncturedCotangent A)
    (hn : p.val.1 ∉ tsupport f) : BundleRapidAt T p := by
  obtain ⟨j,hj⟩ := A.cover p.val.1
  let e := A.chart j
  let V : Opens (E n) := ⟨_,e.symm.isOpen_inter_preimage (isClosed_tsupport f).isOpen_compl⟩
  have hv : V ≤ patch A j := fun _ h => h.1
  refine ⟨j,hj,fun a b => rapidZero hv ?_ ⟨e.map_source hj,?_⟩ (p.property j hj)⟩
  · intro φ
    apply vanish ht a b
    intro z hz h
    exact (show z.1 ∈ V from (φ.tsupport_subset hz).1).2 h.1
  · change e.symm (e p.val.1) ∉ tsupport f
    rwa [e.left_inv hj]

private abbrev shift (A : SmoothAtlas n) (i j : A.Index) :=
  (A.chart j).symm.trans (A.chart i)

private lemma transDiff {x : E n} (h : x ∈ overlap A i j) :
    ContDiffAt ℝ ∞ (transition A i j) x :=
  (A.smooth i j).contDiffAt ((shift A i j).open_source.mem_nhds h)

private lemma reciprocal {x : E n} (h : x ∈ overlap A i j) :
    absJacobian (transition A j i) (transition A i j x) *
    absJacobian (transition A i j) x = 1 := by
  have he : transition A j i ∘ transition A i j =ᶠ[𝓝 x] id := by
    filter_upwards [(shift A i j).open_source.mem_nhds h] with t ht
    exact (shift A i j).left_inv ht
  have hm : transition A i j x ∈ overlap A j i := (shift A i j).map_source h
  have hd := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((transDiff hm).differentiableAt (by simp))
    ((transDiff h).differentiableAt (by simp)), fderiv_id] at hd
  unfold absJacobian
  rw [← abs_mul, ← LinearMap.det_comp]
  change |LinearMap.det (ContinuousLinearMap.comp _ _).toLinearMap| = _
  rw [hd]
  simp

private lemma smoothJac {x : E n} (h : x ∈ overlap A i j) :
    ContDiffAt ℝ ∞ (absJacobian (transition A i j)) x := by
  classical
  have hn := right_ne_zero_of_mul ((reciprocal h).trans_ne one_ne_zero)
  refine ContDiffAt.abs ?_ (abs_ne_zero.mp hn)
  let b := Module.finBasis ℝ (E n)
  simp_rw [← LinearMap.det_toMatrix b,Matrix.det_apply']
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  generalize (Finset.univ : Finset (Fin (Module.finrank ℝ (E n)))) = s
  induction s using Finset.induction_on with
  | empty => simp [contDiffAt_const]
  | @insert u s hu ih =>
    simp_rw [Finset.prod_insert hu]
    refine ContDiffAt.mul ?_ ih
    simp only [LinearMap.toMatrix_apply]
    exact (b.coord (σ u)).toContinuousLinearMap.contDiff.contDiffAt.comp x
      (((transDiff h).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiffAt_const (c := b u)))

private abbrev base (A : SmoothAtlas n) (j l : A.Index) :=
  ((A.chart j).prod (A.chart l)).symm

private def density (D : FrameBundle A q) (i j l : A.Index) (f g : A.Base → ℂ)
    (k : E n × E n → ℂ) (a b : Fin q) (z : E n × E n) : ℂ :=
  k (transition A i j z.1, transition A i l z.2) *
    (∑ c, D.S j i (transition A i j z.1) a c * D.S i l z.2 c b) *
    f ((A.chart j).symm z.1) * g ((A.chart l).symm z.2) *
    (absJacobian (transition A i l) z.2 : ℂ)

private lemma densitySmooth (hw : Weights A i f g) (a b : Fin q)
    {k : E n × E n → ℂ} {z : E n × E n}
    (hz : z ∈ rectangle (patch A j) (patch A l))
    (hk : ∀ w ∈ kernelDomain (patch A i), base A i i w = base A j l z →
      ContDiffAt ℝ ∞ k w) :
    ContDiffAt ℝ ∞ (density D i j l f g k a b) z := by
  by_cases h : base A j l z ∈ tsupport f ×ˢ tsupport g
  · have hx : z.1 ∈ overlap A i j := ⟨hz.1,hw.2.1 h.1⟩
    have hy : z.2 ∈ overlap A i l := ⟨hz.2,hw.2.2.2.1 h.2⟩
    have hx' : transition A i j z.1 ∈ overlap A j i := (shift A i j).map_source hx
    have hy' : transition A i l z.2 ∈ overlap A l i := (shift A i l).map_source hy
    have hd := hk (transition A i j z.1,transition A i l z.2) ⟨hx'.1,hy'.1⟩
      (Prod.ext ((A.chart i).left_inv hx.2) ((A.chart i).left_inv hy.2))
    have hf := (hw.2.2.2.2.1 j).contDiffAt ((A.chart j).open_target.mem_nhds hz.1)
    have hg := (hw.2.2.2.2.2 l).contDiffAt ((A.chart l).open_target.mem_nhds hz.2)
    unfold density
    refine ((((hd.comp z ((transDiff hx).prodMap' (transDiff hy))).mul ?_).mul
      (hf.comp z contDiffAt_fst)).mul (hg.comp z contDiffAt_snd)).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp _ ((smoothJac hy).comp z contDiffAt_snd))
    apply ContDiffAt.sum
    intro c _
    exact (((D.smooth j i a c).contDiffAt ((shift A j i).open_source.mem_nhds hx')).comp z
      ((transDiff hx).comp z contDiffAt_fst)).mul
        (((D.smooth i l c b).contDiffAt ((shift A i l).open_source.mem_nhds hy)).comp z contDiffAt_snd)
  refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [(base A j l).continuousAt hz
    (((isClosed_tsupport f).prod (isClosed_tsupport g)).isOpen_compl.mem_nhds h)] with w hw'
  by_cases hx : (A.chart j).symm w.1 ∈ tsupport f
  · have hy : (A.chart l).symm w.2 ∉ tsupport g := fun hy => hw' ⟨hx,hy⟩
    simp [density,image_eq_zero_of_notMem_tsupport hy]
  simp [density,image_eq_zero_of_notMem_tsupport hx]

private lemma changePair (i j l : A.Index) (L H : E n × E n → ℂ)
    (hl : ∀ z ∉ overlap A i j ×ˢ overlap A i l, L z = 0)
    (hh : ∀ z ∉ overlap A j i ×ˢ overlap A l i, H z = 0)
    (he : ∀ z ∈ overlap A j i ×ˢ overlap A l i,
      ((absJacobian (transition A j i) z.1 * absJacobian (transition A l i) z.2 : ℝ) : ℂ) *
      L (transition A j i z.1,transition A l i z.2) = H z) :
    (∫ z, L z ∂(volume.prod volume)) = ∫ z, H z ∂(volume.prod volume) := by
  let e := (shift A j i).prod (shift A l i)
  let d := fun z : E n × E n => (fderiv ℝ (transition A j i) z.1).prodMap
    (fderiv ℝ (transition A l i) z.2)
  have hd : ∀ z ∈ e.source, HasFDerivAt e (d z) z := by
    intro z hz
    exact (((transDiff (i := j) (j := i) hz.1).differentiableAt (by simp)).hasFDerivAt.prodMap z
      ((transDiff (i := l) (j := i) hz.2).differentiableAt (by simp)).hasFDerivAt)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.target) hl,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := e.source) hh,
      integral_target_eq_integral_abs_det_fderiv_smul _ hd L]
  apply setIntegral_congr_fun e.open_source.measurableSet
  intro z hz
  dsimp only
  rw [Complex.real_smul]
  have hdet : |(d z).det| = absJacobian (transition A j i) z.1 *
      absJacobian (transition A l i) z.2 := by
    unfold absJacobian
    rw [← abs_mul,← LinearMap.det_prodMap]
    rfl
  rw [hdet]
  exact he z hz

private lemma testIntegral {U : Opens (E n)} (k : E n × E n → ℂ) (ψ : KernelTest U)
    (hc : ∀ z ∈ tsupport ψ, ContDiffAt ℝ ∞ k z) :
    Integrable (fun z => k z * ψ z) (volume.prod volume) := by
  have h : Continuous (fun z => k z * ψ z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport ψ
    · exact (hc z hz).continuousAt.mul ψ.contDiff.continuous.continuousAt
    refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with w hw
    exact (mul_eq_zero_of_right (k w) (image_eq_zero_of_notMem_tsupport hw)).symm
  exact h.integrable_of_hasCompactSupport ψ.hasCompactSupport.mul_left

private lemma represent (hw : Weights A i f g) (ht : Lifted D i f g K T)
    (R : A.Base × A.Base → Prop) (k : E n × E n → ℂ)
    (hk : ∀ z ∈ kernelDomain (patch A i), R (base A i i z) → ContDiffAt ℝ ∞ k z)
    (he : ∀ ψ : KernelTest (patch A i), (∀ z ∈ tsupport ψ, R (base A i i z)) →
      K ψ = kernelPairing k ψ)
    (j l : A.Index) (a b : Fin q) (φ : RectangleTest (patch A j) (patch A l))
    (hφ : ∀ z ∈ tsupport φ, R (base A j l z)) :
    T.val j l a b φ = ∫ z, density D i j l f g k a b z * φ z
      ∂(euclideanVolume n).prod (euclideanVolume n) := by
  obtain ⟨ψ,e,r⟩ := ht j l a b φ
  have hr (c : Fin q) (z) (hz : z ∈ tsupport (ψ c c)) : R (base A i i z) := by
    let C := base A j l '' tsupport φ
    have hc : IsCompact C := φ.hasCompactSupport.image_of_continuousOn
      ((base A j l).continuousOn.mono φ.tsupport_subset)
    have hm : base A i i z ∈ C := by
      by_contra hn
      apply mem_closure_iff_frequently.mp hz
      filter_upwards [(base A i i).continuousAt ((ψ c c).tsupport_subset hz)
        (hc.isClosed.isOpen_compl.mem_nhds hn)] with w hw'
      intro hwz
      change ψ c c w ≠ 0 at hwz
      rw [e] at hwz
      by_cases h : w ∈ overlap A j i ×ˢ overlap A l i
      · rw [Set.indicator_of_mem h] at hwz
        exact hw' ⟨(transition A j i w.1,transition A l i w.2),
          subset_tsupport φ (left_ne_zero_of_mul (left_ne_zero_of_mul
            (right_ne_zero_of_mul (left_ne_zero_of_mul hwz)))),
          Prod.ext ((A.chart j).left_inv h.1.2) ((A.chart l).left_inv h.2.2)⟩
      exact hwz (Set.indicator_of_notMem h _)
    obtain ⟨w,hw',ew⟩ := hm
    rw [← ew]
    exact hφ w hw'
  have hi (c : Fin q) := testIntegral k (ψ c c) fun z hz =>
    hk z ((ψ c c).tsupport_subset hz) (hr c z hz)
  rw [r]
  simp_rw [fun c => he (ψ c c) (hr c),kernelPairing,euclideanVolume]
  rw [← integral_finsetSum _ (fun c _ => hi c)]
  symm
  apply changePair i j l
  · intro z hz
    by_contra hn
    have h := φ.tsupport_subset (subset_tsupport φ (right_ne_zero_of_mul hn))
    have h' := left_ne_zero_of_mul hn
    unfold density at h'
    exact hz ⟨⟨h.1,hw.2.1 (subset_tsupport f
      (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h'))))⟩,
      ⟨h.2,hw.2.2.2.1 (subset_tsupport g (right_ne_zero_of_mul (left_ne_zero_of_mul h')))⟩⟩
  · intro z hz
    apply Finset.sum_eq_zero
    intro c _
    rw [e,Set.indicator_of_notMem hz,mul_zero]
  · intro z hz
    have hx : transition A i j (transition A j i z.1) = z.1 := (shift A j i).left_inv hz.1
    have hy : transition A i l (transition A l i z.2) = z.2 := (shift A l i).left_inv hz.2
    simp only [density,hx,hy,e,Set.indicator_of_mem hz,Complex.ofReal_mul,
      Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    have hj := congrArg Complex.ofReal (reciprocal hz.2)
    rw [Complex.ofReal_mul,Complex.ofReal_one] at hj
    conv_rhs => rw [← one_mul (k z * _),← hj]
    ring

private lemma offDiagonal (hw : Weights A i f g) (ht : Lifted D i f g K T)
    (h : SmoothOffDiagonal K) : BundleSmoothOffDiagonal T := by
  obtain ⟨k,hk,he⟩ := h
  let R := fun w : A.Base × A.Base => w.1 ≠ w.2
  have distinct (z) (hr : R (base A i i z)) : z.1 ≠ z.2 :=
    fun eq => hr (congrArg (A.chart i).symm eq)
  have hd : ∀ z ∈ kernelDomain (patch A i), R (base A i i z) → ContDiffAt ℝ ∞ k z := by
    intro z hz hr
    exact hk.contDiffAt (inter_mem ((kernelDomain (patch A i)).isOpen.mem_nhds hz)
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds (distinct z hr)))
  intro j l a b
  refine ⟨density D i j l f g k a b,?_,?_⟩
  · intro z hz
    apply ContDiffAt.contDiffWithinAt
    apply densitySmooth hw a b hz.1
    intro w h' eq
    apply hd w h'
    rw [eq]
    exact hz.2
  · intro φ hs
    exact represent hw ht R k hd (fun ψ hr => he ψ fun z hz =>
      ⟨ψ.tsupport_subset hz,distinct z (hr z hz)⟩) j l a b φ fun z hz => (hs hz).2

private lemma smoothing (hw : Weights A i f g) (ht : Lifted D i f g K T)
    (h : IsSmoothingKernel K) : BundleCalculus.Smooth T := by
  obtain ⟨k,hk,he⟩ := h
  refine ⟨offDiagonal hw ht ⟨k,hk.mono (fun _ h => h.1),fun φ _ => he φ⟩,?_⟩
  intro j a b
  have hd := fun z (hz : z ∈ kernelDomain (patch A i)) =>
    hk.contDiffAt ((kernelDomain (patch A i)).isOpen.mem_nhds hz)
  refine ⟨density D i j j f g k a b,fun z hz =>
    (densitySmooth hw a b hz (fun w h' _ => hd w h')).contDiffWithinAt,?_⟩
  intro φ
  exact represent hw ht (fun _ => True) k (fun z hz _ => hd z hz)
    (fun ψ _ => he ψ) j j a b φ (fun _ _ => trivial)

theorem regularity_conditional : Expected.regularity := by
  intro n q A D i f g K T hw ht
  have hs := boundedSupport ht
  have hc : IsCompact (bundleKernelSupport T) :=
    (IsCompact.prod hw.1 hw.2.2.1).of_isClosed_subset (closedSupport T) hs
  exact ⟨⟨fun _ h => hc.inter_right (h.isClosed.preimage continuous_fst),
          fun _ h => hc.inter_right (h.isClosed.preimage continuous_snd)⟩,
    hs,offDiagonal hw ht,smoothing hw ht,outside ht⟩

end JointExpansions.AN19.ChartRegularity

theorem _root_.«JointExpansions».«AN19».«ChartRegularity».«regularity» : _root_.«JointExpansions».«AN19».«ChartRegularity».«Expected».«regularity» :=
  @_root_.«JointExpansions».«AN19».«ChartRegularity».«regularity_conditional»
