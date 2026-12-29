import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InverseIdentityError
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InverseTensorTests
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_01
import Mathlib.MeasureTheory.Function.Jacobian

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.InverseTensorTests
noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.InverseIdentityError
open BundleCalculus KernelLimit AmplitudeReduction
variable {n q : ℕ} {A : SmoothAtlas n} (D : FrameBundle A q)

private theorem opn (i j : A.Index) : IsOpen (overlap A i j) :=
  (A.chart j).continuousOn_symm.isOpen_inter_preimage (A.chart j).open_target (A.chart i).open_source

private theorem rev {i j : A.Index} {x} (h : x ∈ overlap A i j) :
    transition A i j x ∈ overlap A j i := by
  refine ⟨(A.chart i).map_source h.2, ?_⟩
  change (A.chart i).symm (A.chart i ((A.chart j).symm x)) ∈ (A.chart j).source
  rw [(A.chart i).left_inv h.2]
  exact (A.chart j).map_target h.1

private theorem back {i j : A.Index} {x} (h : x ∈ overlap A i j) :
    (A.chart i).symm (transition A i j x) = (A.chart j).symm x :=
  (A.chart i).left_inv h.2

private theorem roundTrip {i j : A.Index} {x} (h : x ∈ overlap A i j) :
    transition A j i (transition A i j x) = x :=
  (congrArg (A.chart j) (back h)).trans ((A.chart j).right_inv h.1)

private def traceFn (i j : A.Index) (a b : Fin q)
    (φ : RectangleTest (patch A i) (patch A j)) : E n → ℂ :=
  (overlap A j i).indicator fun x =>
    D.S i j (transition A j i x) a b * φ (x, transition A j i x)

private theorem boundTrace (i j : A.Index) (a b : Fin q)
    {K : Set (E n × E n)} (hk : IsCompact K) (hu : K ⊆ rectangle (patch A i) (patch A j)) :
    ∃ C : Set (E n), IsCompact C ∧ C ⊆ overlap A j i ∧
      ∀ φ : RectangleTest (patch A i) (patch A j), tsupport φ ⊆ K →
        Function.support (traceFn D i j a b φ) ⊆ C := by
  let := isCompact_iff_compactSpace.mp hk
  let B := {z : K | (A.chart i).symm z.val.1 = (A.chart j).symm z.val.2}
  have hc : IsClosed B := isClosed_eq
    ((A.chart i).continuousOn_symm.comp_continuous continuous_subtype_val.fst
      (fun z => (hu z.property).1))
    ((A.chart j).continuousOn_symm.comp_continuous continuous_subtype_val.snd
      (fun z => (hu z.property).2))
  refine ⟨(fun z : K => z.val.1) '' B,hc.isCompact.image continuous_subtype_val.fst,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    refine ⟨(hu z.property).1,?_⟩
    change (A.chart i).symm z.val.1 ∈ (A.chart j).source
    rw [show (A.chart i).symm z.val.1 = _ from hz]
    exact (A.chart j).map_target (hu z.property).2
  · intro φ hφ x hx
    change traceFn D i j a b φ x ≠ 0 at hx
    unfold traceFn at hx
    by_cases h : x ∈ overlap A j i
    · rw [Set.indicator_of_mem h] at hx
      exact ⟨⟨_,hφ (subset_tsupport φ (right_ne_zero_of_mul hx))⟩,(back h).symm,rfl⟩
    exact (hx (Set.indicator_of_notMem h _)).elim

private theorem traceContinuous (i j : A.Index) (a b : Fin q)
    {X : Type} [TopologicalSpace X] (f : X → RectangleTest (patch A i) (patch A j))
    (hf : Continuous f) {C : Set (E n)} (hc : IsCompact C) (hu : C ⊆ overlap A j i)
    (hs : ∀ p, Function.support (traceFn D i j a b (f p)) ⊆ C) :
    Continuous (fun z : X × E n => traceFn D i j a b (f z.1) z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.2 ∈ C
  · have h := hu hz
    have ht : ContinuousAt (fun w : X × E n => transition A j i w.2) z :=
      ((A.smooth j i).continuousOn.continuousAt ((opn j i).mem_nhds h)).comp
        continuous_snd.continuousAt
    have hm := ((D.smooth i j a b).continuousOn.continuousAt
      ((opn i j).mem_nhds (rev h))).comp (f := fun w : X × E n => transition A j i w.2) ht
    apply (hm.mul (((hf.comp continuous_fst).continuousAt).eval
      (continuous_snd.continuousAt.prodMk_nhds ht))).congr
    filter_upwards [continuous_snd.continuousAt ((opn j i).mem_nhds h)] with w hw
    exact (Set.indicator_of_mem hw _).symm
  · apply (continuousAt_const (y := (0 : ℂ))).congr
    filter_upwards [continuous_snd.continuousAt (hc.isClosed.isOpen_compl.mem_nhds hz)] with w hw
    exact (not_ne_iff.mp (fun h => hw (hs _ h))).symm

private theorem traceInt (i j : A.Index) (a b : Fin q)
    (φ : RectangleTest (patch A i) (patch A j)) :
    Integrable (traceFn D i j a b φ) := by
  obtain ⟨C,hc,hu,hs⟩ := boundTrace D i j a b φ.hasCompactSupport φ.tsupport_subset
  have h := traceContinuous D i j a b (fun _ : Unit => φ) continuous_const hc hu
    (fun _ => hs φ Set.Subset.rfl)
  exact (h.comp (continuous_const (y := ()) |>.prodMk continuous_id)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hc (hs φ Set.Subset.rfl))

private def diag (i j : A.Index) (a b : Fin q) :
    RectangleTest (patch A i) (patch A j) →L[ℂ] ℂ :=
  TestFunction.mkCLM ℂ (fun φ => ∫ x, traceFn D i j a b φ x)
    (by
      intro φ ψ
      rw [← integral_add (traceInt D i j a b φ) (traceInt D i j a b ψ)]
      apply integral_congr_ae
      filter_upwards with x
      by_cases h : x ∈ overlap A j i <;> simp [traceFn,h,mul_add])
    (by
      intro c φ
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards with x
      by_cases h : x ∈ overlap A j i <;> simp [traceFn,h]; ring)
    (by
      intro K hK
      obtain ⟨C,hc,hu,hs⟩ := boundTrace D i j a b K.isCompact hK
      have he := fun φ => hs (TestFunction.ofSupportedIn hK φ) φ.tsupport_subset
      apply continuousOn_univ.mp
      exact continuousOn_integral_of_compact_support (f := fun φ =>
        traceFn D i j a b (TestFunction.ofSupportedIn hK φ)) hc
        (traceContinuous D i j a b _ (TestFunction.continuous_ofSupportedIn hK) hc hu he).continuousOn
        (fun φ _ _ hx => not_ne_iff.mp (fun h => hx (he φ h))))

private theorem changeChart (i k : A.Index) (f : E n → ℂ)
    (hs : ∀ x, x ∉ overlap A k i → f x = 0) :
    (∫ x, f x) = ∫ x, (overlap A i k).indicator (fun t =>
      (absJacobian (transition A i k) t : ℂ) * f (transition A i k t)) x := by
  have him : transition A i k '' overlap A i k = overlap A k i :=
    Set.Subset.antisymm (Set.image_subset_iff.mpr fun _ h => rev h)
      (fun x hx => ⟨_,rev hx,roundTrip hx⟩)
  have hd : ∀ x ∈ overlap A i k, HasFDerivWithinAt (transition A i k)
      (fderiv ℝ (transition A i k) x) (overlap A i k) x :=
    fun x hx => (((A.smooth i k).contDiffAt ((opn i k).mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hi : Set.InjOn (transition A i k) (overlap A i k) :=
    fun _ hx _ hy e => (roundTrip hx).symm.trans
      ((congrArg (transition A k i) e).trans (roundTrip hy))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs, ← him,
    integral_image_eq_integral_abs_det_fderiv_smul volume (opn i k).measurableSet hd hi,
    integral_indicator (opn i k).measurableSet]
  simp only [Complex.real_smul,absJacobian,ContinuousLinearMap.det]

private theorem memOv {y : A.Base} {i : A.Index} (hi : y ∈ (A.chart i).source)
    (j : A.Index) : A.chart i y ∈ overlap A j i ↔ y ∈ (A.chart j).source := by
  simp [overlap,(A.chart i).left_inv hi,(A.chart i).map_source hi]

private theorem tr {y : A.Base} {i : A.Index} (hi : y ∈ (A.chart i).source)
    (j : A.Index) : transition A j i (A.chart i y) = A.chart j y :=
  congrArg (A.chart j) ((A.chart i).left_inv hi)

private theorem combine (i j k l : A.Index) (a b : Fin q) (y : A.Base)
    (hi : y ∈ (A.chart i).source) (hj : y ∈ (A.chart j).source)
    (hk : y ∈ (A.chart k).source) (hl : y ∈ (A.chart l).source) (v r : ℂ) :
    r * (D.S i j (A.chart j y) a b * v) =
    ∑ c, ∑ d, D.S k l (A.chart l y) c d *
      (D.S i k (A.chart k y) a c * D.S l j (A.chart j y) d b * v * r) := by
  have h₁ := D.cocycle i k j _ ((memOv hj k).mpr hk) ((memOv hj i).mpr hi)
  have h₂ := D.cocycle k l j _ ((memOv hj l).mpr hl) ((memOv hj k).mpr hk)
  rw [tr hj] at h₁ h₂
  rw [← h₁,← h₂]
  simp only [Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 800000 in
private def difference (M : BundleKernel D D) : BundleKernel D D where
  val i j a b := M.val i j a b - diag D i j a b
  glue := by
    intro i j k l a b φ hφ
    obtain ⟨ψ,hψ,e⟩ := M.glue i j k l a b φ hφ
    refine ⟨ψ,hψ,?_⟩
    simp only [sub_apply,e,Finset.sum_sub_distrib]
    congr 1
    change (∫ x, traceFn D i j a b φ x) =
      ∑ c, ∑ d, ∫ x, traceFn D k l c d (ψ c d) x
    have hs : ∀ x, x ∉ overlap A k i → traceFn D i j a b φ x = 0 := by
      intro x hx
      by_cases h : x ∈ overlap A j i
      · have hz : φ (x,transition A j i x) = 0 := image_eq_zero_of_notMem_tsupport
          (fun he => hx (hφ he).1)
        simp [traceFn,h,hz]
      simp [traceFn,h]
    have hd (c : Fin q) : (∑ d, ∫ x, traceFn D k l c d (ψ c d) x) =
        ∫ x, ∑ d, traceFn D k l c d (ψ c d) x :=
      (integral_finsetSum _ (fun d _ => traceInt D k l c d _)).symm
    simp_rw [hd]
    rw [changeChart i k _ hs, ← integral_finsetSum _
      (fun c _ => integrable_finsetSum _ (fun d _ => traceInt D k l c d (ψ c d)))]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ (A.chart k).target
    · obtain ⟨y,hk,rfl⟩ :
        x ∈ (A.chart k) '' (A.chart k).source := by rw [(A.chart k).image_source_eq_target]; exact hx
      by_cases hl : y ∈ (A.chart l).source
      · by_cases hi : y ∈ (A.chart i).source
        · by_cases hj : y ∈ (A.chart j).source
          · simp only [traceFn, hψ, Set.mem_prod, memOv hk,memOv hi,memOv hl,
              hi,hj,hl,tr hk,tr hl,tr hi,and_self,Set.indicator_of_mem]
            exact combine D i j k l a b y hi hj hk hl _ _
          simp [traceFn,hψ,Set.indicator,memOv hk,memOv hi,memOv hl,tr hk,hi,hj,hl]
        simp [traceFn,hψ,Set.indicator,memOv hk,tr hk,hi,hl]
      · by_cases hi : y ∈ (A.chart i).source
        · by_cases hj : y ∈ (A.chart j).source
          · have hz : φ (A.chart i y,A.chart j y) = 0 := image_eq_zero_of_notMem_tsupport
              (fun he => hl ((memOv hj l).mp (hφ he).2))
            simp [traceFn,Set.indicator,memOv hk,memOv hi,tr hk,tr hi,hz,hi,hj,hl]
          simp [traceFn,Set.indicator,memOv hk,memOv hi,tr hk,hi,hj,hl]
        simp [traceFn,Set.indicator,memOv hk,hi,hl]
    simp [traceFn,Set.indicator,overlap,hx]

private theorem away (i j : A.Index) (a b : Fin q)
    (φ : RectangleTest (patch A i) (patch A j))
    (h : ∀ z ∈ tsupport φ, (A.chart i).symm z.1 ≠ (A.chart j).symm z.2) :
    diag D i j a b φ = 0 := by
  change (∫ x, traceFn D i j a b φ x) = 0
  have e : traceFn D i j a b φ = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ overlap A j i
    · have hz : φ (x,transition A j i x) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun he => h _ he (back hx).symm)
      simp [traceFn,hx,hz]
    simp [traceFn,hx]
  rw [e,integral_zero]

variable {D}
private theorem closedSupport (M : BundleKernel D D) : IsClosed (bundleKernelSupport M) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨i,j,W,hi,hj,ho,hw,hu,he⟩ := not_not.mp hz
  have ht : ContinuousAt (fun w : A.Base × A.Base => (A.chart i w.1,A.chart j w.2)) z :=
    ((A.chart i).continuousAt hi |>.comp continuous_fst.continuousAt).prodMk
      ((A.chart j).continuousAt hj |>.comp continuous_snd.continuousAt)
  filter_upwards [ht (ho.mem_nhds hw),continuous_fst.continuousAt
    ((A.chart i).open_source.mem_nhds hi),continuous_snd.continuousAt
    ((A.chart j).open_source.mem_nhds hj)] with w hw' hi' hj'
  exact fun hn => hn ⟨i,j,W,hi',hj',ho,hw',hu,he⟩

private theorem supportSub (M : BundleKernel D D) :
    bundleKernelSupport (difference D M) ⊆ bundleKernelSupport M ∪ Set.diagonal A.Base := by
  intro z hz
  by_contra h
  obtain ⟨hm,hd⟩ := not_or.mp h
  obtain ⟨i,j,W,hi,hj,ho,hw,hu,he⟩ := not_not.mp hm
  apply hz
  let B := {w : E n × E n | (A.chart i).symm w.1 ≠ (A.chart j).symm w.2}
  refine ⟨i,j,W ∩ B,hi,hj,?_,⟨hw,?_⟩,Set.inter_subset_left.trans hu,?_⟩
  · rw [isOpen_iff_mem_nhds]
    intro w hw'
    have ht : ContinuousAt (fun t : E n × E n =>
        ((A.chart i).symm t.1,(A.chart j).symm t.2)) w :=
      ((A.chart i).symm.continuousAt (hu hw'.1).1 |>.comp continuous_fst.continuousAt).prodMk
        ((A.chart j).symm.continuousAt (hu hw'.1).2 |>.comp continuous_snd.continuousAt)
    exact inter_mem (ho.mem_nhds hw'.1) (ht (isClosed_diagonal.isOpen_compl.mem_nhds hw'.2))
  · change (A.chart i).symm (A.chart i z.1) ≠ (A.chart j).symm (A.chart j z.2)
    rwa [(A.chart i).left_inv hi,(A.chart j).left_inv hj]
  · intro a b φ hφ
    change M.val i j a b φ - diag D i j a b φ = 0
    rw [he a b φ (hφ.trans Set.inter_subset_left),away D i j a b φ (fun _ h' => (hφ h').2),
      sub_zero]

private theorem properSub {M : BundleKernel D D} (h : BundleProperlySupported M) :
    BundleProperlySupported (difference D M) := by
  constructor <;> intro C hc
  · apply ((h.1 C hc).union (hc.image (continuous_id.prodMk continuous_id))).of_isClosed_subset
      ((closedSupport _).inter (hc.isClosed.preimage continuous_fst))
    rintro z ⟨hz,hc'⟩
    rcases supportSub M hz with h'|h'
    · exact Or.inl ⟨h',hc'⟩
    exact Or.inr ⟨z.1,hc',Prod.ext rfl (show z.1 = z.2 from h')⟩
  · apply ((h.2 C hc).union (hc.image (continuous_id.prodMk continuous_id))).of_isClosed_subset
      ((closedSupport _).inter (hc.isClosed.preimage continuous_snd))
    rintro z ⟨hz,hc'⟩
    rcases supportSub M hz with h'|h'
    · exact Or.inl ⟨h',hc'⟩
    exact Or.inr ⟨z.2,hc',Prod.ext (show z.1 = z.2 from h').symm rfl⟩

private theorem action (M : BundleKernel D D) (i j : A.Index)
    (u : Tests A j q) (v : Tests A i q) :
    bundleKernelAction (difference D M) i j u v = bundleKernelAction M i j u v -
      ∑ a, testPairing (fun x => components D i j u x a) (v a) := by
  simp only [bundleKernelAction,difference,sub_apply,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  change (∑ b, ∫ x, traceFn D i j a b (productTest (v a) (u b)) x) = _
  rw [← integral_finsetSum _ (fun b _ => traceInt D i j a b (productTest (v a) (u b)))]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ overlap A j i
  · simp only [components,traceFn,Set.indicator_of_mem hx,Matrix.mulVec,dotProduct,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    change _ * (v a x * u b (transition A j i x)) = _
    ring
  simp [components,traceFn,hx]

private theorem constSymbol (V : Opens (E n)) (c : ℂ) :
    IsSymbol (V : Set (E n)) 0 (fun _ => c) := by
  refine ⟨V.isOpen,contDiffOn_const,?_⟩
  intro K _ _ α β
  refine ⟨‖c‖,norm_nonneg _,fun x _ ξ => ?_⟩
  have he (ds : List (E n × E n)) :
      partials ds (fun _ => c) = fun _ => if ds = [] then c else 0 := by
    induction ds with
    | nil => rfl
    | cons v ds ih =>
      change (fun z => fderiv ℝ (partials ds (fun _ => c)) z v) = _
      rw [ih]
      simp
  unfold mixed
  rw [he]
  split
  · rename_i h
    have hl := congrArg List.length h
    simp only [List.length_append,List.length_map,CompactSymbolTransform.coords_len,
      Bookkeeping.degree,List.length_nil] at hl
    have hz : ∑ i, β i = 0 := by omega
    simp [hz]
  · rw [norm_zero]
    have : 0 ≤ rho ξ := Real.sqrt_nonneg _
    positivity

private theorem opConst {V : Opens (E n)} (c : ℂ) (u : TestSpace V) (x : E n) :
    Op (fun _ => c) u x = c * u x := by
  have he : inverseFourier (fourier u) x = u x :=
    congrFun (FourierScale.schwartz (n := n)
      (u.hasCompactSupport.toSchwartzMap u.contDiff)).2.2.1 x
  rw [← he]
  unfold Op inverseFourier
  simp_rw [mul_left_comm (Complex.exp _) c]
  rw [integral_const_mul]
  ring

private abbrev unitEntry (a b : Fin q) := (1 : Matrix (Fin q) (Fin q) ℂ) a b

private def squareDiag (D : FrameBundle A q) (i : A.Index) (a b : Fin q) : Kernel (patch A i) := diag D i i a b

private theorem restrictDiag (ext : InverseTensorTests.Expected.ext)
    (D : FrameBundle A q) (i : A.Index) (a b : Fin q)
    {V : Opens (E n)} (hv : V ≤ patch A i) :
    ∃ L : Kernel V, KernelRestriction (U := patch A i) (squareDiag D i a b) L ∧
      IsAmplitudeKernel (left (fun _ => unitEntry a b)) L := by
  have hs := constSymbol V (unitEntry a b)
  obtain ⟨L,hL,_⟩ := distributionLimit (U := V) (leftAmplitude hs)
  let T : KernelTest V →L[ℂ] KernelTest (patch A i) := TestFunction.monoCLM ℂ
  have ht (φ : KernelTest V) : T φ = extendKernelTest hv φ := by
    have h : kernelDomain V ≤ kernelDomain (patch A i) := Set.prod_mono hv hv
    ext z
    simp [T,TestFunction.monoCLM_apply,h,extendKernelTest]
  have eq : (squareDiag D i a b).comp T = L := by
    apply ext (U := V)
    intro u v
    rw [agreement hs hL]
    unfold kernelAction
    rw [ContinuousLinearMap.comp_apply,ht]
    change (∫ x, traceFn D i i a b (extendKernelTest hv (kernelTensor v u)) x) = _
    apply integral_congr_ae
    filter_upwards with x
    rw [opConst]
    by_cases hx : x ∈ patch A i
    · have ho : x ∈ overlap A i i := ⟨hx,(A.chart i).map_target hx⟩
      have et : transition A i i x = x := (A.chart i).right_inv hx
      unfold traceFn
      erw [Set.indicator_of_mem ho,et,D.unit i x hx]
      change unitEntry a b * (v x * u x) = _
      ring
    · have ho : x ∉ overlap A i i := fun h => hx h.1
      have hu : u x = 0 := image_eq_zero_of_notMem_tsupport
        (fun h => hx (hv (u.tsupport_subset h)))
      simp [traceFn,ho,hu]
  exact ⟨L,⟨hv,fun φ => by rw [← eq,ContinuousLinearMap.comp_apply,ht]⟩,hL⟩

private theorem restrictSub {V U : Opens (E n)} {K L : Kernel U} {P Q : Kernel V}
    (h : KernelRestriction K P) (g : KernelRestriction L Q) :
    KernelRestriction (K-L) (P-Q) := by
  obtain ⟨hv,hp⟩ := h
  obtain ⟨_,hq⟩ := g
  exact ⟨hv,fun φ => congrArg₂ (· - ·) (hp φ) (hq φ)⟩

open private add_amp from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction in
private theorem psiSub (ext : InverseTensorTests.Expected.ext)
    (D : FrameBundle A q) (i : A.Index) (a b : Fin q)
    {K : Kernel (patch A i)} (hk : IsPsi 0 K) :
    IsPsi 0 (K - squareDiag D i a b) := by
  constructor
  · obtain ⟨f,hf,he⟩ := hk.1
    refine ⟨f,hf,fun φ hφ => ?_⟩
    have hz : squareDiag D i a b φ = 0 := by
      apply away
      intro z hz
      have h := hφ hz
      exact fun e => h.2 ((A.chart i).symm.injOn h.1.1 h.1.2 e)
    rw [sub_apply,hz,sub_zero,he φ hφ]
  intro x hx
  obtain ⟨V,hxv,P,hP,p,hp,ep⟩ := hk.2 x hx
  obtain ⟨Q,hQ,eq⟩ := restrictDiag ext D i a b hP.choose
  have hq := leftAmplitude (U := V) (constSymbol V (unitEntry a b))
  refine ⟨V,hxv,P-Q,restrictSub hP hQ,_,?_,kernel_sub hp hq ep eq⟩
  rw [sub_eq_add_neg]
  apply add_amp hp
  have hn (r : E n × E n × E n → ℂ) : -r = scaleBase (fun _ => -1) r := by
    funext z
    simp [scaleBase]
  rw [hn]
  exact scale_amp contDiff_const hq

theorem subtract_conditional (ext : InverseTensorTests.Expected.ext) : Expected.subtract := by
  intro n q A D M hm
  refine ⟨difference D M,⟨properSub hm.1,?_,?_⟩,action M,?_⟩
  · intro i j a b
    obtain ⟨f,hf,he⟩ := hm.2.1 i j a b
    refine ⟨f,hf,fun φ hφ => ?_⟩
    change M.val i j a b φ - diag D i j a b φ = _
    rw [away D i j a b φ (fun _ hz => (hφ hz).2),sub_zero,he φ hφ]
  · intro i a b
    exact psiSub ext D i a b (hm.2.2 i a b)
  · intro i V c hv hc a b
    obtain ⟨P,hP,hs,R,hr,hsmooth⟩ := hc a b
    obtain ⟨Q,hQ,hq⟩ := restrictDiag ext D i a b hv
    have ht := constSymbol V (unitEntry a b)
    refine ⟨P-Q,restrictSub hP hQ,ProperCalculus.symbol_sub hs ht le_rfl le_rfl,
      R-Q,kernel_sub (leftAmplitude hs) (leftAmplitude ht) hr hq,?_⟩
    rwa [sub_sub_sub_cancel_right]

end JointExpansions.AN19.InverseIdentityError

theorem _root_.«JointExpansions».«AN19».«InverseIdentityError».«subtract» : _root_.«JointExpansions».«AN19».«InverseIdentityError».«Expected».«subtract» :=
  @_root_.«JointExpansions».«AN19».«InverseIdentityError».«subtract_conditional» (@_root_.«JointExpansions».«AN19».«InverseTensorTests».«ext»)
