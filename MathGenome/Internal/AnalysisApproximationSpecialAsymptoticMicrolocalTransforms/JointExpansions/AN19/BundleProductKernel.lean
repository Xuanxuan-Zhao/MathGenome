import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.VectorOperators
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleProductKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_02

noncomputable section
open TopologicalSpace MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19.BundleProductKernel
open BundleCalculus
open JointAnalysis.AN07 (splitCoords productOpen productSpan)

variable {n p q r : ℕ} {A : SmoothAtlas n} {D : FrameBundle A r}
  {B : FrameBundle A q} {R : FrameBundle A p}
  {K : BundleKernel B R} {L : BundleKernel D B} {M : BundleKernel D R}
  {U V : Opens (E n)}

abbrev Entry (U V : Opens (E n)) := RectangleTest U V →L[ℂ] ℂ

def flatten (U V : Opens (E n)) :
    RectangleTest U V →L[ℂ] TestFunction (productOpen U V) ℂ ⊤ :=
  Composition.pullTest (splitCoords n n) (fun _ h => h)

def restore (U V : Opens (E n)) :
    TestFunction (productOpen U V) ℂ ⊤ →L[ℂ] RectangleTest U V :=
  Composition.pullTest (splitCoords n n).symm (by
    intro z hz
    change z ∈ (U : Set _) ×ˢ (V : Set _)
    change splitCoords n n ((splitCoords n n).symm z) ∈ (U : Set _) ×ˢ (V : Set _) at hz
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using hz)

theorem entry_ext {P Q : Entry U V}
    (h : ∀ v u, P (productTest v u) = Q (productTest v u)) : P = Q := by
  let S := P.comp (restore U V)
  let T := Q.comp (restore U V)
  have eq : Set.EqOn S T (productSpan U V : Set _) := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨v,u,e⟩ := hf
      have he : restore U V f = productTest v u := by
        ext z
        change f ((splitCoords n n).symm z) = v z.1 * u z.2
        rw [e,ContinuousLinearEquiv.apply_symm_apply]
      exact (congrArg P he).trans ((h v u).trans (congrArg Q he.symm))
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,map_add,hx,hy]
    | smul _ _ _ hx => rw [map_smul,map_smul,hx]
  apply ContinuousLinearMap.ext
  intro φ
  have e : restore U V (flatten U V φ) = φ := by
    ext z
    change φ (splitCoords n n ((splitCoords n n).symm z)) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have a := eq.closure S.continuous T.continuous
    (JointAnalysis.AN11.OpenKernel.density U V (flatten U V φ))
  exact (congrArg P e.symm).trans (a.trans (congrArg Q e))

theorem rectangle_kernel (F : TestSpace U →ₗ[ℂ] TestSpace V →ₗ[ℂ] ℂ)
    (hv : ∀ u, Continuous (fun v => F v u)) (hu : ∀ v, Continuous (F v)) :
    ∃! P : Entry U V, ∀ v u, P (productTest v u) = F v u := by
  obtain ⟨T,hT,_⟩ := JointAnalysis.AN11.OpenKernel.existence F hv hu
  have e (v u) : T (flatten U V (productTest v u)) = F v u :=
    hT v u _ (fun _ => rfl)
  exact ⟨T.comp (flatten U V),e,fun P hP =>
    entry_ext fun v u => (hP v u).trans (e v u).symm⟩

def single {i : A.Index} (a : Fin p) (v : TestSpace (patch A i)) : Tests A i p :=
  fun b => if b = a then v else 0

theorem action_single (M : BundleKernel D R) (i j : A.Index) (a b)
    (v : TestSpace (patch A i)) (u : TestSpace (patch A j)) :
    bundleKernelAction M i j (single b u) (single a v) = M.val i j a b (productTest v u) := by
  unfold bundleKernelAction
  rw [Fintype.sum_eq_single a]
  · rw [Fintype.sum_eq_single b]
    · simp [single]
    · intro d hd
      rw [show productTest (single a v a) (single b u d) = 0 by
        ext z
        change single a v a z.1 * single b u d z.2 = 0
        simp [single,hd], map_zero]
  · intro c hc
    apply Finset.sum_eq_zero
    intro d _
    rw [show productTest (single a v c) (single b u d) = 0 by
      ext z
      change single a v c z.1 * single b u d z.2 = 0
      simp [single,hc], map_zero]

theorem product_unique {N : BundleKernel D R} (h : Product K L M) (g : Product K L N) :
    M = N := by
  have he : M.val = N.val := by
    funext i j a b
    apply entry_ext
    intro v u
    rw [← action_single, ← action_single]
    obtain ⟨k,s,w,hw⟩ := (h j (single b u)).1
    exact ((h j _).2 k s w hw i _).trans ((g j _).2 k s w hw i _).symm
  cases M
  cases N
  congr

theorem support_closed (M : BundleKernel D R) : IsClosed (bundleKernelSupport M) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨i,j,W,hi,hj,ho,hw,hs,he⟩ := not_not.mp hz
  have h : ContinuousAt (fun w : A.Base × A.Base => (A.chart i w.1,A.chart j w.2)) z :=
    ((A.chart i).continuousAt hi).comp continuousAt_fst |>.prodMk
      (((A.chart j).continuousAt hj).comp continuousAt_snd)
  filter_upwards [h.eventually (ho.eventually_mem hw),
    continuousAt_fst.eventually ((A.chart i).open_source.eventually_mem hi),
    continuousAt_snd.eventually ((A.chart j).open_source.eventually_mem hj)] with w hW h1 h2
  exact fun h' => h' ⟨i,j,W,h1,h2,ho,hW,hs,he⟩

section Relations
variable {X : Type} [TopologicalSpace X] [T2Space X]

def through (S T : Set (X × X)) : Set (X × X) :=
  {z | ∃ y, (z.1,y) ∈ S ∧ (y,z.2) ∈ T}

theorem compact_through {S T : Set (X × X)} (hs : IsCompact S) (ht : IsCompact T) :
    IsCompact (through S T) := by
  let f := fun z : (X × X) × (X × X) => (z.1.1,z.2.2)
  have hc := (hs.prod ht).inter_right (isClosed_eq
    (continuous_snd.comp continuous_fst) (continuous_fst.comp continuous_snd))
  convert hc.image (show Continuous f by unfold f; fun_prop) using 1
  ext z
  constructor
  · rintro ⟨y,hy,hy'⟩
    exact ⟨((z.1,y),(y,z.2)),⟨⟨hy,hy'⟩,rfl⟩,rfl⟩
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨hab,hcd⟩,h⟩,rfl⟩
    change b = c at h
    subst c
    exact ⟨b,hab,hcd⟩

end Relations

theorem proper_through (hk : BundleProperlySupported K) (hl : BundleProperlySupported L)
    (sub : bundleKernelSupport M ⊆ through (bundleKernelSupport K) (bundleKernelSupport L)) :
    BundleProperlySupported M := by
  constructor
  · intro C hc
    have h := hk.1 C hc
    apply (compact_through h (hl.1 _ (h.image continuous_snd))).of_isClosed_subset
      ((support_closed M).inter (hc.isClosed.preimage continuous_fst))
    rintro ⟨x,z⟩ ⟨hx,hc'⟩
    obtain ⟨y,hy,hy'⟩ := sub hx
    exact ⟨y,⟨hy,hc'⟩,hy',⟨(x,y),⟨hy,hc'⟩,rfl⟩⟩
  · intro C hc
    have h := hl.2 C hc
    apply (compact_through (hk.2 _ (h.image continuous_fst)) h).of_isClosed_subset
      ((support_closed M).inter (hc.isClosed.preimage continuous_snd))
    rintro ⟨x,z⟩ ⟨hx,hc'⟩
    obtain ⟨y,hy,hy'⟩ := sub hx
    exact ⟨y,⟨hy,⟨(y,z),⟨hy',hc'⟩,rfl⟩⟩,hy',hc'⟩

theorem vanish_rectangle {U' V' : Opens (E n)} (hu : U' ≤ U) (hv : V' ≤ V)
    (P : Entry U V) (h : ∀ (v : TestSpace U) (u : TestSpace V), tsupport v ⊆ (U' : Set _) → tsupport u ⊆ (V' : Set _) →
      P (productTest v u) = 0)
    (φ : RectangleTest U V) (hs : tsupport φ ⊆ rectangle U' V') : P φ = 0 := by
  have le : rectangle U' V' ≤ rectangle U V := Set.prod_mono hu hv
  let e : RectangleTest U' V' →L[ℂ] RectangleTest U V := TestFunction.monoCLM ℂ
  have ev (ψ : RectangleTest U' V') : ⇑(e ψ) = ⇑ψ := by
    rw [show e = TestFunction.monoCLM ℂ from rfl, TestFunction.monoCLM_apply,
      ite_eq_left ⟨le_rfl,le⟩]
  have he : P.comp e = 0 := by
    apply entry_ext
    intro v u
    let v' : TestSpace U := ⟨v,v.contDiff,v.hasCompactSupport,v.tsupport_subset.trans hu⟩
    let u' : TestSpace V := ⟨u,u.contDiff,u.hasCompactSupport,u.tsupport_subset.trans hv⟩
    have eq : e (productTest v u) = productTest v' u' := TestFunction.ext fun z =>
      congrFun (ev _) z
    exact (congrArg P eq).trans (h v' u' v.tsupport_subset u.tsupport_subset)
  let ψ : RectangleTest U' V' := ⟨φ,φ.contDiff,φ.hasCompactSupport,hs⟩
  have eq : e ψ = φ := TestFunction.ext fun z => congrFun (ev ψ) z
  rw [← eq,← ContinuousLinearMap.comp_apply,he]
  rfl

def Detects (M : BundleKernel D R) (S : Set (A.Base × A.Base)) : Prop :=
  ∀ i j a b v u, M.val i j a b (productTest v u) ≠ 0 →
    ∃ x ∈ tsupport v, ∃ y ∈ tsupport u, ((A.chart i).symm x,(A.chart j).symm y) ∈ S

theorem support_subset {S : Set (A.Base × A.Base)} (h : Detects M S) :
    bundleKernelSupport M ⊆ closure S := by
  rintro ⟨x,y⟩ hz
  obtain ⟨i,hi⟩ := A.cover x
  obtain ⟨j,hj⟩ := A.cover y
  let z := (A.chart i x,A.chart j y)
  have zi := (A.chart i).map_source hi
  have zj := (A.chart j).map_source hj
  let F := fun w : E n × E n => ((A.chart i).symm w.1,(A.chart j).symm w.2)
  have hf : ContinuousAt F z :=
    ((A.chart i).symm.continuousAt zi).comp (f := Prod.fst) continuousAt_fst |>.prodMk
      (((A.chart j).symm.continuousAt zj).comp (f := Prod.snd) continuousAt_snd)
  by_contra hn
  have hn' : F z ∈ (closure S)ᶜ := by
    simpa [F,z,(A.chart i).left_inv hi,(A.chart j).left_inv hj] using hn
  obtain ⟨G,hG,H,hH,hs⟩ := mem_nhds_prod_iff.mp
    (inter_mem (((rectangle (patch A i) (patch A j)).isOpen).mem_nhds
      (show z ∈ rectangle (patch A i) (patch A j) from ⟨zi,zj⟩))
      (hf (isClosed_closure.isOpen_compl.mem_nhds hn')))
  let U' : Opens (E n) := ⟨interior G,isOpen_interior⟩
  let V' : Opens (E n) := ⟨interior H,isOpen_interior⟩
  have hu : U' ≤ patch A i := fun t ht =>
    (hs (show (t,z.2) ∈ G ×ˢ H from ⟨interior_subset ht,mem_of_mem_nhds hH⟩)).1.1
  have hv : V' ≤ patch A j := fun t ht =>
    (hs (show (z.1,t) ∈ G ×ˢ H from ⟨mem_of_mem_nhds hG,interior_subset ht⟩)).1.2
  refine hz ⟨i,j,rectangle U' V',hi,hj,(rectangle U' V').isOpen,
    ⟨mem_interior_iff_mem_nhds.mpr hG,mem_interior_iff_mem_nhds.mpr hH⟩,
    Set.prod_mono hu hv,fun a b => vanish_rectangle hu hv _ ?_⟩
  intro v u sv su
  by_contra ne
  obtain ⟨t,ht,s,hss,hm⟩ := h i j a b v u ne
  exact (hs (show (t,s) ∈ G ×ˢ H from
    ⟨interior_subset (sv ht),interior_subset (su hss)⟩)).2 (subset_closure hm)

theorem through_closed (hk : BundleProperlySupported K) (hl : BundleProperlySupported L) :
    IsClosed (through (bundleKernelSupport K) (bundleKernelSupport L)) := by
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x,y⟩ h
  obtain ⟨i,hi⟩ := A.cover x
  obtain ⟨C,hc,hx,hs⟩ := exists_compact_subset (A.chart i).open_target
    ((A.chart i).map_source hi)
  have hC := hc.image_of_continuousOn ((A.chart i).continuousOn_symm.mono hs)
  have ho := (A.chart i).symm.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans hs)
  have hu : x ∈ (A.chart i).symm '' interior C := ⟨_,hx,(A.chart i).left_inv hi⟩
  have h₁ := hk.1 _ hC
  have h₂ := hl.1 _ (h₁.image continuous_snd)
  have mem := (mem_closure_iff_frequently.mp h).and_eventually
    (continuousAt_fst.eventually (ho.eventually_mem hu))
  have sub := mem.mono (q := fun z => z ∈ through
    (bundleKernelSupport K ∩ Prod.fst ⁻¹' ((A.chart i).symm '' C))
    (bundleKernelSupport L ∩ Prod.fst ⁻¹' (Prod.snd ''
      (bundleKernelSupport K ∩ Prod.fst ⁻¹' ((A.chart i).symm '' C))))) (by
      rintro ⟨a,b⟩ ⟨⟨t,ht,ht'⟩,ha⟩
      have ha' := Set.image_mono interior_subset ha
      exact ⟨t,⟨ht,ha'⟩,ht',⟨(a,t),⟨ht,ha'⟩,rfl⟩⟩)
  obtain ⟨t,ht,ht'⟩ := (compact_through h₁ h₂).isClosed.closure_eq.subset
    (mem_closure_iff_frequently.mpr sub)
  exact ⟨t,ht.1,ht'.1⟩

open Set
open scoped Manifold

theorem local_zero {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {W : Opens X}
    (P : TestFunction W ℂ ⊤ →L[ℂ] ℂ) (φ : TestFunction W ℂ ⊤)
    (h : ∀ x ∈ tsupport φ, ∃ G : Set X, IsOpen G ∧ x ∈ G ∧
      ∀ ψ : TestFunction W ℂ ⊤, tsupport ψ ⊆ G → P ψ = 0) : P φ = 0 := by
  classical
  let I := ↥(tsupport φ)
  choose G ho hx he using fun i : I => h i.val i.property
  obtain ⟨s,hs⟩ := φ.hasCompactSupport.elim_finite_subcover G ho
    (fun x hx' => mem_iUnion.mpr ⟨⟨x,hx'⟩,hx _⟩)
  have cov : tsupport φ ⊆ ⋃ i : s, G i := by
    intro x h
    obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hs h)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hi'⟩
  obtain ⟨ρ,hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓘(ℝ,X))
    (isClosed_tsupport φ) (fun i : s => G i) (fun i => ho i) cov
  let f (i : s) := fun x => (ρ i x : ℂ) * φ x
  have sub (i : s) : tsupport (f i) ⊆ tsupport φ := tsupport_mul_subset_right
  let ψ (i : s) : TestFunction W ℂ ⊤ :=
    ⟨f i,(Complex.ofRealCLM.contDiff.comp (ρ i).contMDiff.contDiff).mul φ.contDiff,
      φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) (sub i),
      (sub i).trans φ.tsupport_subset⟩
  have eq : φ = ∑ i, ψ i := by
    ext x
    change φ x = (FunLike.coeAddMonoidHom (TestFunction W ℂ ⊤) X ℂ (∑ i, ψ i)) x
    rw [map_sum,Finset.sum_apply]
    change φ x = ∑ i : s, (ρ i x : ℂ) * φ x
    rw [← Finset.sum_mul,← Complex.ofReal_sum]
    by_cases ht : x ∈ tsupport φ
    · have e : ∑ i : s, ρ i x = 1 := by simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one ht
      rw [e,Complex.ofReal_one,one_mul]
    · simp [image_eq_zero_of_notMem_tsupport ht]
  rw [eq,map_sum]
  refine Finset.sum_eq_zero fun i _ => he i (ψ i) ?_
  change tsupport (fun x => (ρ i x : ℂ) * φ x) ⊆ _
  exact tsupport_mul_subset_left.trans
    ((tsupport_comp_subset (map_zero Complex.ofRealCLM) (ρ i)).trans (hρ i))

theorem overlap_open (A : SmoothAtlas n) (i j : A.Index) : IsOpen (overlap A i j) :=
  (A.chart j).symm.isOpen_inter_preimage (A.chart i).open_source

theorem reverse_transition {i j : A.Index} {x} (h : x ∈ overlap A i j) :
    transition A j i (transition A i j x) = x := by
  unfold transition
  rw [(A.chart i).left_inv h.2,(A.chart j).right_inv h.1]

theorem misses (M : BundleKernel D R) (i j : A.Index) (a b)
    (φ : RectangleTest (patch A i) (patch A j))
    (h : ∀ z ∈ tsupport φ, ((A.chart i).symm z.1,(A.chart j).symm z.2) ∉
      bundleKernelSupport M) : M.val i j a b φ = 0 := by
  apply local_zero
  intro z hz
  obtain ⟨k,l,W,hk,hl,ho,hw,_,he⟩ := not_not.mp (h z hz)
  let F := Prod.map (transition A k i) (transition A l j)
  let S := overlap A k i ×ˢ overlap A l j
  have hs : IsOpen S := (overlap_open A k i).prod (overlap_open A l j)
  have hc : ContinuousOn F S :=
    (A.smooth k i).continuousOn.prodMap (A.smooth l j).continuousOn
  refine ⟨S ∩ F ⁻¹' W,hc.isOpen_inter_preimage hs ho,
    ⟨⟨⟨(φ.tsupport_subset hz).1,hk⟩,⟨(φ.tsupport_subset hz).2,hl⟩⟩,hw⟩,?_⟩
  intro ψ hψ
  obtain ⟨η,hη,eq⟩ := M.glue i j k l a b ψ (hψ.trans inter_subset_left)
  rw [eq]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => he c d _ ?_
  apply Subset.trans _ (image_subset_iff.mpr (hψ.trans inter_subset_right) :
    F '' tsupport ψ ⊆ W)
  apply closure_minimal _ (ψ.hasCompactSupport.image_of_continuousOn
    (hc.mono (hψ.trans inter_subset_left))).isClosed
  intro t ht
  change η c d t ≠ 0 at ht
  rw [hη] at ht
  by_cases ht' : t ∈ overlap A i k ×ˢ overlap A j l
  · rw [indicator_of_mem ht'] at ht
    exact ⟨_,subset_tsupport ψ (right_ne_zero_of_mul (left_ne_zero_of_mul ht)),
      Prod.ext (reverse_transition ht'.1) (reverse_transition ht'.2)⟩
  · exact (ht (indicator_of_notMem ht' _)).elim

theorem detects_self (M : BundleKernel D R) : Detects M (bundleKernelSupport M) := by
  intro i j a b v u h
  by_contra! hn
  apply h
  apply misses
  intro z hz
  have hs : tsupport (productTest v u) ⊆ tsupport v ×ˢ tsupport u := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro t ht
    change v t.1 * u t.2 ≠ 0 at ht
    exact ⟨subset_tsupport v (left_ne_zero_of_mul ht),subset_tsupport u (right_ne_zero_of_mul ht)⟩
  exact hn _ (hs hz).1 _ (hs hz).2

def Controlled (L : BundleKernel D B) : Prop :=
  ∀ j b (u : TestSpace (patch A j)), ∃ N s w, Output L j (single b u) N s w ∧
    ∀ k c t, t ∈ tsupport (w k c) → ∃ y ∈ tsupport u,
      ((A.chart (s k)).symm t,(A.chart j).symm y) ∈ bundleKernelSupport L

theorem proper_of_controlled (hk : BundleProperlySupported K) (hl : BundleProperlySupported L)
    (hc : Controlled L) (hp : Product K L M) : BundleProperlySupported M := by
  apply proper_through hk hl
  apply Subset.trans _ (through_closed hk hl).closure_eq.subset
  apply support_subset
  intro i j a b v u h
  obtain ⟨N,s,w,hw,hs⟩ := hc j b u
  rw [← action_single,(hp j _).2 N s w hw] at h
  by_contra! hn
  apply h
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun c _ => ?_
  by_contra ne
  obtain ⟨x,hx,t,ht,hm⟩ := detects_self K i (s k) e c _ _ ne
  obtain ⟨y,hy,hm'⟩ := hs k c t ht
  by_cases he : e = a
  · subst e
    simp only [single,ite_true] at hx
    exact hn x hx y hy ⟨_,hm,hm'⟩
  · simp [single,he] at hx

def localPiece (χ : TestSpace U) (f : E n → ℂ) (hf : ContDiffOn ℝ ∞ f U) :
    TestSpace U := by
  have sub : tsupport (fun x => χ x * f x) ⊆ tsupport χ := tsupport_mul_subset_left
  refine ⟨fun x => χ x * f x,?_,χ.hasCompactSupport.of_isClosed_subset
    (isClosed_tsupport _) sub,sub.trans χ.tsupport_subset⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact χ.contDiff.contDiffAt.mul (hf.contDiffAt (U.isOpen.mem_nhds hx))
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (χ.tsupport_subset (sub h))))

structure Representative (L : BundleKernel D B) (j : A.Index) (u : Tests A j r) where
  f : A.Index → E n → Fin q → ℂ
  smooth : ∀ i a, ContDiffOn ℝ ∞ (fun x => f i x a) (patch A i : Set _)
  glue : ∀ i k x, x ∈ overlap A k i →
    (B.S i k (transition A k i x)).mulVec (f k (transition A k i x)) = f i x
  action : ∀ i v, bundleKernelAction L i j u v =
    ∑ a, testPairing (fun x => f i x a) (v a)

theorem finite_unity (C : Cutoffs A) {T : Set A.Base} (ht : IsCompact T) :
    ∃ (N : ℕ) (e : Fin N → C.I), ∀ x ∈ T,
      ∑ k, liftCut A (C.idx (e k)) (C.outCut (e k)) x = 1 := by
  classical
  let S := {k | (tsupport (liftCut A (C.idx k) (C.inCut k)) ∩ T).Nonempty}
  have hs : S.Finite := C.finite.finite_nonempty_inter_compact ht
  let := hs.fintype
  let e := (Fintype.equivFin S).symm
  refine ⟨Fintype.card S,fun k => e k,fun x hx => ?_⟩
  let g := fun k => liftCut A (C.idx k) (C.outCut k) x
  have h : Function.support g ⊆ S := by
    intro k hk
    change liftCut A (C.idx k) (C.outCut k) x ≠ 0 at hk
    refine ⟨x,subset_tsupport _ ?_,hx⟩
    by_cases hm : x ∈ (A.chart (C.idx k)).source
    · rw [liftCut,indicator_of_mem hm] at hk
      change liftCut A (C.idx k) (C.inCut k) x ≠ 0
      rw [liftCut,indicator_of_mem hm,(C.around k _ (subset_tsupport _ hk)).self_of_nhds]
      exact one_ne_zero
    · exact (hk (indicator_of_notMem hm _)).elim
  have he : HasSum (fun k : S => g k) 1 := (hasSum_subtype_iff_of_support_subset h).mpr (C.unity x)
  exact (e.sum_comp (fun k : S => g k)).trans ((hasSum_fintype _).unique he)

theorem decompose (C : Cutoffs A) {j : A.Index} {u : Tests A j r}
    (F : Representative L j u) {T : Set A.Base} (ht : IsCompact T)
    (hs : ∀ i a x, x ∈ patch A i → F.f i x a ≠ 0 → (A.chart i).symm x ∈ T) :
    ∃ N s w, Output L j u N s w ∧ ∀ k c t, t ∈ tsupport (w k c) →
      (A.chart (s k)).symm t ∈ T := by
  classical
  obtain ⟨N,e,he⟩ := finite_unity C ht
  let s := fun k => C.idx (e k)
  let w : (k : Fin N) → Tests A (s k) q := fun k a =>
    localPiece (C.outCut (e k)) _ (F.smooth (s k) a)
  have eq (i : A.Index) (x : E n) (hx : x ∈ patch A i) (a) :
      ∑ k, components B i (s k) (w k) x a = F.f i x a := by
    have term (k) : components B i (s k) (w k) x a =
        liftCut A (s k) (C.outCut (e k)) ((A.chart i).symm x) * F.f i x a := by
      by_cases h : (A.chart i).symm x ∈ (A.chart (s k)).source
      · have ho : x ∈ overlap A (s k) i := ⟨hx,h⟩
        rw [components,indicator_of_mem ho,liftCut,indicator_of_mem h]
        change ((B.S i (s k) (transition A (s k) i x)).mulVec
          (C.outCut (e k) (transition A (s k) i x) • F.f (s k) (transition A (s k) i x))) a = _
        rw [Matrix.mulVec_smul,F.glue i (s k) x ho]
        rfl
      · rw [components,indicator_of_notMem (show x ∉ overlap A (s k) i from fun p => h p.2),
          liftCut,indicator_of_notMem h,zero_mul]
        rfl
    simp_rw [term]
    rw [← Finset.sum_mul]
    by_cases hm : (A.chart i).symm x ∈ T
    · rw [show ∑ k, liftCut A (s k) (C.outCut (e k)) ((A.chart i).symm x) = 1 from he _ hm,one_mul]
    · rw [not_ne_iff.mp (mt (hs i a x hx) hm),mul_zero]
  refine ⟨N,s,w,?_,?_⟩
  · intro i v
    rw [F.action]
    refine Finset.sum_congr rfl fun a _ => integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases hx : x ∈ patch A i
    · rw [eq i x hx a]
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((v a).tsupport_subset h)),mul_zero,mul_zero]
  · intro k c t ht'
    have hmem := (w k c).tsupport_subset ht'
    have hf := (A.chart (s k)).continuousAt_symm hmem
    by_contra hn
    apply mem_closure_iff_frequently.mp ht'
    filter_upwards [hf.eventually (ht.isClosed.isOpen_compl.eventually_mem hn),
      (patch A (s k)).isOpen.eventually_mem hmem] with y hy hy' hne
    change C.outCut (e k) y * F.f (s k) y c ≠ 0 at hne
    exact hy (hs _ _ y hy' (right_ne_zero_of_mul hne))

open private pairCLM pair_ext pair_apply from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

theorem Representative.test {j : A.Index} {u : Tests A j r} (F : Representative L j u)
    (i : A.Index) (a : Fin q) (v : TestSpace (patch A i)) :
    testPairing (fun x => F.f i x a) v = ∑ b, L.val i j a b (productTest v (u b)) := by
  have eq := F.action i (single a v)
  unfold bundleKernelAction at eq
  rw [Fintype.sum_eq_single a,Fintype.sum_eq_single a] at eq
  · simpa [single] using eq.symm
  · intro c hc
    simp [single,hc,testPairing]
  · intro c hc
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [show productTest (single a v c) (u b) = 0 by
      ext z
      change single a v c z.1 * u b z.2 = 0
      simp [single,hc],map_zero]

theorem Representative.bound {j : A.Index} {u : Tests A j r} (F : Representative L j u)
    {T : Set A.Base} (ht : IsClosed T)
    (hb : ∀ b y, y ∈ tsupport (u b) → ∀ z, (z,(A.chart j).symm y) ∈ bundleKernelSupport L → z ∈ T)
    (i a x) (hx : x ∈ patch A i) (hne : F.f i x a ≠ 0) : (A.chart i).symm x ∈ T := by
  by_contra hn
  let W : Opens (E n) := ⟨(A.chart i).target ∩ (A.chart i).symm ⁻¹' Tᶜ,
    (A.chart i).symm.isOpen_inter_preimage ht.isOpen_compl⟩
  have hw : x ∈ W := ⟨hx,hn⟩
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := W) (isCompact_singleton (x := x))
    (singleton_subset_iff.mpr hw)
  have subW : (W : Set (E n)) ⊆ (patch A i : Set (E n)) := fun _ h => h.1
  let g := localPiece (U := W) χ (fun y => F.f i y a) ((F.smooth i a).mono subW)
  have hz : g = 0 := by
    apply pair_ext
    intro w
    rw [pair_apply,map_zero]
    let v := localPiece χ w w.contDiff.contDiffOn
    let v' : TestSpace (patch A i) :=
      ⟨v,v.contDiff,v.hasCompactSupport,v.tsupport_subset.trans (fun _ h => h.1)⟩
    have eq : testPairing g w = testPairing (fun y => F.f i y a) v' := by
      apply integral_congr_ae
      filter_upwards with y
      change χ y * F.f i y a * w y = F.f i y a * (χ y * w y)
      ring
    rw [eq,F.test]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra h
    obtain ⟨t,ht',y,hy,hm⟩ := detects_self L i j a b v' (u b) h
    exact (v.tsupport_subset ht').2 (hb b y hy _ hm)
  have he := DFunLike.congr_fun hz x
  change χ x * F.f i x a = 0 at he
  rw [(hχ x rfl).self_of_nhds,one_mul] at he
  exact hne he

theorem Representative.pieces {j : A.Index} {u : Tests A j r} (F : Representative L j u)
    (C : Cutoffs A) (hl : BundleProperlySupported L)
    {S : Set (E n)} (hs : IsCompact S) (hu : S ⊆ patch A j)
    (h : ∀ b, tsupport (u b) ⊆ S) :
    ∃ N s w, Output L j u N s w ∧ ∀ k c t, t ∈ tsupport (w k c) →
      ∃ y ∈ S, ((A.chart (s k)).symm t,(A.chart j).symm y) ∈ bundleKernelSupport L := by
  have ht := (hl.2 _ (hs.image_of_continuousOn
    ((A.chart j).continuousOn_symm.mono hu))).image continuous_fst
  obtain ⟨N,s,w,hw,he⟩ := decompose C F ht
    (F.bound ht.isClosed (fun b y hy z hz => ⟨(z,_),⟨hz,⟨y,h b hy,rfl⟩⟩,rfl⟩))
  refine ⟨N,s,w,hw,fun k c t ht' => ?_⟩
  obtain ⟨⟨z,x⟩,⟨hz,⟨y,hy,ey⟩⟩,ez⟩ := he k c t ht'
  change (A.chart j).symm y = x at ey
  change z = (A.chart (s k)).symm t at ez
  subst z x
  exact ⟨y,hy,hz⟩

def Regular (L : BundleKernel D B) : Prop :=
  ∀ j u, Nonempty (Representative L j u)

theorem outputs (C : Cutoffs A) (hl : BundleProperlySupported L) (h : Regular L)
    (j : A.Index) (u : Tests A j r) : ∃ N s w, Output L j u N s w := by
  obtain ⟨F⟩ := h j u
  obtain ⟨N,s,w,hw,_⟩ := F.pieces C hl (isCompact_iUnion fun b => (u b).hasCompactSupport)
    (iUnion_subset fun b => (u b).tsupport_subset) (fun b => subset_iUnion (fun c => tsupport (u c)) b)
  exact ⟨N,s,w,hw⟩

theorem controlled (C : Cutoffs A) (hl : BundleProperlySupported L) (h : Regular L) :
    Controlled L := by
  intro j b u
  obtain ⟨F⟩ := h j (single b u)
  apply F.pieces C hl u.hasCompactSupport u.tsupport_subset
  intro c
  by_cases hc : c = b <;> simp [single,hc]

theorem tensor_maps (P : Entry U V) :
    (∀ u, ∃ f : DistributionSpace U, ∀ v, f v = P (productTest v u)) ∧
    (∀ v, ∃ g : DistributionSpace V, ∀ u, g u = P (productTest v u)) := by
  obtain ⟨T,ht,hs,_⟩ := JointAnalysis.AN11.VectorOperators.compactTensor.{0} U V
  have eq (v u) : restore U V (T v u) = productTest v u := by
    ext z
    change T v u ((splitCoords n n).symm z) = v z.1 * u z.2
    rw [ht,ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨fun u => ⟨(P.comp (restore U V)).comp ⟨T.flip u,hs.1 u⟩,fun v => congrArg P (eq v u)⟩,
    fun v => ⟨(P.comp (restore U V)).comp ⟨T v,hs.2 v⟩,fun u => congrArg P (eq v u)⟩⟩

theorem action_left (K : BundleKernel B R) (i j : A.Index) (u : Tests A j q) (a : Fin p) :
    ∃ f : DistributionSpace (patch A i), ∀ v, f v = bundleKernelAction K i j u (single a v) := by
  choose f hf using fun b => (tensor_maps (K.val i j a b)).1 (u b)
  refine ⟨∑ b, f b,fun v => ?_⟩
  rw [sum_apply,bundleKernelAction,Fintype.sum_eq_single a]
  · simp [single,hf]
  · intro c hc
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [show productTest (single a v c) (u b) = 0 by
      ext z
      change single a v c z.1 * u b z.2 = 0
      simp [single,hc],map_zero]

theorem action_right (K : BundleKernel B R) (i j : A.Index) (v : Tests A i p) (b : Fin q) :
    ∃ f : DistributionSpace (patch A j), ∀ u, f u = bundleKernelAction K i j (single b u) v := by
  choose f hf using fun a => (tensor_maps (K.val i j a b)).2 (v a)
  refine ⟨∑ a, f a,fun u => ?_⟩
  rw [sum_apply,bundleKernelAction]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_eq_single b]
  · simp [single,hf]
  · intro d hd
    rw [show productTest (v a) (single b u d) = 0 by
      ext z
      change v a z.1 * single b u d z.2 = 0
      simp [single,hd],map_zero]

/-- Decompose a transpose output in chart test densities. -/
def DualOutput (K : BundleKernel B R) (i : A.Index) (v : Tests A i p)
    (N : ℕ) (s : Fin N → A.Index) (w : (k : Fin N) → Tests A (s k) q) : Prop :=
  ∀ j u, bundleKernelAction K i j u v =
    ∑ k, ∑ a, testPairing (fun x => components B (s k) j u x a) (w k a)

def DualRegular (K : BundleKernel B R) : Prop :=
  ∀ i v, ∃ N s w, DualOutput K i v N s w

theorem components_smooth (B : FrameBundle A q) (i j : A.Index) (u : Tests A j q) (a : Fin q) :
    ContDiffOn ℝ ∞ (fun x => components B i j u x a) (patch A i : Set _) := by
  intro x hx
  by_cases ho : x ∈ overlap A j i
  · have hm : MapsTo (transition A j i) (overlap A j i) (overlap A i j) := by
      intro y hy
      refine ⟨(A.chart j).map_source hy.2,?_⟩
      change (A.chart j).symm (A.chart j ((A.chart i).symm y)) ∈ (A.chart i).source
      rw [(A.chart j).left_inv hy.2]
      exact (A.chart i).map_target hy.1
    have hd : ContDiffOn ℝ ∞ (fun y => ∑ b, B.S i j (transition A j i y) a b *
        u b (transition A j i y)) (overlap A j i) :=
      ContDiffOn.sum fun b _ => ((B.smooth i j a b).comp (A.smooth j i) hm).mul
        ((u b).contDiff.comp_contDiffOn (A.smooth j i))
    apply ContDiffAt.contDiffWithinAt
    apply (hd.contDiffAt ((overlap_open A j i).mem_nhds ho)).congr_of_eventuallyEq
    filter_upwards [(overlap_open A j i).eventually_mem ho] with y hy
    rw [components,indicator_of_mem hy]
    rfl
  · let S := ⋃ b, (A.chart j).symm '' tsupport (u b)
    have hc : IsCompact S := isCompact_iUnion fun b =>
      (u b).hasCompactSupport.image_of_continuousOn
        ((A.chart j).continuousOn_symm.mono (u b).tsupport_subset)
    have hn : (A.chart i).symm x ∉ S := by
      intro h
      obtain ⟨b,y,hy,e⟩ := mem_iUnion.mp h
      apply ho
      refine ⟨hx,?_⟩
      change (A.chart i).symm x ∈ (A.chart j).source
      rw [← e]
      exact (A.chart j).map_target ((u b).tsupport_subset hy)
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [((A.chart i).continuousAt_symm hx).eventually
      (hc.isClosed.isOpen_compl.eventually_mem hn)] with y hy
    by_cases h : y ∈ overlap A j i
    · have hz (b) : u b (transition A j i y) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        exact fun h' => hy (mem_iUnion.mpr ⟨b,_,h',(A.chart j).left_inv h.2⟩)
      simp [components,indicator_of_mem h,hz,Matrix.mulVec,dotProduct]
    · rw [components,indicator_of_notMem h]; rfl

theorem components_int (B : FrameBundle A q) (i j : A.Index) (u : Tests A j q)
    (a : Fin q) (v : TestSpace (patch A i)) :
    Integrable (fun x => components B i j u x a * v x) (euclideanVolume n) := by
  unfold euclideanVolume
  refine Continuous.integrable_of_hasCompactSupport ?_ v.hasCompactSupport.mul_left
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ patch A i
  · exact ((components_smooth B i j u a).continuousOn.continuousAt
      ((patch A i).isOpen.mem_nhds hx)).mul v.continuous.continuousAt
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport v from fun h => hx (v.tsupport_subset h))] with y hy
    simp [hy]

theorem pairing_exchange {j i : A.Index} {u : Tests A j r} {v : Tests A i p}
    {N H : ℕ} {s : Fin N → A.Index} {w : (k : Fin N) → Tests A (s k) q}
    {t : Fin H → A.Index} {z : (k : Fin H) → Tests A (t k) q}
    (hw : Output L j u N s w) (hz : DualOutput K i v H t z)
    :
    ∑ b, bundleKernelAction K i (s b) (w b) v = ∑ k, bundleKernelAction L (t k) j u (z k) := by
  unfold DualOutput at hz
  unfold Output at hw
  simp_rw [hz,hw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold testPairing
  simp_rw [Finset.sum_mul]
  exact (integral_finsetSum _ (fun b _ => components_int B _ _ (w b) a (z k a))).symm

theorem separated_entry (P : TestSpace U → TestSpace V → ℂ)
    (h : ∀ u, ∃ f : DistributionSpace U, ∀ v, f v = P v u)
    (g : ∀ v, ∃ f : DistributionSpace V, ∀ u, f u = P v u) :
    ∃ Q : Entry U V, ∀ v u, Q (productTest v u) = P v u := by
  choose f hf using h
  choose d hd using g
  let F : TestSpace U →ₗ[ℂ] TestSpace V →ₗ[ℂ] ℂ := {
    toFun := fun v => (d v).toLinearMap
    map_add' := by
      intro v w
      ext u
      change d (v+w) u = d v u + d w u
      simp only [hd,← hf,map_add]
    map_smul' := by
      intro c v
      ext u
      change d (c • v) u = c • d v u
      simp only [hd,← hf,map_smul] }
  have hv (u) : Continuous (fun v => F v u) :=
    (f u).continuous.congr fun v => (hf u v).trans (hd v u).symm
  obtain ⟨Q,hQ,_⟩ := rectangle_kernel F hv (fun v => (d v).continuous)
  exact ⟨Q,fun v u => (hQ v u).trans (hd v u)⟩

theorem build_entry (C : Cutoffs A) (hl : BundleProperlySupported L)
    (h : Regular L) (g : DualRegular K) (i j : A.Index) (a : Fin p) (b : Fin r) :
    ∃ Q : Entry (patch A i) (patch A j), ∀ v u N s w, Output L j (single b u) N s w →
      Q (productTest v u) = ∑ k, bundleKernelAction K i (s k) (w k) (single a v) := by
  choose N s w hw using fun u => outputs C hl h j (single b u)
  let P := fun v u => ∑ k, bundleKernelAction K i (s u k) (w u k) (single a v)
  have hv (u) : ∃ f : DistributionSpace (patch A i), ∀ v, f v = P v u := by
    choose f hf using fun k => action_left K i (s u k) (w u k) a
    exact ⟨∑ k, f k,fun v => by simp [sum_apply,hf,P]⟩
  have hu (v) : ∃ f : DistributionSpace (patch A j), ∀ u, f u = P v u := by
    obtain ⟨H,t,z,hz⟩ := g i (single a v)
    choose f hf using fun k => action_right L (t k) j (z k) b
    refine ⟨∑ k, f k,fun u => ?_⟩
    exact (sum_apply _ _ _).trans
      ((Finset.sum_congr rfl fun k _ => hf k u).trans (pairing_exchange (hw u) hz).symm)
  obtain ⟨Q,hQ⟩ := separated_entry P hv hu
  refine ⟨Q,fun v u m t z ht => ?_⟩
  obtain ⟨H,idx,y,hy⟩ := g i (single a v)
  exact (hQ v u).trans ((pairing_exchange (hw u) hy).trans (pairing_exchange ht hy).symm)

def Entries (K : BundleKernel B R) (L : BundleKernel D B)
    (Q : (i j : A.Index) → Fin p → Fin r → Entry (patch A i) (patch A j)) : Prop :=
  ∀ i j a b v u N s w, Output L j (single b u) N s w →
    Q i j a b (productTest v u) = ∑ k, bundleKernelAction K i (s k) (w k) (single a v)

theorem split_input (L : BundleKernel D B) (i j : A.Index) (u : Tests A j r) (v : Tests A i q) :
    ∑ b, bundleKernelAction L i j (single b (u b)) v = bundleKernelAction L i j u v := by
  unfold bundleKernelAction
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single b]
  · simp [single]
  · intro d hd
    rw [show productTest (v a) (single b (u b) d) = 0 by
      ext z
      change v a z.1 * single b (u b) d z.2 = 0
      simp [single,hd],map_zero]

theorem split_output (K : BundleKernel B R) (i j : A.Index) (u : Tests A j q) (v : Tests A i p) :
    ∑ a, bundleKernelAction K i j u (single a (v a)) = bundleKernelAction K i j u v := by
  unfold bundleKernelAction
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single a]
  · simp [single]
  · intro c hc
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [show productTest (single a (v a) c) (u b) = 0 by
      ext z
      change single a (v a) c z.1 * u b z.2 = 0
      simp [single,hc],map_zero]

theorem entries_action (C : Cutoffs A) (hl : BundleProperlySupported L)
    (h : Regular L) (g : DualRegular K) {Q} (he : Entries K L Q)
    {j : A.Index} {u : Tests A j r} {N s w} (hw : Output L j u N s w)
    (i : A.Index) (v : Tests A i p) :
    ∑ a, ∑ b, Q i j a b (productTest (v a) (u b)) =
      ∑ k, bundleKernelAction K i (s k) (w k) v := by
  have row (a : Fin p) : ∑ b, Q i j a b (productTest (v a) (u b)) =
      ∑ k, bundleKernelAction K i (s k) (w k) (single a (v a)) := by
    obtain ⟨H,t,z,hz⟩ := g i (single a (v a))
    rw [pairing_exchange hw hz]
    simp_rw [← split_input L _ j u]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k b =>
      bundleKernelAction L (t k) j (single b (u b)) (z k))]
    refine Finset.sum_congr rfl fun b _ => ?_
    obtain ⟨P,l,y,hy⟩ := outputs C hl h j (single b (u b))
    exact (he i j a b _ _ P l y hy).trans (pairing_exchange hy hz)

  rw [Finset.sum_congr rfl (fun a _ => row a),Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => split_output K i (s k) (w k) v
private def common (A : SmoothAtlas n) (i j : A.Index) : Opens (E n) :=
  ⟨overlap A i j,(A.chart j).symm.isOpen_inter_preimage (A.chart i).open_source⟩

private theorem common_le (A : SmoothAtlas n) (i j : A.Index) : common A i j ≤ patch A j :=
  fun _ h => h.1

private theorem common_self (i : A.Index) {x} (h : x ∈ patch A i) : x ∈ common A i i :=
  ⟨h,(A.chart i).map_target h⟩

private theorem trans_maps (A : SmoothAtlas n) (i j : A.Index) :
    MapsTo (transition A i j) (common A i j) (common A j i) := by
  intro t h
  refine ⟨(A.chart i).map_source h.2,?_⟩
  change (A.chart i).symm (A.chart i ((A.chart j).symm t)) ∈ (A.chart j).source
  rw [(A.chart i).left_inv h.2]
  exact (A.chart j).map_target h.1

private theorem trans_inv (A : SmoothAtlas n) (i j : A.Index) (t) (h : t ∈ common A i j) :
    transition A j i (transition A i j t) = t := by
  unfold transition
  rw [(A.chart i).left_inv h.2,(A.chart j).right_inv h.1]

private def chartChange (A : SmoothAtlas n) (i j : A.Index) :
    P102.U4.SmoothChart (common A j i) (common A i j) :=
  ⟨transition A i j,transition A j i,trans_maps A i j,trans_maps A j i,
    trans_inv A i j,trans_inv A j i,A.smooth i j,A.smooth j i⟩
namespace Extension
variable {n : ℕ} {A : SmoothAtlas n}
abbrev Pair (n : ℕ) := E n × E n
abbrev Fixed (S : Compacts (Pair n)) := ContDiffMapSupportedIn (Pair n) ℂ ⊤ S
variable {W : Set (Pair n)} {g : Pair n → ℂ} {F : Pair n → Pair n}

private def pull (W : Set (Pair n)) (g : Pair n → ℂ) (F : Pair n → Pair n)
    (φ : Pair n → ℂ) := W.indicator (fun x => g x * φ (F x))

private theorem pullSmooth (ho : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (hf : ContDiffOn ℝ ∞ F W)
    {φ : Pair n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hs : tsupport (pull W g F φ) ⊆ W) :
    ContDiff ℝ ∞ (pull W g F φ) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ W
  · refine ((hg.contDiffAt (ho.mem_nhds hz)).mul (hφ.contDiffAt.comp z
      (hf.contDiffAt (ho.mem_nhds hz)))).congr_of_eventuallyEq ?_
    exact eventually_of_mem (ho.mem_nhds hz) fun _ h => indicator_of_mem h _
  · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport _).isOpen_compl.eventually_mem (mt (@hs z) hz)] with w hw
    exact image_eq_zero_of_notMem_tsupport hw

private theorem compactBound {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Pair n → Y} (ho : IsOpen W) (hf : ContDiffOn ℝ ∞ f W)
    (D : Compacts (Pair n)) (hd : (D : Set _) ⊆ W) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i ≤ m, ∀ x ∈ D, ‖iteratedFDerivWithin ℝ i f W x‖ ≤ C := by
  choose c hc using fun i : Fin (m+1) => D.isCompact.exists_bound_of_continuousOn
    ((hf.continuousOn_iteratedFDerivWithin (m := i.val) (by simp) ho.uniqueDiffOn).mono hd)
  let a := fun i => |c i|
  have hn : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨1 + ∑ i, a i,by linarith,?_⟩
  intro i hi x hx
  let j : Fin (m+1) := ⟨i,by omega⟩
  have e : a j ≤ ∑ i, a i := Finset.single_le_sum (f := a) (fun i _ => abs_nonneg _)
    (Finset.mem_univ j)
  exact (hc j x hx).trans ((le_abs_self _).trans (e.trans (by linarith)))

private def pullStage (ho : IsOpen W) (hg : ContDiffOn ℝ ∞ g W) (hf : ContDiffOn ℝ ∞ F W)
    (S D : Compacts (Pair n)) (hd : (D : Set _) ⊆ W)
    (hs : ∀ φ : Fixed S, tsupport (pull W g F φ) ⊆ D) :
    Fixed S →L[ℂ] Fixed D := by
  refine ContDiffMapSupportedIn.mkCLM ℂ (fun φ => pull W g F φ)
    (fun φ ψ x => ?_) (fun c φ x => ?_)
    (fun φ => pullSmooth ho hg hf φ.contDiff ((hs φ).trans hd))
    (fun φ x hx => image_eq_zero_of_notMem_tsupport (fun h => hx (hs φ h))) ?_
  · by_cases h : x ∈ W <;> simp [pull,h,mul_add]
  · by_cases h : x ∈ W <;> simp [pull,h,mul_left_comm]
  intro m _
  obtain ⟨A,hA,ba⟩ := compactBound ho hg D hd m
  obtain ⟨B,hB,bb⟩ := compactBound ho hf D hd m
  have ha : 0 ≤ A := by linarith
  have hb : 0 ≤ B := by linarith
  let C := ∑ i ∈ Finset.range (m+1), (m.choose i : ℝ) * A * (m-i).factorial * B ^ (m-i)
  refine ⟨Finset.Iic m,C,Finset.sum_nonneg (fun i _ => by positivity),?_⟩
  intro φ x hx
  let N := (Finset.Iic m).sup (ContDiffMapSupportedIn.seminorm ℂ (Pair n) ℂ ⊤ S)
  have e : EqOn (pull W g F φ) (fun y => g y * φ (F y)) W := fun _ h => indicator_of_mem h _
  rw [← iteratedFDerivWithin_of_isOpen m ho (hd hx), iteratedFDerivWithin_congr e (hd hx) m]
  have bound (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDerivWithin ℝ j (φ ∘ F) W x‖ ≤ j.factorial * N φ * B ^ j := by
    apply norm_iteratedFDerivWithin_comp_le φ.contDiff.contDiffOn hf (by simp)
      uniqueDiffOn_univ ho.uniqueDiffOn (mapsTo_univ _ _) (hd hx)
    · intro i hi
      rw [iteratedFDerivWithin_univ]
      exact (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ).trans
        ((Finset.le_sup (f := ContDiffMapSupportedIn.seminorm ℂ (Pair n) ℂ ⊤ S)
          (Finset.mem_Iic.mpr (hi.trans hj))) φ)
    · intro i hi hij
      exact (bb i (hij.trans hj) x hx).trans (by simpa using pow_le_pow_right₀ hB hi)
  refine (norm_iteratedFDerivWithin_mul_le hg (φ.contDiff.comp_contDiffOn hf)
    ho.uniqueDiffOn (hd hx) (by simp)).trans ?_
  unfold C
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (ba i hi' x hx) (by positivity))
    (bound (m-i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)) ?_
  change _ ≤ _ * N φ
  exact le_of_eq (by ring)

private theorem pullMap {U V : Opens (Pair n)} (ho : IsOpen W) (hW : W ⊆ U)
    (hg : ContDiffOn ℝ ∞ g W) (hf : ContDiffOn ℝ ∞ F W)
    (hs : ∀ S : Compacts (Pair n), (S : Set (Pair n)) ⊆ V → ∃ D : Compacts (Pair n),
      (D : Set _) ⊆ W ∧ ∀ φ : Fixed S, tsupport (pull W g F φ) ⊆ D) :
    ∃ L : TestFunction V ℂ ⊤ →L[ℂ] TestFunction U ℂ ⊤,
      ∀ φ, ⇑(L φ) = pull W g F φ := by
  choose D hd h using hs
  let ψ := fun φ : TestFunction V ℂ ⊤ =>
    let S : Compacts (Pair n) := ⟨tsupport φ,φ.hasCompactSupport⟩
    let v : Fixed S := .of_support_subset φ.contDiff subset_closure
    TestFunction.ofSupportedIn ((hd S φ.tsupport_subset).trans hW)
      (pullStage ho hg hf S _ (hd S φ.tsupport_subset) (h S φ.tsupport_subset) v)
  refine ⟨TestFunction.limitCLM ℂ ψ (fun S hS =>
    (TestFunction.ofSupportedInCLM ℂ ((hd S hS).trans hW)).comp
      (pullStage ho hg hf S _ (hd S hS) (h S hS))) ?_,fun _ => rfl⟩
  intro S hS φ
  ext z
  rfl

abbrev Idx (A : SmoothAtlas n) := A.Index × A.Index
abbrev box (A : SmoothAtlas n) (I : Idx A) := rectangle (patch A I.1) (patch A I.2)
abbrev Test (A : SmoothAtlas n) (I : Idx A) := TestFunction (box A I) ℂ ⊤
def dom (A : SmoothAtlas n) (I J : Idx A) := overlap A I.1 J.1 ×ˢ overlap A I.2 J.2
def move (A : SmoothAtlas n) (I J : Idx A) :=
  Prod.map (transition A I.1 J.1) (transition A I.2 J.2)

variable {I J H : Idx A} {z : Pair n} {r s : ℕ}
private theorem op (A : SmoothAtlas n) (I J : Idx A) : IsOpen (dom A I J) :=
  (common A I.1 J.1).isOpen.prod (common A I.2 J.2).isOpen

private theorem incl (A : SmoothAtlas n) (I J : Idx A) : dom A I J ⊆ box A J :=
  fun _ h => ⟨h.1.1,h.2.1⟩

private theorem moved (hz : z ∈ dom A I J) : move A I J z ∈ dom A J I :=
  ⟨trans_maps A I.1 J.1 hz.1,trans_maps A I.2 J.2 hz.2⟩

private theorem back (hz : z ∈ dom A I J) : move A J I (move A I J z) = z :=
  Prod.ext (trans_inv A I.1 J.1 _ hz.1) (trans_inv A I.2 J.2 _ hz.2)

private theorem move_smooth (A : SmoothAtlas n) (I J : Idx A) :
    ContDiffOn ℝ ∞ (move A I J) (dom A I J) :=
  ((A.smooth _ _).comp contDiffOn_fst (fun _ h => h.1)).prodMk
    ((A.smooth _ _).comp contDiffOn_snd (fun _ h => h.2))

private theorem jac_smooth (A : SmoothAtlas n) (i j : A.Index) :
    ContDiffOn ℝ ∞ (absJacobian (transition A i j)) (overlap A i j) :=
  (chartChange A j i).inverseJacobian_smooth

variable (B : FrameBundle A r) (R : FrameBundle A s)
private def wt (I J : Idx A) (a : Fin s) (b : Fin r) (c : Fin s) (d : Fin r) (z : Pair n) :=
  R.S I.1 J.1 z.1 a c * B.S J.2 I.2 (transition A I.2 J.2 z.2) d b *
    (absJacobian (transition A I.1 J.1) z.1 : ℂ)

private theorem wt_smooth (I J : Idx A) (a b c d) :
    ContDiffOn ℝ ∞ (wt B R I J a b c d) (dom A I J) :=
  (((R.smooth _ _ a c).comp contDiffOn_fst (fun _ h => h.1)).mul
    (((B.smooth _ _ d b).comp (A.smooth I.2 J.2) (trans_maps A I.2 J.2)).comp
      contDiffOn_snd (fun _ h => h.2))).mul
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      ((jac_smooth A I.1 J.1).comp contDiffOn_fst (fun _ h => h.1)))


abbrev window (A : SmoothAtlas n) (I J : Idx A) :=
  rectangle (common A J.1 I.1) (common A J.2 I.2)

private theorem transferMap (I J : Idx A) (a b c d) :
    ∃ T : TestFunction (window A I J) ℂ ⊤ →L[ℂ] Test A J,
      ∀ φ, ⇑(T φ) = pull (dom A I J) (wt B R I J a b c d) (move A I J) φ := by
  apply pullMap (op A I J) (incl A I J) (wt_smooth B R _ _ _ _ _ _) (move_smooth A I J)
  intro S hS
  let D : Compacts (Pair n) := ⟨move A J I '' (S : Set _),
    S.isCompact.image_of_continuousOn ((move_smooth A J I).continuousOn.mono hS)⟩
  refine ⟨D,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    exact moved (hS hz)
  · intro φ
    apply closure_minimal _ D.isCompact.isClosed
    intro z hz
    change pull _ _ _ _ z ≠ 0 at hz
    unfold pull at hz
    by_cases h : z ∈ dom A I J
    · rw [indicator_of_mem h] at hz
      exact ⟨_,Classical.byContradiction fun hn => right_ne_zero_of_mul hz (φ.zero_on_compl hn),back h⟩
    · exact (hz (indicator_of_notMem h _)).elim

private theorem transferTest (i k : A.Index) (v : TestSpace (patch A i))
    (hv : tsupport v ⊆ overlap A k i) (f : E n → ℂ)
    (hf : ContDiffOn ℝ ∞ f (overlap A i k)) :
    ∃ w : TestSpace (patch A k), ⇑w = (overlap A i k).indicator
      (fun x => f x * v (transition A i k x)) := by
  let g := (overlap A i k).indicator (fun x => f x * v (transition A i k x))
  have hc := v.hasCompactSupport.image_of_continuousOn ((A.smooth k i).continuousOn.mono hv)
  have hs : tsupport g ⊆ transition A k i '' tsupport v := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    change (overlap A i k).indicator _ x ≠ 0 at hx
    by_cases h : x ∈ overlap A i k
    · rw [indicator_of_mem h] at hx
      exact ⟨_,subset_tsupport v (right_ne_zero_of_mul hx),reverse_transition h⟩
    · exact (hx (indicator_of_notMem h _)).elim
  have ht : tsupport g ⊆ overlap A i k := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := hs hx
    exact trans_maps A k i (hv hy)
  refine ⟨⟨g,?_,hc.of_isClosed_subset (isClosed_tsupport _) hs,
    fun _ h => (ht h).1⟩,rfl⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h : x ∈ overlap A i k
  · have ho := (overlap_open A i k).mem_nhds h
    apply ((hf.mul (v.contDiff.comp_contDiffOn (A.smooth i k))).contDiffAt ho).congr_of_eventuallyEq
    exact eventually_of_mem ho fun y hy => indicator_of_mem hy _
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun hx => h (ht hx)))

def OutTest (i k : A.Index) (a : Fin s) (v : TestSpace (patch A i)) (w : Tests A k s) :=
  ∀ c, ⇑(w c) = (overlap A i k).indicator (fun x =>
    (R.S i k x a c * (absJacobian (transition A i k) x : ℂ)) * v (transition A i k x))

def InTest (j l : A.Index) (b : Fin r) (u : TestSpace (patch A j)) (z : Tests A l r) :=
  ∀ d, ⇑(z d) = (overlap A j l).indicator (fun y =>
    B.S l j (transition A j l y) d b * u (transition A j l y))

theorem outTest (i k : A.Index) (a : Fin s) (v : TestSpace (patch A i))
    (hv : tsupport v ⊆ overlap A k i) : ∃ w, OutTest R i k a v w := by
  exact Classical.axiomOfChoice fun c => transferTest i k v hv _
    ((R.smooth i k a c).mul (Complex.ofRealCLM.contDiff.comp_contDiffOn (jac_smooth A i k)))

theorem inTest (j l : A.Index) (b : Fin r) (u : TestSpace (patch A j))
    (hu : tsupport u ⊆ overlap A l j) : ∃ z, InTest B j l b u z := by
  exact Classical.axiomOfChoice fun d => transferTest j l u hu _
    ((B.smooth l j d b).comp (A.smooth j l) (trans_maps A j l))

variable {B R} {i j k l : A.Index} {a : Fin s} {b : Fin r}
  {v : TestSpace (patch A i)} {u : TestSpace (patch A j)}
  {w : Tests A k s} {z' : Tests A l r}

private theorem tensor_pull (hw : OutTest R i k a v w) (hz : InTest B j l b u z')
    (c d) : pull (dom A (i,j) (k,l)) (wt B R (i,j) (k,l) a b c d)
      (move A (i,j) (k,l)) (productTest v u) = ⇑(productTest (w c) (z' d)) := by
  funext x
  change _ = w c x.1 * z' d x.2
  rw [hw,hz]
  unfold pull
  by_cases h : x ∈ dom A (i,j) (k,l)
  · rw [indicator_of_mem h,indicator_of_mem h.1,indicator_of_mem h.2]
    change R.S i k x.1 a c * B.S l j (transition A j l x.2) d b *
      (absJacobian (transition A i k) x.1 : ℂ) *
      (v (transition A i k x.1) * u (transition A j l x.2)) = _
    ring
  · rw [indicator_of_notMem h]
    by_cases hi : x.1 ∈ overlap A i k
    · rw [indicator_of_notMem (show x.2 ∉ overlap A j l from fun hj => h ⟨hi,hj⟩),mul_zero]
    · rw [indicator_of_notMem hi,zero_mul]

private theorem pull_formula (φ : RectangleTest (patch A i) (patch A j)) (c d) :
    pull (dom A (i,j) (k,l)) (wt B R (i,j) (k,l) a b c d) (move A (i,j) (k,l)) φ =
    (overlap A i k ×ˢ overlap A j l).indicator (fun x =>
      R.S i k x.1 a c * B.S l j (transition A j l x.2) d b *
      φ (transition A i k x.1,transition A j l x.2) * (absJacobian (transition A i k) x.1 : ℂ)) := by
  unfold pull dom move wt
  congr 1
  funext x
  dsimp
  ring_nf; rfl

theorem tensor_transform (P : BundleKernel B R) (hv : tsupport v ⊆ overlap A k i)
    (hu : tsupport u ⊆ overlap A l j) (hw : OutTest R i k a v w) (hz : InTest B j l b u z') :
    P.val i j a b (productTest v u) = bundleKernelAction P k l z' w := by
  have hs : tsupport (productTest v u) ⊆ overlap A k i ×ˢ overlap A l j := by
    apply Subset.trans _ (Set.prod_mono hv hu)
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro x hx
    change v x.1 * u x.2 ≠ 0 at hx
    exact ⟨subset_tsupport v (left_ne_zero_of_mul hx),subset_tsupport u (right_ne_zero_of_mul hx)⟩
  obtain ⟨ψ,hψ,eq⟩ := P.glue i j k l a b _ hs
  rw [eq,bundleKernelAction]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
  apply TestFunction.ext
  exact congrFun ((hψ c d).trans ((pull_formula (B := B) (R := R) (a := a) (b := b)
    (k := k) (l := l) (productTest v u) c d).symm.trans (tensor_pull hw hz c d)))

theorem self_in (B : FrameBundle A r) (b : Fin r) (u : TestSpace (patch A j)) :
    InTest B j j b u (single b u) := by
  intro d
  funext y
  by_cases hy : y ∈ patch A j
  · have ho : y ∈ overlap A j j := common_self j hy
    rw [indicator_of_mem ho,transition,(A.chart j).right_inv hy,B.unit j y hy]
    by_cases h : d = b <;> simp [single,Matrix.one_apply,h]
  · rw [indicator_of_notMem (show y ∉ overlap A j j from fun h => hy h.1)]
    by_cases h : d = b <;> simp [single,h,image_eq_zero_of_notMem_tsupport
      (show y ∉ tsupport u from fun h => hy (u.tsupport_subset h))]

theorem self_out (R : FrameBundle A s) (a : Fin s) (v : TestSpace (patch A i)) :
    OutTest R i i a v (single a v) := by
  intro c
  funext x
  by_cases hx : x ∈ patch A i
  · have he : transition A i i =ᶠ[𝓝 x] id :=
      eventually_of_mem ((patch A i).isOpen.mem_nhds hx) fun _ h => (A.chart i).right_inv h
    have hj : absJacobian (transition A i i) x = 1 := by
      rw [absJacobian,he.fderiv_eq,fderiv_id]
      simp
    rw [indicator_of_mem (show x ∈ overlap A i i from common_self i hx),hj,he.self_of_nhds,R.unit i x hx]
    by_cases h : c = a
    · subst c; simp [single]
    · simp [single,h,Matrix.one_apply,Ne.symm h]
  · rw [indicator_of_notMem (show x ∉ overlap A i i from fun h => hx h.1)]
    by_cases h : c = a <;> simp [single,h,image_eq_zero_of_notMem_tsupport
      (show x ∉ tsupport v from fun h => hx (v.tsupport_subset h))]

theorem output_change (P : BundleKernel B R) (hv : tsupport v ⊆ overlap A k i)
    (hw : OutTest R i k a v w) (j : A.Index) (u : Tests A j r) :
    bundleKernelAction P i j u (single a v) = bundleKernelAction P k j u w := by
  rw [← split_input P i j u,← split_input P k j u]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [action_single]
  exact tensor_transform P hv (fun _ h => common_self j ((u b).tsupport_subset h))
    hw (self_in B b (u b))

theorem input_change (P : BundleKernel B R) (hu : tsupport u ⊆ overlap A l j)
    (hz : InTest B j l b u z') (i : A.Index) (v : Tests A i s) :
    bundleKernelAction P i j (single b u) v = bundleKernelAction P i l z' v := by
  rw [← split_output P i j _ v,← split_output P i l _ v]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [action_single]
  exact tensor_transform P (fun _ h => common_self i ((v a).tsupport_subset h)) hu
    (self_out R a (v a)) hz

variable {p q : ℕ} {D : FrameBundle A r} {B : FrameBundle A q} {R : FrameBundle A p}
  {K : BundleKernel B R} {L : BundleKernel D B}

theorem entries_transform (C : Cutoffs A) (hl : BundleProperlySupported L)
    (h : Regular L) (g : DualRegular K) {Q} (he : Entries K L Q)
    {a : Fin p} {b : Fin r} {w : Tests A k p} {z : Tests A l r}
    (hv : tsupport v ⊆ overlap A k i) (hu : tsupport u ⊆ overlap A l j)
    (hw : OutTest R i k a v w) (hz : InTest D j l b u z) :
    Q i j a b (productTest v u) = ∑ c, ∑ d, Q k l c d (productTest (w c) (z d)) := by
  obtain ⟨N,t,f,hf⟩ := outputs C hl h j (single b u)
  have hf' : Output L l z N t f := by
    intro m y
    rw [← input_change L hu hz]
    exact hf m y
  rw [he i j a b v u N t f hf,entries_action C hl h g he hf']
  exact Finset.sum_congr rfl fun m _ => output_change K hv hw _ _

set_option maxHeartbeats 800000 in
theorem assemble (C : Cutoffs A) (hl : BundleProperlySupported L)
    (h : Regular L) (g : DualRegular K) {Q} (he : Entries K L Q) :
    ∃ M : BundleKernel D R, M.val = Q := by
  refine ⟨⟨Q,?_⟩,rfl⟩
  intro i j k l a b φ hφ
  choose T ht using transferMap D R (i,j) (k,l) a b
  let X := common A k i
  let Y := common A l j
  let e : RectangleTest X Y →L[ℂ] RectangleTest (patch A i) (patch A j) :=
    TestFunction.monoCLM ℂ
  have ev (ψ : RectangleTest X Y) : ⇑(e ψ) = ⇑ψ := by
    have sub : rectangle X Y ≤ rectangle (patch A i) (patch A j) :=
      Set.prod_mono (common_le A k i) (common_le A l j)
    rw [show e = TestFunction.monoCLM ℂ from rfl,TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,sub⟩]
  have eq : (Q i j a b).comp e = ∑ c, ∑ d, (Q k l c d).comp (T c d) := by
    apply entry_ext
    intro v u
    let v' : TestSpace (patch A i) := ⟨v,v.contDiff,v.hasCompactSupport,
      v.tsupport_subset.trans (common_le A k i)⟩
    let u' : TestSpace (patch A j) := ⟨u,u.contDiff,u.hasCompactSupport,
      u.tsupport_subset.trans (common_le A l j)⟩
    obtain ⟨w,hw⟩ := outTest R i k a v' v.tsupport_subset
    obtain ⟨z,hz⟩ := inTest D j l b u' u.tsupport_subset
    have ev' : e (productTest v u) = productTest v' u' :=
      TestFunction.ext fun x => congrFun (ev _) x
    simp only [ContinuousLinearMap.comp_apply,ev',sum_apply]
    refine (entries_transform (v := v') (u := u') C hl h g he v.tsupport_subset u.tsupport_subset hw hz).trans ?_
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => congrArg _ ?_
    exact TestFunction.ext (congrFun ((tensor_pull hw hz c d).symm.trans (ht c d (productTest v u)).symm))
  let ψ : RectangleTest X Y := ⟨φ,φ.contDiff,φ.hasCompactSupport,hφ⟩
  refine ⟨fun c d => T c d ψ,fun c d => (ht c d ψ).trans
    (pull_formula (B := D) (R := R) (i := i) (j := j) (k := k) (l := l)
      (a := a) (b := b) φ c d),?_⟩
  have eφ : e ψ = φ := TestFunction.ext fun x => congrFun (ev ψ) x
  have hq := DFunLike.congr_fun eq ψ
  simpa only [ContinuousLinearMap.comp_apply,eφ,sum_apply] using hq

end Extension

theorem of_regular (C : Cutoffs A) (hk : BundleProperlySupported K)
    (hl : BundleProperlySupported L) (h : Regular L) (g : DualRegular K) :
    (∃ M, Product K L M) ∧ ∀ M, Product K L M → BundleProperlySupported M := by
  choose Q hQ using build_entry C hl h g
  obtain ⟨M,hM⟩ := Extension.assemble C hl h g (Q := Q) hQ
  refine ⟨⟨M,fun j u => ⟨outputs C hl h j u,?_⟩⟩,
    fun _ => proper_of_controlled hk hl (controlled C hl h)⟩
  intro N s w hw i v
  exact entries_action C hl h g (Q := M.val) (by rw [hM]; exact hQ) hw i v

namespace Local
open Composition ProperAction KernelLimit AmplitudeReduction
open private pair_comm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction

def cut (χ v : TestSpace U) : TestSpace U := multiplyTest χ (toFull v)

lemma cut_val (χ v : TestSpace U) (x) : cut χ v x = v x * χ x := rfl

lemma cut_one (v : TestSpace U) : ∃ χ : TestSpace U, cut χ v = v := by
  obtain ⟨χ,hχ⟩ := compact_cutoff v.hasCompactSupport v.tsupport_subset
  refine ⟨χ,TestFunction.ext fun x => ?_⟩
  rw [cut_val]
  by_cases h : x ∈ tsupport v
  · rw [(hχ x h).self_of_nhds,mul_one]
  · rw [image_eq_zero_of_notMem_tsupport h,zero_mul]

def Represents (F : TestSpace U → ℂ) := ∃ w : TestSpace U, ∀ v, F v = pairCLM v w

lemma represents_sum {d : ℕ} {F : Fin d → TestSpace U → ℂ} (h : ∀ a, Represents (F a)) :
    Represents (fun v => ∑ a, F a v) := by
  unfold Represents at h
  choose w hw using h
  refine ⟨∑ a, w a,fun v => ?_⟩
  simp only [hw,map_sum]

lemma represents_add {F G : TestSpace U → ℂ} (h : Represents F) (g : Represents G) :
    Represents (fun v => F v + G v) := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  exact ⟨x+y,fun v => by simp only [hx,hy,map_add]⟩

lemma amp_rep {m : ℝ} {p : E n × E n × E n → ℂ} {K : Kernel U}
    (hp : IsAmplitude U m p) (hK : IsAmplitudeKernel p K) (χ u : TestSpace U) :
    Represents (fun v => kernelAction K u (cut χ v)) := by
  obtain ⟨ψ,hψ⟩ := cut_one u
  obtain ⟨a,ha,hs,he⟩ := localized_amplitude hp hK χ ψ
  have sub : tsupport (Op a (toFull u)) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    apply hx
    simp [Op,inverseFourier,hs x hn]
  refine ⟨⟨_,smooth_op ha (toFull u),IsCompact.of_isClosed_subset
    χ.hasCompactSupport (isClosed_tsupport _) sub,sub.trans χ.tsupport_subset⟩,fun v => ?_⟩
  rw [pair_apply]
  have e := he (toFull u) (toFull v)
  change kernelAction K (cut ψ u) (cut χ v) = _ at e
  rw [hψ] at e
  exact e

lemma amp_both {m : ℝ} {p : E n × E n × E n → ℂ} {K : Kernel U}
    (hp : IsAmplitude U m p) (hK : IsAmplitudeKernel p K) (χ u : TestSpace U) :
    Represents (fun v => kernelAction K u (cut χ v)) ∧
    Represents (fun v => kernelAction K (cut χ v) u) := by
  obtain ⟨Q,hQ,_⟩ := distributionLimit (transpose_amp hp)
  refine ⟨amp_rep hp hK χ u,?_⟩
  have e := amp_rep (transpose_amp hp) hQ χ u
  rw [← transpose_action hK hQ] at e
  exact e

lemma square_both {m : ℝ} {K : Kernel U} (h : IsPsi m K) (χ u : TestSpace U) :
    Represents (fun v => K (productTest (cut χ v) u)) ∧
    Represents (fun v => K (productTest u (cut χ v))) := by
  obtain ⟨ψ,hψ⟩ := cut_one u
  obtain ⟨p,P,hp,hP,e⟩ := local_rectangle h χ ψ
  have he (v : TestSpace U) := e (toFull u) (toFull v)
  change ∀ v, kernelAction K (cut ψ u) (cut χ v) = kernelAction P (cut ψ u) (cut χ v) ∧
    kernelAction K (cut χ v) (cut ψ u) = kernelAction P (cut χ v) (cut ψ u) at he
  simp only [hψ] at he
  obtain ⟨⟨f,hf⟩,⟨g,hg⟩⟩ := amp_both hp hP χ u
  exact ⟨⟨f,fun v => (he v).1.trans (hf v)⟩,⟨g,fun v => (he v).2.trans (hg v)⟩⟩

lemma smooth_integrals (χ : TestSpace U) (u : TestSpace V)
    {g : Base n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hs : ∀ z, g z ≠ 0 → z.1 ∈ tsupport χ ∧ z.2 ∈ tsupport u) :
    Represents (U := U) (fun v => ∫ z, g z * v z.1 ∂(euclideanVolume n).prod (euclideanVolume n)) ∧
    Represents (U := V) (fun v => ∫ z, g z * v z.2 ∂(euclideanVolume n).prod (euclideanVolume n)) := by
  obtain ⟨p,hp,he⟩ := smooth_amplitude hg ⊤ 0
  obtain ⟨P,hP,_⟩ := distributionLimit hp
  obtain ⟨η,hη⟩ := compact_cutoff χ.hasCompactSupport χ.tsupport_subset
  obtain ⟨θ,hθ⟩ := compact_cutoff u.hasCompactSupport u.tsupport_subset
  obtain ⟨f,hf⟩ := (amp_both hp hP (toFull η) (toFull θ)).1
  obtain ⟨d,hd⟩ := (amp_both hp hP (toFull θ) (toFull η)).2
  constructor
  · refine ⟨multiplyTest η f,fun v => ?_⟩
    have e := hf (toFull (cut η v))
    dsimp only at e ⊢
    rw [kernelAction,he P hP,pair_apply] at e
    rw [pair_apply,show testPairing (multiplyTest η f) v = testPairing f (toFull (cut η v)) by
      apply integral_congr_ae
      filter_upwards with x
      change f x * η x * v x = f x * (v x * η x)
      ring,← e]
    apply integral_congr_ae
    filter_upwards with z
    change g z * v z.1 = g z * (v z.1 * η z.1 * η z.1 * θ z.2)
    by_cases h : g z = 0
    · simp [h]
    · simp [(hη _ (hs z h).1).self_of_nhds,(hθ _ (hs z h).2).self_of_nhds]
  · refine ⟨multiplyTest θ d,fun v => ?_⟩
    have e := hd (toFull (cut θ v))
    dsimp only at e ⊢
    rw [kernelAction,he P hP,pair_apply] at e
    rw [pair_apply,show testPairing (multiplyTest θ d) v = testPairing d (toFull (cut θ v)) by
      apply integral_congr_ae
      filter_upwards with x
      change d x * θ x * v x = d x * (v x * θ x)
      ring,← e]
    apply integral_congr_ae
    filter_upwards with z
    change g z * v z.2 = g z * (η z.1 * (v z.2 * θ z.2 * θ z.2))
    by_cases h : g z = 0
    · simp [h]
    · simp [(hη _ (hs z h).1).self_of_nhds,(hθ _ (hs z h).2).self_of_nhds]

lemma separated (h : BundleSmoothOffDiagonal K) (i j : A.Index) (a b)
    (χ : TestSpace (patch A i)) (ψ : TestSpace (patch A j))
    (sep : ∀ x ∈ tsupport χ, ∀ y ∈ tsupport ψ, (A.chart i).symm x ≠ (A.chart j).symm y) :
    Represents (fun v => K.val i j a b (productTest (cut χ v) ψ)) ∧
    Represents (fun u => K.val i j a b (productTest χ (cut ψ u))) := by
  let W := {z : E n × E n | z ∈ rectangle (patch A i) (patch A j) ∧
      (A.chart i).symm z.1 ≠ (A.chart j).symm z.2}
  have ho : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hc : ContinuousAt (fun t : E n × E n => ((A.chart i).symm t.1,(A.chart j).symm t.2)) z :=
      ((A.chart i).continuousAt_symm hz.1.1).comp continuousAt_fst |>.prodMk
        (((A.chart j).continuousAt_symm hz.1.2).comp continuousAt_snd)
    exact inter_mem ((rectangle (patch A i) (patch A j)).isOpen.mem_nhds hz.1)
      (hc (isClosed_diagonal.isOpen_compl.mem_nhds hz.2))
  obtain ⟨f,hf,he⟩ := h i j a b
  let g := fun z : E n × E n => f z * (χ z.1 * ψ z.2)
  have hs : tsupport χ ×ˢ tsupport ψ ⊆ W := fun z hz =>
    ⟨⟨χ.tsupport_subset hz.1,ψ.tsupport_subset hz.2⟩,sep _ hz.1 _ hz.2⟩
  have hb (z) (hz : g z ≠ 0) : z.1 ∈ tsupport χ ∧ z.2 ∈ tsupport ψ :=
    ⟨subset_tsupport χ (left_ne_zero_of_mul (right_ne_zero_of_mul hz)),
     subset_tsupport ψ (right_ne_zero_of_mul (right_ne_zero_of_mul hz))⟩
  have hg : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ W
    · exact (hf.contDiffAt (ho.mem_nhds hz)).mul (productTest χ ψ).contDiff.contDiffAt
    · exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp
        (fun h' => hz (hs (closure_minimal (fun t ht => hb t ht)
          ((isClosed_tsupport χ).prod (isClosed_tsupport ψ)) h'))))
  obtain ⟨⟨w,hw⟩,⟨z,hz⟩⟩ := smooth_integrals χ ψ hg hb
  constructor
  · refine ⟨w,fun v => ?_⟩
    have sub : tsupport (productTest (cut χ v) ψ) ⊆ W := by
      apply Subset.trans _ hs
      apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
      intro t ht
      change v t.1 * χ t.1 * ψ t.2 ≠ 0 at ht
      exact ⟨subset_tsupport χ (right_ne_zero_of_mul (left_ne_zero_of_mul ht)),
        subset_tsupport ψ (right_ne_zero_of_mul ht)⟩
    dsimp only
    rw [he _ sub,← hw]
    apply integral_congr_ae
    filter_upwards with t
    change f t * (v t.1 * χ t.1 * ψ t.2) = f t * (χ t.1 * ψ t.2) * v t.1
    ring
  · refine ⟨z,fun u => ?_⟩
    have sub : tsupport (productTest χ (cut ψ u)) ⊆ W := by
      apply Subset.trans _ hs
      apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
      intro t ht
      change χ t.1 * (u t.2 * ψ t.2) ≠ 0 at ht
      exact ⟨subset_tsupport χ (left_ne_zero_of_mul ht),
        subset_tsupport ψ (right_ne_zero_of_mul (right_ne_zero_of_mul ht))⟩
    dsimp only
    rw [he _ sub,← hz]
    apply integral_congr_ae
    filter_upwards with t
    change f t * (χ t.1 * (u t.2 * ψ t.2)) = f t * (χ t.1 * ψ t.2) * u t.2
    ring

lemma split_test (i j : A.Index) (χ : TestSpace (patch A i)) (u : TestSpace (patch A j)) :
    ∃ y z : TestSpace (patch A j), u = y + z ∧ tsupport y ⊆ overlap A i j ∧
      ∀ x ∈ tsupport χ, ∀ t ∈ tsupport z, (A.chart i).symm x ≠ (A.chart j).symm t := by
  let T := (A.chart i).symm '' tsupport χ
  have hc : IsCompact T := χ.hasCompactSupport.image_of_continuousOn
    ((A.chart i).continuousOn_symm.mono χ.tsupport_subset)
  let S := tsupport u ∩ (A.chart j).symm ⁻¹' T
  have hs : IsCompact S := u.hasCompactSupport.of_isClosed_subset
    (((A.chart j).continuousOn_symm.mono u.tsupport_subset).preimage_isClosed_of_isClosed
      (isClosed_tsupport _) hc.isClosed) inter_subset_left
  have sub : S ⊆ (common A i j : Set _) := by
    rintro t ⟨ht,x,hx,e⟩
    exact ⟨u.tsupport_subset ht,show (A.chart j).symm t ∈ (A.chart i).source by
      rw [← e]; exact (A.chart i).map_target (χ.tsupport_subset hx)⟩
  obtain ⟨η,hη⟩ := compact_cutoff hs sub
  let ρ : TestSpace (patch A j) := ⟨η,η.contDiff,η.hasCompactSupport,
    η.tsupport_subset.trans (common_le A i j)⟩
  refine ⟨cut ρ u,u - cut ρ u,by abel,tsupport_mul_subset_right.trans η.tsupport_subset,?_⟩
  intro x hx t ht e
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) ht
  by_cases hm : t ∈ tsupport u
  · filter_upwards [hη t ⟨hm,x,hx,e⟩] with y hy
    change u y - u y * η y = 0
    rw [hy,mul_one,sub_self]
  · filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hm] with y hy
    change u y - u y * ρ y = 0
    change u y = 0 at hy
    rw [hy,zero_mul,sub_self]

open Extension
variable {m : ℝ}

lemma forward (h : IsBundlePsi m K) (i j : A.Index) (a b)
    (χ : TestSpace (patch A i)) (u : TestSpace (patch A j)) :
    Represents (fun v => K.val i j a b (productTest (cut χ v) u)) := by
  obtain ⟨y,z,rfl,hy,hz⟩ := split_test i j χ u
  obtain ⟨w,hw⟩ := inTest B j i b y hy
  have hn : Represents (fun v => K.val i j a b (productTest (cut χ v) y)) := by
    obtain ⟨f,hf⟩ := represents_sum (F := fun d v => K.val i i a d (productTest (cut χ v) (w d)))
      (fun d => (square_both (h.2 i a d) χ (w d)).1)
    refine ⟨f,fun v => ?_⟩
    have e := input_change K hy hw i (single a (cut χ v))
    rw [action_single,← split_input K i i w] at e
    simp_rw [action_single] at e
    exact e.trans (hf v)
  obtain ⟨f,hf⟩ := represents_add hn (separated h.1 i j a b χ z hz).1
  refine ⟨f,fun v => ?_⟩
  obtain ⟨T,hT⟩ := (tensor_maps (K.val i j a b)).2 (cut χ v)
  simpa only [← hT,map_add] using hf v

lemma backward (h : IsBundlePsi m K) (i j : A.Index) (a b)
    (χ : TestSpace (patch A j)) (v : TestSpace (patch A i)) :
    Represents (fun u => K.val i j a b (productTest v (cut χ u))) := by
  obtain ⟨y,z,rfl,hy,hz⟩ := split_test j i χ v
  obtain ⟨w,hw⟩ := outTest R i j a y hy
  have hn : Represents (fun u => K.val i j a b (productTest y (cut χ u))) := by
    obtain ⟨f,hf⟩ := represents_sum (F := fun c u => K.val j j c b (productTest (w c) (cut χ u)))
      (fun c => (square_both (h.2 j c b) χ (w c)).2)
    refine ⟨f,fun u => ?_⟩
    have e := output_change K hy hw j (single b (cut χ u))
    rw [action_single,← split_output K j j _ w] at e
    simp_rw [action_single] at e
    exact e.trans (hf u)
  obtain ⟨f,hf⟩ := represents_add hn (separated h.1 i j a b z χ
    (fun x hx t ht => Ne.symm (hz t ht x hx))).2
  refine ⟨f,fun u => ?_⟩
  obtain ⟨T,hT⟩ := (tensor_maps (K.val i j a b)).1 (cut χ u)
  simpa only [← hT,map_add] using hf u

lemma pair_cut (w v χ : TestSpace U) :
    pairCLM (cut χ v) w = pairCLM v (cut χ w) := by
  rw [pair_apply,pair_apply]
  apply integral_congr_ae
  filter_upwards with x
  change w x * (v x * χ x) = w x * χ x * v x
  ring

lemma recover_smooth (F : TestSpace U → ℂ)
    (h : ∀ χ : TestSpace U, Represents (fun v => F (cut χ v))) :
    ∃ f : E n → ℂ, ContDiffOn ℝ ∞ f U ∧ ∀ v : TestSpace U, F v = testPairing f v := by
  classical
  unfold Represents at h
  choose w hw using h
  have comp (χ ψ : TestSpace U) : cut ψ (w χ) = cut χ (w ψ) := by
    apply pair_ext
    intro v
    rw [← pair_cut,← pair_cut,← hw,← hw]
    apply congrArg F
    ext x
    simp only [cut_val]
    ring
  choose η hη using fun x : ↥U => compact_cutoff (U := U) (isCompact_singleton (x := x.val))
    (singleton_subset_iff.mpr x.property)
  let f := fun x => if hx : x ∈ U then w (η ⟨x,hx⟩) x else 0
  have eq (χ : TestSpace U) (x) : w χ x = f x * χ x := by
    by_cases hx : x ∈ U
    · have e := DFunLike.congr_fun (comp χ (η ⟨x,hx⟩)) x
      rw [cut_val,cut_val,(hη ⟨x,hx⟩ x rfl).self_of_nhds,mul_one] at e
      simpa [f,hx] using e
    · rw [image_eq_zero_of_notMem_tsupport (show x ∉ tsupport (w χ) from
        fun t => hx ((w χ).tsupport_subset t))]
      simp [f,hx]
  refine ⟨f,?_,fun v => ?_⟩
  · intro x hx
    apply ContDiffAt.contDiffWithinAt
    apply (w (η ⟨x,hx⟩)).contDiff.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hη ⟨x,hx⟩ x rfl] with y hy
    rw [eq,hy,mul_one]
  · obtain ⟨χ,hχ⟩ := cut_one v
    have e := hw χ v
    dsimp only at e
    rw [hχ,pair_apply] at e
    rw [e]
    apply integral_congr_ae
    filter_upwards with x
    have he := DFunLike.congr_fun hχ x
    rw [cut_val] at he
    change w χ x * v x = f x * v x
    rw [eq,mul_assoc,mul_comm (χ x),he]

lemma test_unique {f g : E n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (he : ∀ v : TestSpace U, testPairing f v = testPairing g v)
    (x) (hx : x ∈ U) : f x = g x := by
  obtain ⟨χ,hχ⟩ := compact_cutoff (U := U) (isCompact_singleton (x := x))
    (singleton_subset_iff.mpr hx)
  have e : localPiece χ f hf = localPiece χ g hg := by
    apply pair_ext
    intro v
    rw [pair_apply,pair_apply]
    refine Eq.trans ?_ ((he (cut χ v)).trans ?_)
    · apply integral_congr_ae
      filter_upwards with y
      change χ y * f y * v y = f y * (v y * χ y)
      ring
    · apply integral_congr_ae
      filter_upwards with y
      change g y * (v y * χ y) = χ y * g y * v y
      ring
  have eq := DFunLike.congr_fun e x
  change χ x * f x = χ x * g x at eq
  simpa [(hχ x rfl).self_of_nhds] using eq

lemma change_pair {i k : A.Index} {a : Fin q} {v : TestSpace (patch A i)}
    {w : Tests A k q} (hv : tsupport v ⊆ overlap A k i) (hw : OutTest B i k a v w)
    (c : Fin q) (f : E n → ℂ) :
    testPairing f (w c) = testPairing (fun x => B.S i k (transition A k i x) a c *
      f (transition A k i x)) v := by
  let g := chartChange A k i
  let F := fun x => B.S i k (transition A k i x) a c * f (transition A k i x) * v x
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
    (common A i k).isOpen.measurableSet (fun y hy => (g.inv_hasFDerivAt hy).hasFDerivWithinAt)
    g.symm.injOn F
  rw [g.inv_image] at hcov
  change (∫ y, f y * w c y) = ∫ x, F x
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (common A k i : Set _))
    (f := F) (by
      intro x hx
      have he : x ∉ tsupport v := fun h => hx (hv h)
      simp [F,image_eq_zero_of_notMem_tsupport he]),hcov]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (common A i k : Set _))
    (f := fun y => f y * w c y) (by
      intro y hy
      rw [hw,indicator_of_notMem (show y ∉ overlap A i k from hy),mul_zero])]
  apply setIntegral_congr_fun (common A i k).isOpen.measurableSet
  intro y hy
  dsimp only
  change f y * w c y = absJacobian (transition A i k) y • F (transition A i k y)
  rw [hw,indicator_of_mem (show y ∈ overlap A i k from hy),Complex.real_smul]
  unfold F
  rw [trans_inv A i k y hy]
  ring

lemma regular (h : IsBundlePsi m L) : Regular L := by
  intro j u
  have rep (i : A.Index) (a : Fin q) : ∃ f : E n → ℂ, ContDiffOn ℝ ∞ f (patch A i) ∧
      ∀ v : TestSpace (patch A i), bundleKernelAction L i j u (single a v) = testPairing f v := by
    apply recover_smooth
    intro χ
    obtain ⟨w,hw⟩ := represents_sum
      (F := fun b v => L.val i j a b (productTest (cut χ v) (u b)))
      (fun b => forward h i j a b χ (u b))
    refine ⟨w,fun v => ?_⟩
    dsimp only
    rw [← split_input L i j u]
    simp_rw [action_single]
    exact hw v
  choose f hf he using rep
  have action (i) (v : Tests A i q) :
      bundleKernelAction L i j u v = ∑ a, testPairing (f i a) (v a) := by
    rw [← split_output L i j u]
    exact Finset.sum_congr rfl fun a _ => he i a _
  refine ⟨⟨fun i x a => f i a x,hf,?_,action⟩⟩
  intro i k x hx
  funext a
  let G := fun c y => B.S i k (transition A k i y) a c * f k c (transition A k i y)
  have hd (c) : ContDiffOn ℝ ∞ (G c) (common A k i : Set _) :=
    ((B.smooth i k a c).comp (A.smooth k i) (trans_maps A k i)).mul
      ((hf k c).comp (A.smooth k i) (fun _ hy => (trans_maps A k i hy).1))
  change ∑ c, G c x = f i a x
  refine test_unique (U := common A k i) (f := fun x => ∑ c, G c x)
    (ContDiffOn.sum (fun c _ => hd c)) ((hf i a).mono (common_le A k i)) ?_ x hx
  intro v
  let v' : TestSpace (patch A i) :=
    ⟨v,v.contDiff,v.hasCompactSupport,v.tsupport_subset.trans (common_le A k i)⟩
  obtain ⟨w,hw⟩ := outTest B i k a v' v.tsupport_subset
  change _ = testPairing (f i a) v'
  rw [← he,output_change L (v := v') v.tsupport_subset hw,action]
  have hi (c) : Integrable (fun y => G c y * v y) (euclideanVolume n) := by
    let t := localPiece v _ (hd c)
    exact (t.continuous.integrable_of_hasCompactSupport (μ := volume)
      t.hasCompactSupport).congr (Eventually.of_forall fun y => mul_comm (v y) (G c y))
  simp_rw [change_pair (v := v') v.tsupport_subset hw]
  unfold testPairing
  simp_rw [Finset.sum_mul]
  exact integral_finsetSum _ (fun c _ => hi c)

lemma weak_local (A : SmoothAtlas n) : WeaklyLocallyCompactSpace A.Base where
  exists_compact_mem_nhds x := by
    obtain ⟨i,hi⟩ := A.cover x
    obtain ⟨C,hc,hm,hs⟩ := exists_compact_subset (A.chart i).open_target
      ((A.chart i).map_source hi)
    refine ⟨_,hc.image_of_continuousOn ((A.chart i).continuousOn_symm.mono hs),?_⟩
    exact mem_of_superset (((A.chart i).symm.isOpen_image_of_subset_source isOpen_interior
      (interior_subset.trans hs)).mem_nhds ⟨_,hm,(A.chart i).left_inv hi⟩)
      (image_mono interior_subset)

lemma localized_test (j l : A.Index) (χ : TestSpace (patch A l)) (u : TestSpace (patch A j)) :
    ∃ v : TestSpace (patch A j), tsupport v ⊆ overlap A l j ∧
      ∀ x, v x = u x * liftCut A l χ ((A.chart j).symm x) := by
  let f := fun x => u x * liftCut A l χ ((A.chart j).symm x)
  have hsub : tsupport f ⊆ tsupport u := tsupport_mul_subset_left
  let T := (A.chart l).symm '' tsupport χ
  have hc : IsCompact T := χ.hasCompactSupport.image_of_continuousOn
    ((A.chart l).continuousOn_symm.mono χ.tsupport_subset)
  have hs : tsupport f ⊆ tsupport u ∩ (A.chart j).symm ⁻¹' T := by
    apply closure_minimal _
      (((A.chart j).continuousOn_symm.mono u.tsupport_subset).preimage_isClosed_of_isClosed
        (isClosed_tsupport _) hc.isClosed)
    intro x hx
    change u x * liftCut A l χ ((A.chart j).symm x) ≠ 0 at hx
    refine ⟨subset_tsupport u (left_ne_zero_of_mul hx),?_⟩
    have hn := right_ne_zero_of_mul hx
    by_cases hm : (A.chart j).symm x ∈ (A.chart l).source
    · rw [liftCut,indicator_of_mem hm] at hn
      exact ⟨_,subset_tsupport χ hn,(A.chart l).left_inv hm⟩
    · exact (hn (indicator_of_notMem hm _)).elim
  have ht : tsupport f ⊆ overlap A l j := by
    intro x hx
    obtain ⟨hu,y,hy,e⟩ := hs hx
    refine ⟨u.tsupport_subset hu,?_⟩
    change (A.chart j).symm x ∈ (A.chart l).source
    rw [← e]
    exact (A.chart l).map_target (χ.tsupport_subset hy)
  refine ⟨⟨f,?_,u.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsub,
    hsub.trans u.tsupport_subset⟩,ht,fun _ => rfl⟩
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ overlap A l j
  · have ho := (overlap_open A l j).mem_nhds hx
    apply (u.contDiff.contDiffAt.mul ((χ.contDiff.comp_contDiffOn
      (A.smooth l j)).contDiffAt ho)).congr_of_eventuallyEq
    filter_upwards [ho] with y hy
    exact congrArg (u y * ·) (indicator_of_mem (show (A.chart j).symm y ∈ (A.chart l).source from hy.2) _)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (ht h)))

lemma localized_input (K : BundleKernel B R) (i j l : A.Index) (v : Tests A i p)
    (χ : TestSpace (patch A l)) (u y : Tests A j q)
    (hs : ∀ b, tsupport (y b) ⊆ overlap A l j)
    (hy : ∀ b x, y b x = u b x * liftCut A l χ ((A.chart j).symm x)) :
    bundleKernelAction K i j y v =
      bundleKernelAction K i l (fun d => localPiece χ _ (components_smooth B l j u d)) v := by
  choose w hw using fun b => inTest B j l b (y b) (hs b)
  have sum (d) : ∑ b, w b d = localPiece χ _ (components_smooth B l j u d) := by
    ext t
    change (FunLike.coeAddMonoidHom (TestSpace (patch A l)) (E n) ℂ (∑ b, w b d)) t =
      χ t * components B l j u t d
    rw [map_sum,Finset.sum_apply]
    change ∑ b, w b d t = _
    by_cases ht : t ∈ overlap A j l
    · rw [components,indicator_of_mem ht,Matrix.mulVec,dotProduct,Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hw b,indicator_of_mem ht,hy]
      have he : (A.chart j).symm (transition A j l t) = (A.chart l).symm t :=
        (A.chart j).left_inv ht.2
      rw [he,liftCut,indicator_of_mem ((A.chart l).map_target ht.1),(A.chart l).right_inv ht.1]
      ring
    · rw [components,indicator_of_notMem ht,Pi.zero_apply,mul_zero]
      exact Finset.sum_eq_zero fun b _ => by rw [hw b,indicator_of_notMem ht]
  rw [← split_input K i j y]
  simp_rw [fun b => input_change K (hs b) (hw b) i v]
  unfold bundleKernelAction
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  obtain ⟨T,hT⟩ := (tensor_maps (K.val i l a d)).2 (v a)
  simp only [← hT,← map_sum,sum]

lemma dual_piece (h : IsBundlePsi m K) (i l : A.Index) (v : Tests A i p)
    (χ : TestSpace (patch A l)) :
    ∃ z : Tests A l q, ∀ j (u y : Tests A j q),
      (∀ b, tsupport (y b) ⊆ overlap A l j) →
      (∀ b x, y b x = u b x * liftCut A l χ ((A.chart j).symm x)) →
      bundleKernelAction K i j y v =
        ∑ d, testPairing (fun x => components B l j u x d) (z d) := by
  have rep (d : Fin q) : ∃ f : E n → ℂ, ContDiffOn ℝ ∞ f (patch A l) ∧
      ∀ u : TestSpace (patch A l), (∑ a, K.val i l a d (productTest (v a) u)) =
        testPairing f u := by
    apply recover_smooth
    intro η
    exact represents_sum (F := fun a u => K.val i l a d (productTest (v a) (cut η u)))
      (fun a => backward h i l a d η (v a))
  choose f hf he using rep
  refine ⟨fun d => localPiece χ _ (hf d),fun j u y hs hy => ?_⟩
  rw [localized_input K i j l v χ u y hs hy,bundleKernelAction,Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [he]
  apply integral_congr_ae
  filter_upwards with t
  change f d t * (χ t * components B l j u t d) = components B l j u t d * (χ t * f d t)
  ring

lemma cut_sum (K : BundleKernel B R) (i j : A.Index) (v : Tests A i p)
    (u : Tests A j q) {N : ℕ} (y : Fin N → Tests A j q)
    (he : ∀ a b x, x ∈ tsupport (v a) → ∀ t,
      ((A.chart i).symm x,(A.chart j).symm t) ∈ bundleKernelSupport K →
      t ∉ tsupport (u b - ∑ k, y k b)) :
    bundleKernelAction K i j u v = ∑ k, bundleKernelAction K i j (y k) v := by
  unfold bundleKernelAction
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k a => ∑ b, K.val i j a b (productTest (v a) (y k b)))]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨T,hT⟩ := (tensor_maps (K.val i j a b)).2 (v a)
  simp only [← hT,← map_sum]
  rw [← sub_eq_zero,← map_sub,hT]
  by_contra hn
  obtain ⟨x,hx,t,ht,hm⟩ := detects_self K i j a b _ _ hn
  exact he a b x hx t hm ht

lemma dual_regular (C : Cutoffs A) (h : Proper m K) : DualRegular K := by
  classical
  intro i v
  let S := ⋃ a, (A.chart i).symm '' tsupport (v a)
  have hs : IsCompact S := isCompact_iUnion fun a =>
    (v a).hasCompactSupport.image_of_continuousOn
      ((A.chart i).continuousOn_symm.mono (v a).tsupport_subset)
  letI := weak_local A
  obtain ⟨T,ht,sub⟩ := exists_compact_superset ((h.1.1 S hs).image continuous_snd)
  obtain ⟨N,e,he⟩ := finite_unity C ht
  let s := fun k => C.idx (e k)
  choose z hz using fun k => dual_piece h.2 i (s k) v (C.outCut (e k))
  refine ⟨N,s,z,fun j u => ?_⟩
  choose y hy hval using fun k b => localized_test j (s k) (C.outCut (e k)) (u b)
  refine (cut_sum K i j v u y ?_).trans (Finset.sum_congr rfl fun k _ =>
    hz k j u (y k) (hy k) (hval k))
  intro a b x hx t hm
  have hmem : (A.chart j).symm t ∈ interior T :=
    sub ⟨((A.chart i).symm x,(A.chart j).symm t),⟨hm,mem_iUnion.mpr ⟨a,x,hx,rfl⟩⟩,rfl⟩
  apply notMem_tsupport_iff_eventuallyEq.mpr
  by_cases ht' : t ∈ patch A j
  · filter_upwards [((A.chart j).continuousAt_symm ht').eventually
      (isOpen_interior.eventually_mem hmem)] with w hw
    change u b w - (FunLike.coeAddMonoidHom (TestSpace (patch A j)) (E n) ℂ
      (∑ k, y k b)) w = 0
    rw [map_sum,Finset.sum_apply]
    change u b w - ∑ k, y k b w = 0
    simp_rw [hval,← Finset.mul_sum]
    rw [show ∑ k, liftCut A (s k) (C.outCut (e k)) ((A.chart j).symm w) = 1 from
      he _ (interior_subset hw),mul_one,sub_self]
  · exact notMem_tsupport_iff_eventuallyEq.mp
      (fun h' => ht' ((u b - ∑ k, y k b).tsupport_subset h'))

end Local

theorem existsProper : Expected.existsProper := by
  intro n p q r A D B R m l K L C hk hl
  exact of_regular C hk.1 hl.1 (Local.regular hl.2) (Local.dual_regular C hk)

end JointExpansions.AN19.BundleProductKernel
