import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.GraphPatchExtension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FioLimits

noncomputable section
open TopologicalSpace Filter Topology MeasureTheory
open scoped ContDiff
namespace JointExpansions.AN19.GraphPatchExtension
open FioLimits Shells
open private partialSmooth existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
set_option maxHeartbeats 800000

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {U V : Opens Z} {n N : ℕ}

private lemma bump [FiniteDimensional ℝ Z] {K : Set Z} (hk : IsCompact K) (hs : K ⊆ U) :
    ∃ f : TestFunction U ℂ ⊤, ∀ z ∈ K, f z = 1 := by
  obtain ⟨L,hl,hkl,hlu⟩ := exists_compact_between hk U.isOpen hs
  obtain ⟨g,hg,_,he,hg'⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hk.isClosed hkl
  have sub : tsupport (Complex.ofRealCLM ∘ g) ⊆ L := by
    apply closure_minimal _ hl.isClosed
    intro z hz
    apply interior_subset
    rw [← he]
    exact fun e => hz (by simp [show g z = 0 from e])
  exact ⟨⟨_,Complex.ofRealCLM.contDiff.comp hg,
    hl.of_isClosed_subset (isClosed_tsupport _) sub, sub.trans hlu⟩,
    fun z hz => by change (g z : ℂ) = 1; simp [(hg' z).mp hz]⟩

private def restrictTest (f : TestFunction U ℂ ⊤) (v : TestFunction V ℂ ⊤) :
    TestFunction U ℂ ⊤ :=
  ⟨fun z => v z * f z, v.contDiff.mul f.contDiff, f.hasCompactSupport.mul_left,
    (closure_mono (show Function.support (fun z => v z * f z) ⊆ Function.support f from fun _ hz => right_ne_zero_of_mul hz)).trans f.tsupport_subset⟩

private def stage (M : Compacts Z) (f : TestFunction U ℂ ⊤) :
    ContDiffMapSupportedIn Z ℂ ⊤ M →L[ℂ]
      ContDiffMapSupportedIn Z ℂ ⊤ ⟨tsupport f,f.hasCompactSupport⟩ where
  toFun x := .of_support_subset (x.contDiff.mul f.contDiff)
    (fun _ hz => subset_tsupport f (right_ne_zero_of_mul hz))
  map_add' x y := ContDiffMapSupportedIn.ext fun z => add_mul (x z) (y z) (f z)
  map_smul' c x := ContDiffMapSupportedIn.ext fun z => smul_mul_assoc c (x z) (f z)
  cont := by
    let A : ContDiffMapSupportedIn Z ℂ ⊤ M →L[ℂ] ContDiffMapSupportedIn Z ℂ ⊤ M :=
      ContDiffMapSupportedIn.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) f.contDiff
    apply (ContDiffMapSupportedIn.continuous_iff_comp _).mpr
    intro i
    apply ((ContDiffMapSupportedIn.structureMapCLM ℝ ⊤ i).continuous.comp A.continuous).congr
    intro x
    apply DFunLike.coe_injective
    simp only [Function.comp_apply, ContDiffMapSupportedIn.structureMapCLM_top_apply]
    rfl

private def restrictCLM (f : TestFunction U ℂ ⊤) :
    TestFunction V ℂ ⊤ →L[ℂ] TestFunction U ℂ ⊤ :=
  TestFunction.limitCLM ℂ (restrictTest f)
    (fun M _ => (TestFunction.ofSupportedInCLM ℂ (K := ⟨tsupport f,f.hasCompactSupport⟩)
      f.tsupport_subset).comp (stage M f)) (fun _ _ _ => rfl)

private lemma transfer {S : Set Z} (ho : IsOpen S) {a b : Z → ℂ}
    (h : Set.EqOn a b S) (l : List Z) : Set.EqOn (partials l a) (partials l b) S := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    intro z hz
    exact congrArg (fun L : Z →L[ℝ] ℂ => L v)
      (Filter.EventuallyEq.fderiv_eq (ih.eventuallyEq_of_mem (ho.mem_nhds hz)))

private lemma splitSum {S : Set Z} (ho : IsOpen S) {a b : Z → ℂ}
    (ha : ContDiffOn ℝ ∞ a S) (hb : ContDiffOn ℝ ∞ b S)
    (l : List Z) : Set.EqOn (partials l (a+b)) (partials l a + partials l b) S := by
  induction l with
  | nil => exact Set.eqOn_refl _ _
  | cons v l ih =>
    intro z hz
    change fderiv ℝ (partials l (a+b)) z v = _
    have hd {g : Z → ℂ} (hg : ContDiffOn ℝ ∞ g S) :=
      ((partialSmooth ho hg l).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hz)).fderiv_eq, ((hd ha).hasFDerivAt.add
      (hd hb).hasFDerivAt).fderiv]
    rfl

private abbrev base (v : List Z) := v.map (fun x => (x,(0 : E N)))
private abbrev freq (w : List (E N)) := w.map (fun t => ((0 : Z),t))
private abbrev liftF (f : Z → ℂ) : Z × E N → ℂ := fun q => f q.1

private lemma productD {f : Z → ℂ} (hf : ContDiff ℝ ∞ f)
    {g : Z × E N → ℂ} {q : Z × E N} (hg : ContDiffAt ℝ ∞ g q) (p : Z × E N) :
    fderiv ℝ (liftF f * g) q p =
      f q.1 * fderiv ℝ g q p + fderiv ℝ f q.1 p.1 * g q := by
  have h := ((hf.differentiable (by simp) q.1).hasFDerivAt.comp q
    (hasFDerivAt_fst (𝕜 := ℝ))).mul (hg.differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ ((f ∘ Prod.fst) * g) q p = _
  rw [h.fderiv, mul_comm (_ : ℂ) (g q)]
  rfl

private lemma freq_eq {S : Set (Z × E N)} (ho : IsOpen S) {f : Z → ℂ}
    (hf : ContDiff ℝ ∞ f) {g : Z × E N → ℂ} (hg : ContDiffOn ℝ ∞ g S)
    (w : List (E N)) :
    Set.EqOn (partials (freq w) (liftF f * g)) (liftF f * partials (freq w) g) S := by
  induction w with
  | nil => exact Set.eqOn_refl _ _
  | cons t w ih =>
    intro q hq
    change fderiv ℝ (partials (freq w) (liftF f * g)) q (0,t) =
      f q.1 * fderiv ℝ (partials (freq w) g) q (0,t)
    rw [(ih.eventuallyEq_of_mem (ho.mem_nhds hq)).fderiv_eq,
      productD hf ((partialSmooth ho hg _).contDiffAt (ho.mem_nhds hq))]
    simp

private lemma appendD (l r : List Z) (a : Z → ℂ) :
    partials (l ++ r) a = partials l (partials r a) := by simp [partials]

private lemma spatial {S : Set (Z × E N)} (ho : IsOpen S)
    {K : Set Z} (hk : IsCompact K) (hs : K ×ˢ (Set.univ : Set (E N)) ⊆ S)
    {W : E N → ℝ} (hw : ∀ t, 0 ≤ W t)
    (v : List Z) {f : Z → ℂ} (hf : ContDiff ℝ ∞ f)
    {g : Z × E N → ℂ} (hg : ContDiffOn ℝ ∞ g S)
    (hb : ∀ u, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K ×ˢ Set.univ,
      ‖partials (base u) g q‖ ≤ C * W q.2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K ×ˢ Set.univ,
      ‖partials (base v) (liftF f * g) q‖ ≤ C * W q.2 := by
  induction v using List.reverseRecOn generalizing f g with
  | nil =>
    obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hf.continuous.continuousOn
    obtain ⟨C,hC,he⟩ := hb []
    refine ⟨max B 0 * C,mul_nonneg (le_max_right _ _) hC,fun q hq => ?_⟩
    change ‖f q.1 * g q‖ ≤ _
    rw [norm_mul,mul_assoc]
    exact mul_le_mul ((hB _ hq.1).trans (le_max_left _ _)) (he q hq)
      (norm_nonneg _) (le_max_right _ _)
  | append_singleton v x ih =>
    let d : Z × E N → ℂ := partials [(x,0)] g
    let b := partials [x] f
    have hd := partialSmooth ho hg [(x,0)]
    have hbf : ContDiff ℝ ∞ b :=
      (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have hbd : ∀ u, ∃ C : ℝ, 0 ≤ C ∧ ∀ q ∈ K ×ˢ Set.univ,
        ‖partials (base u) d q‖ ≤ C * W q.2 := by
      intro u
      simpa only [base,List.map_append,List.map_singleton,appendD] using hb (u ++ [x])
    obtain ⟨A,hA,eA⟩ := ih hf hd hbd
    obtain ⟨B,hB,eB⟩ := ih hbf hg hb
    refine ⟨A+B,add_nonneg hA hB,fun q hq => ?_⟩
    have e : Set.EqOn (partials [(x,0)] (liftF f * g)) (liftF f * d + liftF b * g) S :=
      fun p hp => productD hf (hg.contDiffAt (ho.mem_nhds hp)) (x,0)
    have sm {a : Z → ℂ} (ha : ContDiff ℝ ∞ a) :
        ContDiffOn ℝ ∞ (liftF a) S := (ha.comp contDiff_fst).contDiffOn.of_le (by simp)
    rw [base,List.map_append,List.map_singleton,appendD,transfer ho e _ (hs hq),
      splitSum (a := liftF f * d) (b := liftF b * g) ho ((sm hf).mul hd) ((sm hbf).mul hg) _ (hs hq),Pi.add_apply,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (eA q hq) (eB q hq))

private lemma localZero (f : TestFunction U ℂ ⊤) (a : Z × E N → ℂ)
    {q : Z × E N} (hq : q.1 ∉ tsupport f) :
    liftF (⇑f) * a =ᶠ[𝓝 q] 0 := by
  filter_upwards [continuous_fst.continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp hq)] with p hp
  change f p.1 * a p = 0
  rw [show f p.1 = 0 from hp,zero_mul]

private lemma smoothMul (f : TestFunction U ℂ ⊤) {a : Z × E N → ℂ}
    {D : Set (E N)} (ha : ContDiffOn ℝ ∞ a ((U : Set Z) ×ˢ D)) :
    ContDiffOn ℝ ∞ (liftF (⇑f) * a) ((V : Set Z) ×ˢ D) := by
  intro q hq
  by_cases h : q.1 ∈ tsupport f
  · have e : (U : Set Z) ×ˢ D ∈ 𝓝[(V : Set Z) ×ˢ D] q := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (continuous_fst.continuousAt.preimage_mem_nhds (U.isOpen.mem_nhds (f.tsupport_subset h)))]
        with p hp hu using ⟨hu,hp.2⟩
    exact ((f.contDiff.comp contDiff_fst).contDiffWithinAt).mul
      ((ha q ⟨f.tsupport_subset h,hq.2⟩).mono_of_mem_nhdsWithin e)
  exact ((contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    (localZero f a h)).contDiffWithinAt

private lemma vanishes {g : Z → ℂ} {z : Z} (h : g =ᶠ[𝓝 z] 0) (l : List Z) :
    partials l g z = 0 := by
  induction l generalizing z with
  | nil => exact h.self_of_nhds
  | cons x l ih =>
    have e : partials l g =ᶠ[𝓝 z] fun _ => 0 :=
      h.eventuallyEq_nhds.mono fun _ ht => ih ht
    change fderiv ℝ (partials l g) z x = 0
    rw [e.fderiv_eq,fderiv_const_apply]
    rfl

private lemma symbolMul (f : TestFunction U ℂ ⊤) {a : Z × E N → ℂ} {m : ℝ}
    (ha : phaseSymbol U m a) : phaseSymbol V m (liftF (⇑f) * a) := by
  refine ⟨smoothMul f ha.1,?_⟩
  intro K _ _ v w
  have ho := U.isOpen.prod (isOpen_univ (X := E N))
  let W := fun t : E N => rho t ^ (m - w.length)
  have hw (t) : 0 ≤ W t := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hb := ha.2 _ f.tsupport_subset f.hasCompactSupport
  obtain ⟨C,hC,he⟩ := spatial ho f.hasCompactSupport
    (Set.prod_mono f.tsupport_subset (Set.Subset.refl _)) hw v f.contDiff
    (partialSmooth ho ha.1 (freq w)) (fun u => by
      simpa only [appendD] using hb u w)
  refine ⟨C,hC,fun q _ => ?_⟩
  by_cases h : q.1 ∈ tsupport f
  · have hq : q ∈ (U : Set Z) ×ˢ (Set.univ : Set (E N)) :=
      ⟨f.tsupport_subset h,Set.mem_univ _⟩
    rw [appendD,transfer ho (freq_eq ho f.contDiff ha.1 w) _ hq]
    exact he q ⟨h,Set.mem_univ _⟩
  rw [vanishes (localZero f a h),norm_zero]
  exact mul_nonneg hC (hw _)

private lemma classicalMul (f : TestFunction U ℂ ⊤) {a : Z × E N → ℂ} {m : ℝ}
    (ha : classicalPhaseAmplitude U m a) (he : liftF (⇑f) * a = a) :
    classicalPhaseAmplitude V m a := by
  obtain ⟨hs,χ,b,hχ,hb,hr⟩ := ha
  refine ⟨he ▸ symbolMul (V := V) f hs,χ,fun j => liftF (⇑f) * b j,hχ,?_,?_⟩
  · intro j
    refine ⟨smoothMul f (hb j).1,?_⟩
    intro x _ t ht r hr
    change f x * b j (x,r • t) = _ • (f x * b j (x,t))
    by_cases hx : x ∈ tsupport f
    · rw [(hb j).2 x (f.tsupport_subset hx) t ht r hr,mul_smul_comm]
    simp [image_eq_zero_of_notMem_tsupport hx]
  intro k hk
  convert symbolMul (V := V) f (hr k hk) using 1
  funext q
  have h : f q.1 * a q = a q := congrFun he q
  simp only [Pi.mul_apply,liftF,mul_sub,h,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

variable {X Y : Opens (E n)}
private abbrev full (n : ℕ) : Opens (E n) := ⊤

private lemma compareActions (P : Patch Y X N) (Q : Patch (full n) (full n) N)
    (eφ : Q.φ = P.φ) (ea : Q.a = P.a)
    {A B : Set (E n)} (ha : IsCompact A) (hb : IsCompact B)
    (hs : tsupport P.a ⊆ (A ×ˢ B) ×ˢ Set.univ)
    (u : TestSpace X) (v : TestSpace Y) (z w : TestSpace (full n))
    (he : ∀ p ∈ A ×ˢ B, w p.1 * z p.2 = v p.1 * u p.2) :
    phaseAction Q.K z w = phaseAction P.K u v := by
  obtain ⟨χ,hχ⟩ := existsCut N
  apply tendsto_nhds_unique (Q.rep.2.2.2.2 χ hχ (productTest w z))
  apply (P.rep.2.2.2.2 χ hχ (productTest v u)).congr'
  filter_upwards with ε
  apply integral_congr_ae
  filter_upwards with p
  rw [eφ,ea]
  change cut P χ ε p * (v p.1 * u p.2) = cut P χ ε p * (w p.1 * z p.2)
  by_cases h : p ∈ tsupport (cut P χ ε)
  · rw [he p (cut_support P ha hb hs χ ε h)]
  rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]

theorem extendPatch : Expected.extendPatch := by
  intro n N X Y _ P
  obtain ⟨A,B,ha,hY,hb,hX,hs⟩ := P.properSupport
  obtain ⟨f,hf⟩ := bump (U := rectangle Y X) (ha.prod hb) (Set.prod_mono hY hX)
  have he : liftF (⇑f) * P.a = P.a := by
    funext q
    change f q.1 * P.a q = P.a q
    by_cases h : q ∈ tsupport P.a
    · rw [hf _ (hs h).1,one_mul]
    rw [image_eq_zero_of_notMem_tsupport h,mul_zero]
  let L : RectangleTest (full n) (full n) →L[ℂ] ℂ := P.K.comp (restrictCLM f)
  have rep : productPhaseKernel (full n) (full n) P.Ω P.φ P.order P.a L := by
    refine ⟨fun _ _ => ⟨⟨Set.mem_univ _,Set.mem_univ _⟩,Set.mem_univ _⟩,
      P.rep.2.1,P.rep.2.2.1,classicalMul f P.rep.2.2.2.1 he,?_⟩
    intro χ hχ v
    apply (P.rep.2.2.2.2 χ hχ (restrictTest f v)).congr'
    filter_upwards with ε
    apply integral_congr_ae
    filter_upwards with p
    change cut P χ ε p * (v p * f p) = cut P χ ε p * v p
    by_cases h : p ∈ tsupport (cut P χ ε)
    · rw [hf _ (cut_support P ha hb hs χ ε h),mul_one]
    rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]
  let Q : Patch (full n) (full n) N :=
    ⟨P.Ω,P.φ,P.a,P.order,L,rep,⟨A,B,ha,Set.subset_univ _,hb,Set.subset_univ _,hs⟩,P.legs⟩
  refine ⟨Q,rfl,rfl,rfl,rfl,?_⟩
  intro T R ht hr
  have eq := compareActions P Q rfl rfl ha hb hs
  constructor
  · intro u w
    obtain ⟨g,hg⟩ := bump (U := Y) (ha.union (T u).hasCompactSupport)
      (Set.union_subset hY (T u).tsupport_subset)
    rw [eq u (restrictTest g w) (whole u) w (by
      intro p hp
      change w p.1 * u p.2 = w p.1 * g p.1 * u p.2
      rw [hg _ (Or.inl hp.1),mul_one]),← ht]
    apply integral_congr_ae
    filter_upwards with x
    change w x * g x * T u x = w x * T u x
    by_cases h : x ∈ tsupport (T u)
    · rw [hg _ (Or.inr h),mul_one]
    rw [image_eq_zero_of_notMem_tsupport h,mul_zero,mul_zero]
  · intro v z
    obtain ⟨g,hg⟩ := bump (U := X) (hb.union (R v).hasCompactSupport)
      (Set.union_subset hX (R v).tsupport_subset)
    rw [eq (restrictTest g z) v z (whole v) (by
      intro p hp
      change v p.1 * z p.2 = v p.1 * (z p.2 * g p.2)
      rw [hg _ (Or.inl hp.2),mul_one]),← hr]
    apply integral_congr_ae
    filter_upwards with x
    change R v x * (z x * g x) = R v x * z x
    by_cases h : x ∈ tsupport (R v)
    · rw [hg _ (Or.inr h),mul_one]
    rw [image_eq_zero_of_notMem_tsupport h,zero_mul,zero_mul]

end JointExpansions.AN19.GraphPatchExtension
