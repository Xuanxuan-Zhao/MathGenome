import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C02_06
import MathGenome.Internal.FourierSobolev.P102.U4.SmoothDistributionPullback
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleCalculus
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleAdjointLocal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleProductKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.BundleProductSymbols
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleAdjointLocal
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleProductKernel
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.BundleProductSymbols
noncomputable section
open TopologicalSpace MeasureTheory Filter Topology Set
open scoped ContDiff ComplexConjugate
namespace JointExpansions.AN19.BundleCalculus
variable {n : ℕ} {A : SmoothAtlas n}

private theorem smallChart (A : SmoothAtlas n) (x : A.Base) :
    ∃ i : A.Index, ∃ U C : Set A.Base, x ∈ U ∧ IsOpen U ∧ U ⊆ C ∧ IsCompact C ∧
      C ⊆ (A.chart i).source := by
  obtain ⟨i,hi⟩ := A.cover x
  let e := A.chart i
  obtain ⟨C,hC,hx,hsub⟩ := exists_compact_between (isCompact_singleton (x := e x))
    e.open_target (singleton_subset_iff.mpr (e.map_source hi))
  refine ⟨i,e.symm '' interior C,e.symm '' C,⟨e x,hx (mem_singleton _),e.left_inv hi⟩,
    e.isOpen_image_symm_of_subset_target isOpen_interior (interior_subset.trans hsub),
    image_mono interior_subset,hC.image_of_continuousOn (e.continuousOn_symm.mono hsub),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact e.map_target (hsub ht)

private theorem chartBump {U C : Set (E n)} (ho : IsOpen U) (hc : IsCompact C)
    (hs : C ⊆ U) :
    ∃ f : E n → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ U ∧
      (∀ t, 0 ≤ f t) ∧ ∀ t ∈ C, 0 < f t := by
  obtain ⟨X,hX,hCX,hU⟩ := exists_compact_between hc ho hs
  obtain ⟨f,hf,hd,hr⟩ := isOpen_interior.exists_contDiff_support_eq (s := interior X) (n := ⊤)
  have sub : tsupport f ⊆ X := closure_minimal (hf.subset.trans interior_subset) hX.isClosed
  have hn : ∀ t, 0 ≤ f t := fun t => (hr (mem_range_self t)).1
  refine ⟨f,hd,hX.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans hU,hn,?_⟩
  intro t ht
  exact lt_of_le_of_ne (hn t) (Ne.symm (show t ∈ Function.support f from hf.symm ▸ hCX ht))

private def baseFn (A : SmoothAtlas n) (i : A.Index) (f : E n → ℝ) :=
  (A.chart i).source.indicator (fun x => f (A.chart i x))

private theorem baseSmooth (i j : A.Index) (f : E n → ℝ) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ (A.chart i).target)
    (t : E n) (ht : t ∈ (A.chart j).target) :
    ContDiffAt ℝ ∞ (fun s => baseFn A i f ((A.chart j).symm s)) t := by
  have hcont := (A.chart j).continuousAt_symm ht
  by_cases h : (A.chart j).symm t ∈ (A.chart i).source
  · have ho := (A.chart j).symm.isOpen_inter_preimage (A.chart i).open_source
    refine (hf.contDiffAt.comp t ((A.smooth i j).contDiffAt (ho.mem_nhds ⟨ht,h⟩))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually ((A.chart i).open_source.eventually_mem h)] with s hs'
    exact indicator_of_mem hs' _
  · have hcl := (hc.image_of_continuousOn ((A.chart i).continuousOn_symm.mono hs)).isClosed
    have hn : (A.chart j).symm t ∉ (A.chart i).symm '' tsupport f := by
      rintro ⟨s,hf',he⟩
      exact h (he ▸ (A.chart i).map_target (hs hf'))
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.eventually (hcl.isOpen_compl.eventually_mem hn)] with s hns
    unfold baseFn
    by_cases hsrc : (A.chart j).symm s ∈ (A.chart i).source
    · rw [indicator_of_mem hsrc]
      exact image_eq_zero_of_notMem_tsupport (fun hm => hns ⟨_,hm,(A.chart i).left_inv hsrc⟩)
    exact indicator_of_notMem hsrc _


private theorem totalSmooth {I : Type} (idx : I → A.Index) (f : I → E n → ℝ)
    (hd : ∀ k, ContDiff ℝ ∞ (f k)) (hc : ∀ k, HasCompactSupport (f k))
    (hs : ∀ k, tsupport (f k) ⊆ (A.chart (idx k)).target)
    (lf : LocallyFinite (fun k => Function.support (baseFn A (idx k) (f k))))
    (j : A.Index) (t : E n) (ht : t ∈ (A.chart j).target) :
    ContDiffAt ℝ ∞ (fun s => ∑' k, baseFn A (idx k) (f k) ((A.chart j).symm s)) t := by
  classical
  let S := (lf.closure.point_finite ((A.chart j).symm t)).toFinset
  have h : ContDiffAt ℝ ∞ (fun s => ∑ k ∈ S, baseFn A (idx k) (f k) ((A.chart j).symm s)) t :=
    ContDiffAt.sum fun k _ => baseSmooth _ _ _ (hd k) (hc k) (hs k) t ht
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [((A.chart j).continuousAt_symm ht).eventually
    (lf.closure.eventually_subset (fun _ => isClosed_closure) _)] with s hsub
  refine tsum_eq_sum fun k hk => ?_
  by_contra hn
  exact hk ((lf.closure.point_finite _).mem_toFinset.mpr (hsub (show (A.chart j).symm s ∈
    tsupport (baseFn A (idx k) (f k)) from subset_tsupport _ hn)))

private theorem normalize (i : A.Index) (f : E n → ℝ)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ (A.chart i).target)
    (D : A.Base → ℝ) (hp : ∀ x, 0 < D x)
    (hD : ∀ t ∈ (A.chart i).target, ContDiffAt ℝ ∞ (fun s => D ((A.chart i).symm s)) t) :
    ∃ g : TestSpace (patch A i), tsupport g ⊆ tsupport f ∧
      ∀ t, g t = (↑(f t / D ((A.chart i).symm t)) : ℂ) := by
  let g := fun t => (↑(f t / D ((A.chart i).symm t)) : ℂ)
  have sub : tsupport g ⊆ tsupport f := by
    apply closure_mono
    intro t ht
    exact fun h => ht (by simp [g, show f t = 0 from h])
  have smooth : ContDiff ℝ ∞ g := by
    rw [contDiff_iff_contDiffAt]
    intro t
    by_cases ht : t ∈ tsupport f
    · exact Complex.ofRealCLM.contDiff.contDiffAt.comp t
        (hd.contDiffAt.div (hD t (hs ht)) (hp _).ne')
    · refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport f).isOpen_compl.eventually_mem ht] with s h
      exact image_eq_zero_of_notMem_tsupport (fun hm => h (sub hm))
  exact ⟨⟨g,smooth,hc.of_isClosed_subset (isClosed_tsupport _) sub,sub.trans hs⟩,sub,fun _ => rfl⟩

private theorem inputCut (i : A.Index) (V : Set A.Base) (ho : IsOpen V)
    (hs : V ⊆ (A.chart i).source) (f : E n → ℝ) (hc : HasCompactSupport f)
    (hf : tsupport f ⊆ A.chart i '' V) :
    ∃ ψ : TestSpace (patch A i), Function.support (liftCut A i ψ) ⊆ V ∧
      ∀ t ∈ tsupport f, ∀ᶠ s in 𝓝 t, ψ s = 1 := by
  let W : Opens (E n) := ⟨_, (A.chart i).isOpen_image_of_subset_source ho hs⟩
  obtain ⟨ψ,hψ⟩ := ProperAction.compact_cutoff (U := W) hc hf
  have sub : (W : Set _) ⊆ (A.chart i).target := by
    rintro _ ⟨x,hx,rfl⟩
    exact (A.chart i).map_source (hs hx)
  refine ⟨⟨ψ,ψ.contDiff,ψ.hasCompactSupport,ψ.tsupport_subset.trans sub⟩,?_,hψ⟩
  intro x hx
  by_cases h : x ∈ (A.chart i).source
  · have hn : ψ (A.chart i x) ≠ 0 := by
      change liftCut _ _ _ _ ≠ 0 at hx
      rwa [liftCut,indicator_of_mem h] at hx
    obtain ⟨y,hy,he⟩ := ψ.tsupport_subset (subset_tsupport ψ hn)
    exact (A.chart i).injOn (hs hy) h he ▸ hy
  · exact (hx (indicator_of_notMem h _)).elim

theorem cutoffs_conditional : Expected.cutoffs := by
  classical
  intro n A
  choose idx U C hx ho hu hc hs using smallChart A
  have cov : ⋃ x, U x = univ := iUnion_eq_univ_iff.mpr fun x => ⟨x,hx x⟩
  obtain ⟨V,hV,hcov,lf,hvu⟩ := precise_refinement U ho cov
  have sub := fun k => (hvu k).trans ((hu k).trans (hs k))
  obtain ⟨F,hF,hcl,hfv⟩ := exists_iUnion_eq_closed_subset hV lf.point_finite hcov
  have hcompact (k) : IsCompact (F k) :=
    (hc k).of_isClosed_subset (hcl k) ((hfv k).trans ((hvu k).trans (hu k)))
  choose f hd hfc hfs hn hp using fun k =>
    chartBump ((A.chart (idx k)).isOpen_image_of_subset_source (hV k) (sub k))
      ((hcompact k).image_of_continuousOn
        ((A.chart (idx k)).continuousOn.mono ((hfv k).trans (sub k)))) (image_mono (hfv k))
  have ht (k) : tsupport (f k) ⊆ (A.chart (idx k)).target := by
    intro t h
    obtain ⟨x,hx',rfl⟩ := hfs k h
    exact (A.chart (idx k)).map_source (sub k hx')
  let b := fun k => baseFn A (idx k) (f k)
  have hlf : LocallyFinite (fun k => Function.support (b k)) := by
    apply lf.subset
    intro k x h
    change baseFn _ _ _ x ≠ 0 at h
    unfold baseFn at h
    by_cases hi : x ∈ (A.chart (idx k)).source
    · rw [indicator_of_mem hi] at h
      obtain ⟨y,hy,he⟩ := hfs k (subset_tsupport _ h)
      exact (A.chart (idx k)).injOn (sub k hy) hi he ▸ hy
    · exact (h (indicator_of_notMem hi _)).elim
  let D := fun x => ∑' k, b k x
  have sm (x) : Summable (fun k => b k x) := summable_of_hasFiniteSupport (hlf.point_finite x)
  have pos (x) : 0 < D x := by
    obtain ⟨k,hk⟩ := iUnion_eq_univ_iff.mp hF x
    refine (sm x).tsum_pos (fun k => indicator_nonneg (fun _ _ => hn k _) _) k ?_
    unfold b baseFn
    rw [indicator_of_mem (sub k (hfv k hk))]
    exact hp k _ (mem_image_of_mem _ hk)
  choose g hg ge using fun k =>
    normalize (idx k) (f k) (hd k) (hfc k) (ht k) D pos (totalSmooth idx f hd hfc ht hlf (idx k))
  choose ψ hψ he using fun k => inputCut (idx k) (V k) (hV k) (sub k) (f k) (hfc k) (hfs k)
  refine ⟨⟨A.Base,idx,g,ψ,?_,?_,fun k t h => he k t (hg k h),(lf.subset hψ).closure⟩⟩
  · intro k t
    rw [ge]
    exact ⟨Complex.ofReal_im _,by rw [Complex.ofReal_re]; exact div_nonneg (hn k _) (pos _).le⟩
  · intro x
    have h := Complex.ofRealCLM.hasSum ((sm x).hasSum.div_const (D x))
    change HasSum _ (Complex.ofRealCLM (D x / D x)) at h
    rw [div_self (pos x).ne',show Complex.ofRealCLM 1 = 1 from Complex.ofReal_one] at h
    refine h.congr_fun fun k => ?_
    symm
    change (↑(b k x / D x) : ℂ) = liftCut A (idx k) (g k) x
    unfold b baseFn liftCut
    by_cases hi : x ∈ (A.chart (idx k)).source
    · rw [indicator_of_mem hi,indicator_of_mem hi,ge,(A.chart (idx k)).left_inv hi]
    · simp [hi]

open KernelLimit
variable {U : Opens (E n)} {m : ℝ}

private theorem testInt {D : Opens (Base n)} {W : Set (Base n)} (ho : IsOpen W)
    {f : Base n → ℂ} (h : ContinuousOn f W)
    (φ : TestFunction D ℂ ⊤) (hs : tsupport φ ⊆ W) :
    Integrable (fun z => f z * φ z) ((euclideanVolume n).prod (euclideanVolume n)) := by
  unfold euclideanVolume
  refine Continuous.integrable_of_hasCompactSupport ?_
    (φ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) tsupport_mul_subset_right)
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact (h.continuousAt (ho.mem_nhds (hs hz))).mul φ.continuous.continuousAt
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hz] with w hw
    simp [image_eq_zero_of_notMem_tsupport hw]

private theorem localUnique {D : Opens (Base n)} {W : Set (Base n)} (ho : IsOpen W)
    (hs : W ⊆ D) {f g : Base n → ℂ} (hf : ContinuousOn f W) (hg : ContinuousOn g W)
    (he : ∀ φ : TestFunction D ℂ ⊤, tsupport φ ⊆ W →
      (∫ z, f z * φ z ∂(euclideanVolume n).prod (euclideanVolume n)) =
      (∫ z, g z * φ z ∂(euclideanVolume n).prod (euclideanVolume n))) :
    EqOn f g W := by
  let μ : Measure (Base n) := volume.prod volume
  have ae : ∀ᵐ x ∂μ, x ∈ W → (f - g) x = 0 := by
    apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hf.sub hg).locallyIntegrableOn ho.measurableSet)
    intro u hu hc ht
    let φ : TestFunction D ℂ ⊤ := ⟨_,Complex.ofRealCLM.contDiff.comp hu,
      hc.comp_left (map_zero _),(tsupport_comp_subset (map_zero _) u).trans (ht.trans hs)⟩
    have sub : tsupport φ ⊆ W :=
      (tsupport_comp_subset (map_zero Complex.ofRealCLM) u).trans ht
    have e := sub_eq_zero.mpr (he φ sub)
    rw [← integral_sub (testInt ho hf φ sub) (testInt ho hg φ sub)] at e
    rw [← e]
    apply integral_congr_ae
    filter_upwards with x
    change u x • (f x - g x) = f x * (u x : ℂ) - g x * (u x : ℂ)
    rw [Complex.real_smul,mul_comm,sub_mul]
  apply Measure.eqOn_open_of_ae_eq (μ := μ) _ ho hf hg
  exact (ae_restrict_iff' ho.measurableSet).mpr (ae.mono fun x h hx => sub_eq_zero.mp (h hx))

/-- Apply the scalar characterization to individual entries on chart squares.
Smoothness away from the base diagonal handles the rest of the product. -/
theorem smoothing_conditional : Expected.smoothing := by
  intro n p q A B R K
  constructor
  · intro h
    exact ⟨(h 0).1,fun i a b => ProperCalculus.smoothing.mp (fun l => (h l).2 i a b)⟩
  · intro h l
    exact ⟨h.1,fun i a b => ProperCalculus.smoothing.mpr (h.2 i a b) l⟩

theorem ideal_of_composition (comp : Expected.composition) : Expected.ideal := by
  intro n p q r A D B R m l K L hK hL h
  obtain ⟨⟨M,hM⟩,hm⟩ := comp hK hL
  refine ⟨M,hM,(hm M hM).1.1,(smoothing_conditional M).mp ?_⟩
  intro t
  rcases h with h|h
  · have hk : Proper (t-l) K := ⟨hK.1,(smoothing_conditional K).mpr h _⟩
    simpa using ((comp hk hL).2 M hM).1.2
  · have hl : Proper (t-m) L := ⟨hL.1,(smoothing_conditional L).mpr h _⟩
    simpa using ((comp hK hl).2 M hM).1.2

section Restrict
variable {V W : Opens (E n)}

private def shrink (_h : V ≤ U) (K : Kernel U) : Kernel V := K.comp (TestFunction.monoCLM ℂ)

private theorem shrink_eval (h : V ≤ U) (K : Kernel U) (φ : KernelTest V) :
    shrink h K φ = K (extendKernelTest h φ) := by
  change K (TestFunction.monoCLM ℂ φ) = _
  congr 1
  ext z
  have hs : kernelDomain V ≤ kernelDomain U := prod_mono h h
  rw [TestFunction.monoCLM_apply,ite_eq_left ⟨le_rfl,hs⟩]
  rfl

private theorem symSub {a : Sym n} (h : V ≤ U) (ha : IsSymbol U m a) : IsSymbol V m a :=
  ⟨V.isOpen,ha.2.1.mono (prod_mono h Subset.rfl),fun _ e => ha.2.2 _ (e.trans h)⟩

private theorem expSub {a : Sym n} {χ b} (h : V ≤ U) (ha : ClassicalExpansion U m a χ b) :
    ClassicalExpansion V m a χ b :=
  ⟨symSub h ha.1,ha.2.1,fun j => ⟨fun x hx => (ha.2.2.1 j).1 x (h hx),
    (ha.2.2.1 j).2.mono (prod_mono h Subset.rfl)⟩,fun j hj => symSub h (ha.2.2.2 j hj)⟩

private theorem shrinkAmp {K : Kernel U} {a : Amp n} (h : V ≤ U) (ha : IsAmplitudeKernel a K) :
    IsAmplitudeKernel a (shrink h K) := by
  intro χ hχ φ
  rw [shrink_eval]
  exact ha χ hχ (extendKernelTest h φ)

private theorem localSub {K : Kernel U} {a : Sym n} (h : V ≤ U)
    (ha : HasLocalLeftSymbol W m K a) :
    HasLocalLeftSymbol (V ⊓ W) m (shrink h K) a := by
  obtain ⟨L,⟨hw,he⟩,hs,P,hP,g,hg,eg⟩ := ha
  have e : V ⊓ W ≤ W := inf_le_right
  refine ⟨shrink e L,⟨inf_le_left,?_⟩,symSub e hs,shrink e P,shrinkAmp e hP,
    g,hg.mono (prod_mono e e),?_⟩
  · intro φ
    rw [shrink_eval,shrink_eval,← he]
    rfl
  · intro φ
    simp only [sub_apply,shrink_eval]
    exact eg (extendKernelTest e φ)

private theorem classicalSub {K : Kernel U} (h : V ≤ U) (ha : IsClassicalPsi m K) :
    IsClassicalPsi m (shrink h K) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · obtain ⟨g,hg,he⟩ := ha.1.1
    refine ⟨g,hg.mono (fun z hz => ⟨⟨h hz.1.1,h hz.1.2⟩,hz.2⟩),?_⟩
    intro φ hφ
    rw [shrink_eval]
    exact he _ (hφ.trans fun z hz => ⟨⟨h hz.1.1,h hz.1.2⟩,hz.2⟩)
  · intro x hx
    obtain ⟨W,hw,L,⟨hu,he⟩,a,ha',hl⟩ := ha.1.2 x (h hx)
    have e : V ⊓ W ≤ W := inf_le_right
    refine ⟨V ⊓ W,⟨hx,hw⟩,shrink e L,⟨inf_le_left,?_⟩,a,
      ⟨(V ⊓ W).isOpen,ha'.2.1.mono (prod_mono e (prod_mono e Subset.rfl)),?_⟩,shrinkAmp e hl⟩
    · intro φ
      rw [shrink_eval,shrink_eval,← he]
      rfl
    · intro X hX hc Y hY hYc
      exact ha'.2.2 X (hX.trans e) hc Y (hY.trans e) hYc
  · intro x hx
    obtain ⟨W,hw,a,hl,χ,b,hb⟩ := ha.2 x (h hx)
    exact ⟨V ⊓ W,⟨hx,hw⟩,a,localSub h hl,χ,b,expSub inf_le_right hb⟩

private theorem principalSub {K : Kernel U} {x ξ c} (h : V ≤ U) (hx : x ∈ V)
    (ha : Change.PrincipalAt K m x ξ c) : Change.PrincipalAt (shrink h K) m x ξ c := by
  obtain ⟨W,a,b,hw,hl,⟨χ,d,hd,ed⟩,e⟩ := ha
  exact ⟨V ⊓ W,a,b,⟨hx,hw⟩,localSub h hl,
    ⟨χ,d,expSub inf_le_right hd,fun y hy => ed y hy.2⟩,e⟩
end Restrict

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

private theorem df_inv (A : SmoothAtlas n) (i j : A.Index) (t) (h : t ∈ common A i j) :
    (fderiv ℝ (transition A j i) (transition A i j t)).comp (fderiv ℝ (transition A i j) t) =
      ContinuousLinearMap.id ℝ (E n) := by
  have e : transition A j i ∘ transition A i j =ᶠ[𝓝 t] id :=
    eventually_of_mem ((common A i j).isOpen.mem_nhds h) (trans_inv A i j)
  have d (a b : A.Index) (s) (hs : s ∈ common A a b) :
      DifferentiableAt ℝ (transition A a b) s :=
    ((A.smooth a b).contDiffAt ((common A a b).isOpen.mem_nhds hs)).differentiableAt (by simp)
  rw [← fderiv_comp t (d j i _ (trans_maps A i j h)) (d i j t h), e.fderiv_eq, fderiv_id]

private theorem dual_eq (A : SmoothAtlas n) (i j : A.Index) (t) (h : t ∈ common A i j) :
    Coordinate.dualInv (fderiv ℝ (transition A i j) t) =
      ContinuousLinearMap.adjoint (fderiv ℝ (transition A j i) (transition A i j t)) := by
  apply ContinuousLinearMap.inverse_eq
  · rw [← ContinuousLinearMap.adjoint_comp,df_inv A i j t h,ContinuousLinearMap.adjoint_id]
  · have e := df_inv A j i _ (trans_maps A i j h)
    rw [trans_inv A i j t h] at e
    rw [← ContinuousLinearMap.adjoint_comp,e,ContinuousLinearMap.adjoint_id]

variable {r s : ℕ} {B : FrameBundle A r} {R : FrameBundle A s}

private theorem frameInv (B : FrameBundle A r) (i j : A.Index) (t) (h : t ∈ common A i j) :
    B.S j i (transition A i j t) * B.S i j t = 1 :=
  (B.cocycle j i j t h (common_self j h.1)).trans (B.unit j t h.1)

private theorem frames (B : FrameBundle A r) (i j : A.Index) :
    Change.Frames (common A i j) (B.S i j) :=
  ⟨B.smooth i j,fun t ht => Matrix.det_ne_zero_of_left_inverse (frameInv B i j t ht)⟩

private def localK (K : BundleKernel B R) (i j : A.Index) :
    MatrixKernel (common A i j) s r :=
  fun a b => shrink (common_le A i j) (diagonalKernel K j a b)

private theorem conjugateLocal (K : BundleKernel B R) (i j : A.Index) :
    Change.Conjugate false (chartChange A i j) (R.S i j) (B.S i j)
      (localK K j i) (localK K i j) := by
  intro a b φ
  obtain ⟨ψ,hψ,e⟩ := K.glue j j i i a b (extendKernelTest (common_le A i j) φ)
    φ.tsupport_subset
  have sub (c d) : tsupport (ψ c d) ⊆ kernelDomain (common A j i) := by
    let T := Prod.map (transition A i j) (transition A i j)
    have hc : IsCompact (T '' tsupport φ) :=
      φ.hasCompactSupport.image_of_continuousOn
        (((A.smooth i j).continuousOn.prodMap (A.smooth i j).continuousOn).mono φ.tsupport_subset)
    have ht : T '' tsupport φ ⊆ kernelDomain (common A j i) := by
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨trans_maps A i j (φ.tsupport_subset hz).1,trans_maps A i j (φ.tsupport_subset hz).2⟩
    refine (closure_minimal ?_ hc.isClosed).trans ht
    intro z hz
    change ψ c d z ≠ 0 at hz
    rw [hψ] at hz
    by_cases h : z ∈ overlap A j i ×ˢ overlap A j i
    · rw [indicator_of_mem h] at hz
      refine ⟨(transition A j i z.1, transition A j i z.2),
        subset_tsupport φ (right_ne_zero_of_mul (left_ne_zero_of_mul hz)),?_⟩
      exact Prod.ext (trans_inv A j i _ h.1) (trans_inv A j i _ h.2)
    · exact (hz (indicator_of_notMem h _)).elim
  let w := fun c d => (⟨ψ c d,(ψ c d).contDiff,(ψ c d).hasCompactSupport,sub c d⟩ :
    KernelTest (common A j i))
  refine ⟨w,?_,?_⟩
  · intro c d
    change ⇑(ψ c d) = _
    rw [hψ]
    apply indicator_congr
    intro z hz
    have hi := frameInv R i j _ (trans_maps A j i hz.1)
    rw [trans_inv A j i _ hz.1] at hi
    simp only [chartChange,Matrix.inv_eq_left_inv hi]
    rfl
  · unfold localK
    simp only [shrink_eval]
    exact e

private theorem localLaw (law : Change.Expected.framePrincipal)
    {K : BundleKernel B R} (hk : IsClassicalBundlePsi m K) (i j : A.Index)
    (x) (hx : x ∈ common A i j) (ξ : E n) (hξ : ξ ≠ 0) :
    ∃ M : Matrix (Fin s) (Fin r) ℂ, ∀ a b,
      (∀ c, Change.PrincipalAt (diagonalKernel K i a b) m (transition A i j x)
        (cotangentTransition A i j x ξ) c → c = M a b) ∧
      (∀ c, Change.PrincipalAt (diagonalKernel K j a b) m x ξ c →
        c = ((R.S i j x)⁻¹ * M * B.S i j x) a b) := by
  obtain ⟨M,hM⟩ := law (chartChange A i j) (frames R i j) (frames B i j) false m
    (localK K j i) (localK K i j) (fun a b => classicalSub (common_le A j i) (hk.2 i a b))
    (conjugateLocal K i j) x hx ξ hξ
  refine ⟨M,fun a b => ⟨fun c hc => ( (hM a b).1 c).mp ?_,
    fun c hc => ((hM a b).2 c).mp (principalSub _ hx hc)⟩⟩
  simp only [chartChange,dual_eq A i j x hx]
  exact principalSub _ (trans_maps A i j hx) hc

private theorem cotangent_ne (i j : A.Index) (x) (hx : x ∈ common A i j)
    (ξ : E n) (hξ : ξ ≠ 0) : cotangentTransition A i j x ξ ≠ 0 := by
  intro h
  apply hξ
  have eq := congrArg (fun L : E n →L[ℝ] E n => ContinuousLinearMap.adjoint L ξ)
    (df_inv A i j x hx)
  simp only [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_id,ContinuousLinearMap.id_apply] at eq
  unfold cotangentTransition at h
  rw [h,map_zero] at eq
  exact eq.symm

private theorem principalExists {K : Kernel U} (hk : IsClassicalPsi m K) (x) (hx : x ∈ U)
    (ξ : E n) : ∃ c, Change.PrincipalAt K m x ξ c := by
  obtain ⟨V,hv,a,hl,χ,b,h⟩ := hk.2 x hx
  exact ⟨_,V,a,b 0,hv,hl,⟨χ,b,h,fun _ _ _ _ => rfl⟩,rfl⟩

private theorem principalRegular {K : Kernel U} (hk : IsClassicalPsi m K) (f : Sym n)
    (hf : ∀ x ∈ U, ∀ ξ, ξ ≠ 0 → ∀ c, Change.PrincipalAt K m x ξ c ↔ c = f (x,ξ)) :
    HomogeneousOn U m f ∧ ContDiffOn ℝ ∞ f ((U : Set _) ×ˢ {ξ | ξ ≠ 0}) := by
  have localEq (x) (hx : x ∈ U) :
      ∃ V : Opens (E n), x ∈ V ∧ ∃ b : Sym n, HomogeneousOn V m b ∧
        ContDiffOn ℝ ∞ b ((V : Set _) ×ˢ {ξ | ξ ≠ 0}) ∧
        ∀ y ∈ V, ∀ ξ, ξ ≠ 0 → b (y,ξ) = f (y,ξ) := by
    obtain ⟨V,hv,a,hl,χ,b,h⟩ := hk.2 x hx
    refine ⟨V,hv,b 0,by simpa using (h.2.2.1 0).1,(h.2.2.1 0).2,?_⟩
    intro y hy ξ hξ
    obtain ⟨L,⟨hsub,hres⟩,hL⟩ := hl
    exact (hf y (hsub hy) ξ hξ _).mp ⟨V,a,b 0,hy,
      ⟨L,⟨hsub,hres⟩,hL⟩,⟨χ,b,h,fun _ _ _ _ => rfl⟩,rfl⟩
  constructor
  · intro x hx ξ hξ t ht
    obtain ⟨V,hv,b,hh,_,he⟩ := localEq x hx
    rw [← he x hv ξ hξ,← he x hv _ (smul_ne_zero ht.ne' hξ),hh x hv ξ hξ t ht]
  · intro z hz
    obtain ⟨V,hv,b,_,hd,he⟩ := localEq z.1 hz.1
    have ho : IsOpen ((V : Set (E n)) ×ˢ {ξ : E n | ξ ≠ 0}) :=
      V.isOpen.prod isOpen_ne
    have nh := ho.mem_nhds (show z ∈ _ from ⟨hv,hz.2⟩)
    exact ((hd.contDiffAt nh).congr_of_eventuallyEq
      (eventually_of_mem nh fun y hy => (he _ hy.1 _ hy.2).symm)).contDiffWithinAt

private theorem principalOfValues (law : Change.Expected.framePrincipal)
    {K : BundleKernel B R} (hk : IsClassicalBundlePsi m K) {a : Field A s r}
    (eq : ∀ i x, x ∈ patch A i → ∀ ξ, ξ ≠ 0 → ∀ u v c,
      Change.PrincipalAt (diagonalKernel K i u v) m x ξ c ↔ c = a i (x,ξ) u v) :
    Principal m K a := by
  refine ⟨⟨?_,?_⟩,eq⟩
  · intro i
    have hh (u v) := principalRegular (hk.2 i u v) (fun z => a i z u v)
      (fun x hx ξ hξ => eq i x hx ξ hξ u v)
    exact ⟨fun u v => (hh u v).1,fun u v => (hh u v).2⟩
  · intro i j x hx ξ hξ
    obtain ⟨M,hM⟩ := localLaw law hk i j x hx ξ hξ
    have e : a i (transition A i j x,cotangentTransition A i j x ξ) = M := by
      ext u v
      exact (hM u v).1 _ ((eq i _ (trans_maps A i j hx).1 _ (cotangent_ne i j x hx ξ hξ)
        u v _).mpr rfl)
    have e' : a j (x,ξ) = (R.S i j x)⁻¹ * M * B.S i j x := by
      ext u v
      exact (hM u v).2 _ ((eq j x hx.1 ξ hξ u v _).mpr rfl)
    rw [e,e',Matrix.mul_assoc (R.S i j x)⁻¹,
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr ((frames R i j).2 x hx))]

section Quantization
theorem principal_conditional : Expected.principal := by
  classical
  intro n s r A B R m K hk
  let a : Field A s r := fun i z => Matrix.of fun u v =>
    Classical.epsilon (Change.PrincipalAt (diagonalKernel K i u v) m z.1 z.2)
  have eq (i : A.Index) (x) (hx : x ∈ patch A i) (ξ : E n) (hξ : ξ ≠ 0) (u v c) :
      Change.PrincipalAt (diagonalKernel K i u v) m x ξ c ↔ c = a i (x,ξ) u v := by
    have ha : Change.PrincipalAt (diagonalKernel K i u v) m x ξ (a i (x,ξ) u v) :=
      Classical.epsilon_spec (principalExists (hk.2 i u v) x hx ξ)
    obtain ⟨M,hM⟩ := localLaw Change.framePrincipal hk i i x (common_self i hx) ξ hξ
    exact ⟨fun h => ((hM u v).2 c h).trans ((hM u v).2 _ ha).symm,fun h => h.symm ▸ ha⟩
  exact ⟨a,principalOfValues Change.framePrincipal hk eq⟩

open private smoothCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_01

private def scalable (U : Opens (E n)) (m : ℝ) (a : Sym n) :=
  HomogeneousOn U m a ∧ ContDiffOn ℝ ∞ a ((U : Set _) ×ˢ {ξ | ξ ≠ 0})

private theorem scalable.diff {a : Sym n} (ha : scalable U m a) (v : Base n) (d : ℝ)
    (hv : ∀ t : ℝ, 0 < t → (v.1,t • v.2) = (t ^ d) • v) :
    scalable U (m-d) (fun z => fderiv ℝ a z v) := by
  have ho : IsOpen ((U : Set (E n)) ×ˢ {ξ : E n | ξ ≠ 0}) := U.isOpen.prod isOpen_ne
  refine ⟨?_,smooth_partials ho ha.2 [v]⟩
  intro x hx ξ hξ t ht
  let T : Base n →L[ℝ] Base n :=
    (ContinuousLinearMap.fst ℝ _ _).prod (t • ContinuousLinearMap.snd ℝ _ _)
  have eq : a ∘ T =ᶠ[𝓝 (x,ξ)] (t ^ m) • a :=
    eventually_of_mem (ho.mem_nhds ⟨hx,hξ⟩) fun _ h => ha.1 _ h.1 _ h.2 t ht
  have de := eq.fderiv_eq (𝕜 := ℝ)
  have diff (z) (hz : z ∈ (U : Set (E n)) ×ˢ {ξ : E n | ξ ≠ 0}) :=
    (ha.2.contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
  rw [fderiv_comp _ (diff (T (x,ξ)) ⟨hx,smul_ne_zero ht.ne' hξ⟩) T.differentiableAt,
    T.fderiv,fderiv_const_smul (diff (x,ξ) ⟨hx,hξ⟩)] at de
  have h := DFunLike.congr_fun de v
  change fderiv ℝ a (x,t • ξ) (v.1,t • v.2) = (t ^ m) • fderiv ℝ a (x,ξ) v at h
  rw [hv t ht,map_smul] at h
  rw [Real.rpow_sub ht,div_eq_inv_mul,mul_smul,← h,inv_smul_smul₀ (Real.rpow_pos_of_pos ht d).ne']

private theorem scalable.mixedDeriv {a : Sym n} (ha : scalable U m a) (α β : MI n) :
    scalable U (m - Bookkeeping.degree β) (mixed α β a) := by
  have freq (l : List (E n)) :
      scalable U (m - l.length) (partials (l.map (fun v => (0,v))) a) := by
    induction l with
    | nil => simpa [partials] using ha
    | cons v l ih =>
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,← sub_sub]
      exact ih.diff (0,v) 1 (fun t _ => by simp)
  have base (l : List (E n)) {f : Sym n} {s : ℝ} (hf : scalable U s f) :
      scalable U s (partials (l.map (fun v => (v,0))) f) := by
    induction l with
    | nil => exact hf
    | cons v l ih =>
      have h := ih.diff (v,0) 0 (fun t _ => by simp)
      rw [sub_zero] at h
      exact h
  rw [← CompactSymbolTransform.coords_len]
  unfold mixed partials
  rw [List.foldr_append]
  exact base _ (freq _)

private theorem annulusBound {a : Sym n} (ha : scalable U m a)
    {K : Set (E n)} (hK : K ⊆ U) (hc : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ ξ : E n, 1 < ‖ξ‖ → ‖a (x,ξ)‖ ≤ C * rho ξ ^ m := by
  let S := Metric.closedBall (0 : E n) 1 ∩ {ξ | (1:ℝ)/2 ≤ ‖ξ‖}
  have hs : IsCompact S := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const continuous_norm)
  have hn (η) (h : η ∈ S) : η ≠ 0 := by
    intro e
    have h' := h.2
    norm_num [e] at h'
  obtain ⟨C,hC⟩ := (hc.prod hs).exists_bound_of_continuousOn
    (ha.2.continuousOn.mono (fun z h => ⟨hK h.1,hn _ h.2⟩))
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx ξ hξ
  let η := (rho ξ)⁻¹ • ξ
  have hp := rho_pos ξ
  have hsq : rho ξ ^ 2 = 1 + ‖ξ‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hη : η ∈ S := by
    have e : ‖η‖ = ‖ξ‖ / rho ξ := by
      rw [show η = _ from rfl,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,div_eq_inv_mul]
    change η ∈ Metric.closedBall _ _ ∧ _
    rw [Metric.mem_closedBall,dist_zero_right,e,div_le_iff₀ hp]
    constructor
    · nlinarith [norm_nonneg ξ]
    · change (1:ℝ)/2 ≤ ‖η‖
      rw [e,le_div_iff₀ hp]
      nlinarith [norm_nonneg ξ]
  have he := ha.1 x (hK hx) η (hn _ hη) (rho ξ) hp
  rw [show rho ξ • η = ξ from smul_inv_smul₀ hp.ne' ξ] at he
  rw [he,norm_smul,Real.norm_of_nonneg (Real.rpow_pos_of_pos hp m).le,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC (x,η) ⟨hx,hη⟩).trans (le_max_left _ _))
    (Real.rpow_pos_of_pos hp m).le

private theorem cutSymbol {a : Sym n} (ha : scalable U m a) {χ} (hχ : SymbolCutoff χ) :
    IsSymbol U m (fun z => χ z.2 * a z) := by
  let f := fun z : Base n => χ z.2 * a z
  have hd : ContDiffOn ℝ ∞ f ((U : Set _) ×ˢ univ) :=
    fun _ hz => (smoothCut U.isOpen ha.2 hχ hz.1).contDiffWithinAt
  refine ⟨U.isOpen,hd,?_⟩
  obtain ⟨R,hR⟩ := hχ.2.2
  intro K hK hc α β
  let l := m - Bookkeeping.degree β
  obtain ⟨C,hC,bound⟩ := annulusBound (ha.mixedDeriv α β) hK hc
  have cont : ContinuousOn (mixed α β f) ((U : Set _) ×ˢ univ) :=
    (smooth_partials (U.isOpen.prod isOpen_univ) hd _).continuousOn
  have w : Continuous (fun z : Base n => rho z.2 ^ l) :=
    (show Continuous (fun z : Base n => rho z.2) by unfold rho; fun_prop).rpow_const
      (fun z => .inl (rho_pos z.2).ne')
  obtain ⟨D,hD⟩ := (hc.prod (isCompact_closedBall (0 : E n) (max R 1))).exists_bound_of_continuousOn
    ((cont.norm.div w.continuousOn (fun z _ => (Real.rpow_pos_of_pos (rho_pos z.2) l).ne')).mono
      (prod_mono hK (subset_univ _)))
  refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
  intro x hx ξ
  change ‖mixed α β f (x,ξ)‖ ≤ max C D * rho ξ ^ l
  by_cases hr : max R 1 < ‖ξ‖
  · have e (ds : List (Base n)) : partials ds f =ᶠ[𝓝 (x,ξ)] partials ds a := by
      induction ds with
      | nil =>
        filter_upwards [(continuousAt_snd (p := (x,ξ))).norm.eventually
          (lt_mem_nhds (max_lt_iff.mp hr).1)] with z hz
        exact show f z = a z by simp [f,hR _ hz]
      | cons v ds ih =>
        exact (ih.fderiv (𝕜 := ℝ)).mono fun z hz =>
          congrArg (fun L : Base n →L[ℝ] ℂ => L v) hz
    have eq : mixed α β f (x,ξ) = mixed α β a (x,ξ) := (e _).eq_of_nhds
    rw [eq]
    exact (bound x hx ξ (max_lt_iff.mp hr).2).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos (rho_pos _) _).le)
  · apply (div_le_iff₀ (Real.rpow_pos_of_pos (rho_pos _) _)).mp
    exact le_max_of_le_right ((le_abs_self _).trans (hD (x,ξ)
      ⟨hx,by simpa [Metric.mem_closedBall] using le_of_not_gt hr⟩))

theorem homogeneousCut {a : Sym n} (hh : HomogeneousOn U m a)
    (hd : ContDiffOn ℝ ∞ a ((U : Set _) ×ˢ {ξ | ξ ≠ 0}))  {χ} (hχ : SymbolCutoff χ) :
    PrincipalHomogeneous U m (fun z => χ z.2 * a z) a := by
  let b := fun j : ℕ => if j = 0 then a else 0
  refine ⟨χ,b,⟨cutSymbol ⟨hh,hd⟩ hχ,hχ,?_,?_⟩,fun x _ ξ _ => by simp [b]⟩
  · intro j
    by_cases hj : j = 0
    · simpa [hj,b] using And.intro hh hd
    · simp only [b,ite_eq_right hj]
      exact ⟨fun _ _ _ _ _ _ => by simp,contDiffOn_const⟩
  · intro N hN
    have e : remainderSym (fun z => χ z.2 * a z) χ b N =
        (fun z => χ z.2 * a z - χ z.2 * a z) := by
      funext z
      unfold remainderSym
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr hN)]
      · simp [b]
      · intro i _ hi
        simp [b,hi]
    rw [e]
    exact C01_01.cutoff_smoothing U.isOpen hd hχ hχ _

private theorem symbolCutoffExists (n : ℕ) : ∃ χ : E n → ℂ, SymbolCutoff χ := by
  obtain ⟨ψ,hψ⟩ := exists_cutoff n
  let χ := fun ξ => 1 - ψ ξ
  have hχ : SymbolCutoff χ := by
    refine ⟨contDiff_const.sub hψ.1,hψ.2.2.mono (fun ξ h => sub_eq_zero.mpr h.symm),?_⟩
    obtain ⟨R,hR⟩ := hψ.2.1.isBounded.subset_closedBall (0 : E n)
    refine ⟨R,fun ξ h => ?_⟩
    have hn : ξ ∉ tsupport ψ := fun hξ => h.not_ge (by simpa using hR hξ)
    simp [χ,image_eq_zero_of_notMem_tsupport hn]
  exact ⟨χ,hχ⟩

theorem homogeneousExtension {a : Sym n} (hh : HomogeneousOn U m a)
    (hd : ContDiffOn ℝ ∞ a ((U : Set _) ×ˢ {ξ | ξ ≠ 0})) :
    ∃ f, PrincipalHomogeneous U m f a := by
  obtain ⟨χ,hχ⟩ := symbolCutoffExists n
  exact ⟨_,homogeneousCut hh hd hχ⟩

private theorem supportedCut (u v : TestSpace U)
    (hv : ∀ x ∈ tsupport u, ∀ᶠ y in 𝓝 x, v y = 1) :
    ∃ b, ProperAction.DiagonalCutoff U b ∧
      ∀ z : Base n, z.1 ∈ tsupport u → z.2 ∉ tsupport v → b z = 0 := by
  let W : Opens (E n) := ⟨interior {y | v y = 1},isOpen_interior⟩
  have sub : tsupport u ⊆ W := fun x hx => mem_interior_iff_mem_nhds.mpr (hv x hx)
  obtain ⟨w,hw⟩ := ProperAction.compact_cutoff (U := W) u.hasCompactSupport sub
  obtain ⟨d,hd,he,hc⟩ := ProperAction.cutoff U
  let b := fun z : Base n => d z * (1 - w z.1 * (1 - v z.2))
  refine ⟨b,⟨hd.mul (contDiffOn_const.sub ((w.contDiff.comp contDiff_fst).contDiffOn.mul
    (contDiffOn_const.sub (v.contDiff.comp contDiff_snd).contDiffOn))),?_,?_⟩,?_⟩
  · intro x hx
    by_cases h : x ∈ tsupport w
    · have t : ∀ᶠ y in 𝓝 x, v y = 1 := mem_interior_iff_mem_nhds.mp (w.tsupport_subset h)
      filter_upwards [he x hx,continuousAt_snd.eventually t] with z hz ht
      simp [b,hz,ht]
    · filter_upwards [he x hx,continuousAt_fst.eventually
        ((isClosed_tsupport w).isOpen_compl.eventually_mem h)] with z hz ht
      simp [b,hz,image_eq_zero_of_notMem_tsupport ht]
  · intro C hC hcomp
    obtain ⟨D,hD,hcD,h⟩ := hc C hC hcomp
    exact ⟨D,hD,hcD,fun z hz hn => h z hz (left_ne_zero_of_mul hn)⟩
  · intro z h1 h2
    simp [b,(hw _ h1).self_of_nhds,image_eq_zero_of_notMem_tsupport h2]

theorem chartQuantization {a : Sym n} (hh : HomogeneousOn U m a)
    (hd : ContDiffOn ℝ ∞ a ((U : Set _) ×ˢ {ξ | ξ ≠ 0}))
    (u v : TestSpace U) (hv : ∀ x ∈ tsupport u, ∀ᶠ y in 𝓝 x, v y = 1) :
    ∃ K : Kernel U, ProperlySupported K ∧ IsClassicalPsi m K ∧
      kernelSupport K ⊆ tsupport u ×ˢ tsupport v ∧
      ∃ f, HasLeftSymbol m K f ∧ PrincipalHomogeneous U m f (fun z => u z.1 * a z) := by
  let g := fun z : Base n => u z.1 * a z
  have hg : HomogeneousOn U m g := by
    intro x hx ξ hξ r hr
    simp only [g,hh x hx ξ hξ r hr,mul_smul_comm]
  have hgd : ContDiffOn ℝ ∞ g ((U : Set _) ×ˢ {ξ | ξ ≠ 0}) :=
    (u.contDiff.comp contDiff_fst).contDiffOn.mul hd
  obtain ⟨χ,hχ⟩ := symbolCutoffExists n
  let f := fun z : Base n => χ z.2 * g z
  have hpr : PrincipalHomogeneous U m f g := homogeneousCut hg hgd hχ
  obtain ⟨b,hb,hs⟩ := supportedCut u v hv
  obtain ⟨K,hK,⟨hk,hproper⟩,hl⟩ := ProperAction.quantize (cutSymbol ⟨hg,hgd⟩ hχ) b hb
  obtain ⟨χ',c,hc,he⟩ := hpr
  refine ⟨K,hproper,⟨hk,fun x hx => ⟨U,hx,f,⟨K,⟨le_rfl,fun _ => rfl⟩,hl⟩,χ',c,hc⟩⟩,?_,
    f,hl,χ',c,hc,he⟩
  intro z hz
  by_contra hn
  apply hz.2
  let W := (kernelDomain U : Set _) ∩ (tsupport u ×ˢ tsupport v)ᶜ
  refine ⟨W,⟨(kernelDomain U).isOpen.inter
    ((isClosed_tsupport u).prod (isClosed_tsupport v)).isOpen_compl,inter_subset_left,?_⟩,hz.1,hn⟩
  intro φ hφ
  obtain ⟨ψ,hψ⟩ := exists_cutoff n
  apply tendsto_nhds_unique (hK ψ hψ φ)
  apply tendsto_const_nhds.congr'
  filter_upwards with ε
  symm
  apply integral_eq_zero_of_ae
  filter_upwards with w
  by_cases hw : w ∈ tsupport φ
  · by_cases hu : w.1 ∈ tsupport u
    · have he' := hs w hu (fun h => (hφ hw).2 ⟨hu,h⟩)
      simp [cutoffKernel,inverseFourier,ProperAction.cut,he']
    · simp [cutoffKernel,inverseFourier,ProperAction.cut,g,image_eq_zero_of_notMem_tsupport hu]
  · simp [image_eq_zero_of_notMem_tsupport hw]

end Quantization

theorem chartPieces {a : Field A s r} (ha : Symbol B R m a) (C : Cutoffs A) :
    ∃ K : (k : C.I) → MatrixKernel (patch A (C.idx k)) s r,
    ∀ k i j, ProperlySupported (K k i j) ∧ IsClassicalPsi m (K k i j) ∧
      kernelSupport (K k i j) ⊆ tsupport (C.outCut k) ×ˢ tsupport (C.inCut k) ∧
      ∃ f, HasLeftSymbol m (K k i j) f ∧ PrincipalHomogeneous (patch A (C.idx k)) m f
        (fun z => C.outCut k z.1 * a (C.idx k) z i j) := by
  choose K hK using fun k i j =>
    chartQuantization ((ha.1 (C.idx k)).1 i j) ((ha.1 (C.idx k)).2 i j)
      (C.outCut k) (C.inCut k) (C.around k)
  exact ⟨K,hK⟩

theorem supportClosed (K : BundleKernel B R) : IsClosed (bundleKernelSupport K) := by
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

def Cutoffs.block (C : Cutoffs A) (k : C.I) : Set A.Base :=
  tsupport (liftCut A (C.idx k) (C.inCut k))

theorem Cutoffs.compact (C : Cutoffs A) (k : C.I) : IsCompact (C.block k) := by
  let e := A.chart (C.idx k)
  let ψ := C.inCut k
  have hc := ψ.hasCompactSupport.image_of_continuousOn
    (e.continuousOn_symm.mono ψ.tsupport_subset)
  refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hc.isClosed)
  intro x hx
  change liftCut A (C.idx k) ψ x ≠ 0 at hx
  by_cases h : x ∈ e.source
  · rw [liftCut,indicator_of_mem h] at hx
    exact ⟨e x,subset_tsupport ψ hx,e.left_inv h⟩
  · exact (hx (indicator_of_notMem h _)).elim

theorem Cutoffs.proper (C : Cutoffs A) (K : BundleKernel B R)
    (hs : bundleKernelSupport K ⊆ ⋃ k, C.block k ×ˢ C.block k) : BundleProperlySupported K := by
  have aux (f : A.Base × A.Base → A.Base) (hf : Continuous f)
      (hmem : ∀ k z, z ∈ C.block k ×ˢ C.block k → f z ∈ C.block k)
      (S : Set A.Base) (hc : IsCompact S) : IsCompact (bundleKernelSupport K ∩ f ⁻¹' S) := by
    have hfin : {k | (C.block k ∩ S).Nonempty}.Finite := C.finite.finite_nonempty_inter_compact hc
    have hcomp := hfin.isCompact_biUnion (fun k _ => (C.compact k).prod (C.compact k))
    refine hcomp.of_isClosed_subset ((supportClosed K).inter (hc.isClosed.preimage hf)) ?_
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp (hs hz.1)
    exact mem_iUnion₂.mpr ⟨k,⟨f z,hmem k z hk,hz.2⟩,hk⟩
  exact ⟨aux Prod.fst continuous_fst (fun _ _ h => h.1),
    aux Prod.snd continuous_snd (fun _ _ h => h.2)⟩


def unchartPair (A : SmoothAtlas n) (i j : A.Index) : Base n → A.Base × A.Base :=
  Prod.map (A.chart i).symm (A.chart j).symm

theorem unchartContinuous (A : SmoothAtlas n) (i j : A.Index) :
    ContinuousOn (unchartPair A i j) (rectangle (patch A i) (patch A j) : Set _) :=
  (A.chart i).continuousOn_symm.prodMap (A.chart j).continuousOn_symm

def Cutoffs.Supported (C : Cutoffs A) (K : C.I → BundleKernel B R) : Prop :=
  ∀ k i j a b φ, (K k).val i j a b φ ≠ 0 → ∃ z ∈ tsupport φ,
    unchartPair A i j z ∈ C.block k ×ˢ C.block k

variable {C : Cutoffs A} {K : C.I → BundleKernel B R}

private theorem activeFinite (C : Cutoffs A) (i j : A.Index) (S : Set (Base n))
    (hc : IsCompact S) (hs : S ⊆ rectangle (patch A i) (patch A j)) :
    {k | ((C.block k ×ˢ C.block k) ∩ unchartPair A i j '' S).Nonempty}.Finite :=
  (C.finite.prod_right C.block).finite_nonempty_inter_compact
    (hc.image_of_continuousOn ((unchartContinuous A i j).mono hs))

theorem Cutoffs.Supported.summable (h : C.Supported K) (i j : A.Index) (a b φ) :
    Summable (fun k => (K k).val i j a b φ) := by
  apply summable_of_hasFiniteSupport
  apply (activeFinite C i j _ φ.hasCompactSupport φ.tsupport_subset).subset
  intro k hk
  obtain ⟨z,hz,hw⟩ := h k i j a b φ hk
  exact ⟨_,hw,z,hz,rfl⟩

private def sumEntry (h : C.Supported K) (i j : A.Index) (a : Fin s) (b : Fin r) :
    RectangleTest (patch A i) (patch A j) →L[ℂ] ℂ := by
  classical
  refine TestFunction.limitCLM ℂ (fun φ => ∑' k, (K k).val i j a b φ)
    (fun S hs => ∑ k ∈ (activeFinite C i j S S.isCompact hs).toFinset,
      ((K k).val i j a b).comp (TestFunction.ofSupportedInCLM ℂ hs)) ?_
  intro S hs φ
  rw [sum_apply]
  refine tsum_eq_sum fun k hk => ?_
  by_contra hn
  obtain ⟨z,hz,hw⟩ := h k i j a b _ hn
  exact hk ((activeFinite C i j S S.isCompact hs).mem_toFinset.mpr
    ⟨_,hw,z,φ.tsupport_subset hz,rfl⟩)

def Cutoffs.Supported.sumKernel (h : C.Supported K) : BundleKernel B R where
  val := sumEntry h
  glue := by
    intro i j l t a b φ hφ
    by_cases hn : Nonempty C.I
    · obtain ⟨k₀⟩ := hn
      obtain ⟨ψ,hψ,_⟩ := (K k₀).glue i j l t a b φ hφ
      refine ⟨ψ,hψ,?_⟩
      have eq (k : C.I) : (K k).val i j a b φ =
          ∑ c, ∑ d, (K k).val l t c d (ψ c d) := by
        obtain ⟨w,hw,he⟩ := (K k).glue i j l t a b φ hφ
        have e : w = ψ := by
          funext c d
          ext z
          rw [hw,hψ]
        exact e ▸ he
      change (∑' k, (K k).val i j a b φ) =
        ∑ c, ∑ d, ∑' k, (K k).val l t c d (ψ c d)
      simp_rw [eq]
      rw [Summable.tsum_finsetSum]
      · exact Finset.sum_congr rfl fun c _ =>
          Summable.tsum_finsetSum (fun d _ => h.summable l t c d (ψ c d))
      · exact fun c _ => summable_sum (fun d _ => h.summable l t c d (ψ c d))
    · have : IsEmpty C.I := not_nonempty_iff.mp hn
      have empty (x : A.Base) : False := by
        have hx := (C.unity x).tsum_eq
        simp at hx
      refine ⟨fun _ _ => 0,?_,?_⟩
      · intro c d
        funext z
        exact (empty ((A.chart l).symm z.1)).elim
      · change (∑' k, (K k).val i j a b φ) =
          ∑ c, ∑ d, ∑' k, (K k).val l t c d 0
        simp

theorem Cutoffs.Supported.sum_proper (h : C.Supported K) :
    BundleProperlySupported h.sumKernel := by
  apply C.proper
  intro z hz
  by_contra hn
  obtain ⟨i,hi⟩ := A.cover z.1
  obtain ⟨j,hj⟩ := A.cover z.2
  have hcl := (C.finite.prod_right C.block).isClosed_iUnion
    (fun k => (C.compact k).isClosed.prod (C.compact k).isClosed)
  let W := (rectangle (patch A i) (patch A j) : Set _) ∩
    unchartPair A i j ⁻¹' (⋃ k, C.block k ×ˢ C.block k)ᶜ
  have ho : IsOpen W := (unchartContinuous A i j).isOpen_inter_preimage
    (rectangle _ _).isOpen hcl.isOpen_compl
  apply hz
  refine ⟨i,j,W,hi,hj,ho,⟨⟨(A.chart i).map_source hi,(A.chart j).map_source hj⟩,?_⟩,
    inter_subset_left,?_⟩
  · simpa [unchartPair,(A.chart i).left_inv hi,(A.chart j).left_inv hj] using hn
  · intro a b φ hφ
    change (∑' k, (K k).val i j a b φ) = 0
    suffices h0 : ∀ k, (K k).val i j a b φ = 0 by simp [h0]
    intro k
    by_contra hk
    obtain ⟨w,hw,hm⟩ := h k i j a b φ hk
    exact (hφ hw).2 (mem_iUnion.mpr ⟨k,hm⟩)


theorem Cutoffs.Supported.sum_offDiagonal (h : C.Supported K)
    (hd : ∀ k, BundleSmoothOffDiagonal (K k)) : BundleSmoothOffDiagonal h.sumKernel := by
  classical
  intro i j a b
  let D := rectangle (patch A i) (patch A j)
  let T := unchartPair A i j
  let W := {z : Base n | z ∈ D ∧ (T z).1 ≠ (T z).2}
  let P := fun k => C.block k ×ˢ C.block k
  have ho : IsOpen W := (unchartContinuous A i j).isOpen_inter_preimage D.isOpen
    isClosed_diagonal.isOpen_compl
  choose f hf he using fun k => hd k i j a b
  have van (k) (z) (hz : z ∈ W) (hn : T z ∉ P k) : f k z = 0 := by
    let V := W ∩ T ⁻¹' (P k)ᶜ
    have hv : IsOpen V := (unchartContinuous A i j).mono
      (show W ⊆ (D : Set _) from fun _ h' => h'.1) |>.isOpen_inter_preimage ho
        ((C.compact k).isClosed.prod (C.compact k).isClosed).isOpen_compl
    refine localUnique (D := D) hv (fun _ h' => h'.1.1)
      ((hf k).continuousOn.mono inter_subset_left) (continuousOn_const (c := (0:ℂ)))
      ?_ (show z ∈ V from ⟨hz,hn⟩)
    intro φ hφ
    rw [← he k φ (hφ.trans inter_subset_left)]
    simp only [zero_mul,integral_zero]
    by_contra hne
    obtain ⟨w,hw,hm⟩ := h k i j a b φ hne
    exact (hφ hw).2 hm
  let g := fun z => ∑' k, f k z
  refine ⟨g,?_,?_⟩
  · intro z hz
    change z ∈ W at hz
    have lf : LocallyFinite P := C.finite.prod_right C.block
    let S := (lf.point_finite (T z)).toFinset
    have hc : ContinuousAt T z := (unchartContinuous A i j).continuousAt (D.isOpen.mem_nhds hz.1)
    have eq : g =ᶠ[𝓝 z] fun w => ∑ k ∈ S, f k w := by
      filter_upwards [ho.eventually_mem hz,hc.eventually
        (lf.eventually_subset (fun k => (C.compact k).isClosed.prod (C.compact k).isClosed) (T z))]
        with w hw hsub
      exact tsum_eq_sum fun k hk => van k w hw (fun h' =>
        hk ((lf.point_finite _).mem_toFinset.mpr (hsub h')))
    exact ((ContDiffAt.sum (s := S) (fun k _ =>
      (hf k).contDiffAt (ho.mem_nhds hz))).congr_of_eventuallyEq eq).contDiffWithinAt
  · intro φ hφ
    let H := activeFinite C i j _ φ.hasCompactSupport φ.tsupport_subset
    change (∑' k, (K k).val i j a b φ) = _
    rw [tsum_eq_sum (s := H.toFinset)]
    · simp_rw [fun k => he k φ hφ]
      rw [← integral_finsetSum _ (fun k _ => testInt ho (hf k).continuousOn φ hφ)]
      apply integral_congr_ae
      filter_upwards with z
      rw [← Finset.sum_mul]
      by_cases hz : z ∈ tsupport φ
      · have eq : g z = ∑ k ∈ H.toFinset, f k z := tsum_eq_sum fun k hk =>
          van k z (hφ hz) fun hm => hk (H.mem_toFinset.mpr ⟨_,hm,z,hz,rfl⟩)
        rw [eq]
      · simp [image_eq_zero_of_notMem_tsupport hz]
    · intro k hk
      by_contra hn
      obtain ⟨z,hz,hm⟩ := h k i j a b φ hn
      exact hk (H.mem_toFinset.mpr ⟨_,hm,z,hz,rfl⟩)


section Sums
open private Realized realized_zero realized_add from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.ProperAction
open private padd from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.AmplitudeClassical
open AmplitudeReduction

private theorem plusSymbol {a b : Sym n} (ha : IsSymbol U m a) (hb : IsSymbol U m b) :
    IsSymbol U m (a+b) := by
  refine ⟨U.isOpen,ha.2.1.add hb.2.1,?_⟩
  intro X hX hc α β
  obtain ⟨A,hA,ba⟩ := ha.2.2 X hX hc α β
  obtain ⟨D,hD,bd⟩ := hb.2.2 X hX hc α β
  refine ⟨A+D,add_nonneg hA hD,fun x hx ξ => ?_⟩
  unfold mixed
  rw [padd (U.isOpen.prod isOpen_univ) ha.2.1 hb.2.1 _
    (show (x,ξ) ∈ _ from ⟨hX hx,trivial⟩),Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ba x hx ξ) (bd x hx ξ))

private theorem plusExpansion {a b : Sym n} {χ ψ c d}
    (ha : ClassicalExpansion U m a χ c) (hb : ClassicalExpansion U m b ψ d) :
    ClassicalExpansion U m (a+b) χ (c+d) := by
  have h := C01_01.change_cutoff hb ha.2.1
  refine ⟨plusSymbol ha.1 hb.1,ha.2.1,?_,?_⟩
  · intro j
    refine ⟨?_,(ha.2.2.1 j).2.add (hb.2.2.1 j).2⟩
    intro x hx ξ hξ t ht
    simp only [Pi.add_apply,(ha.2.2.1 j).1 x hx ξ hξ t ht,(hb.2.2.1 j).1 x hx ξ hξ t ht,smul_add]
  · intro N hN
    have eq : remainderSym (a+b) χ (c+d) N = remainderSym a χ c N + remainderSym b χ d N := by
      funext z
      simp only [remainderSym,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      abel
    rw [eq]
    exact plusSymbol (ha.2.2.2 N hN) (h.2.2.2 N hN)

private theorem plusLeft {a b : Sym n} {P Q : Kernel U} (hp : HasLeftSymbol m P a)
    (hq : HasLeftSymbol m Q b) : HasLeftSymbol m (P+Q) (a+b) := by
  obtain ⟨ha,L,hl,f,hf,ef⟩ := hp
  obtain ⟨hb,M,hm,g,hg,eg⟩ := hq
  refine ⟨plusSymbol ha hb,L+M,?_,f+g,hf.add hg,?_⟩
  · have hn : IsAmplitude U m (-left b) := by
      have e : -left b = scaleBase (fun _ => -1) (left b) := by funext z; simp [scaleBase]
      rw [e]
      exact scale_amp contDiff_const (leftAmplitude hb)
    have hz : IsAmplitude U m (0 : Amp n) := by
      have e : (0 : Amp n) = scaleBase (fun _ => 0) (left b) := by funext z; simp [scaleBase]
      rw [e]
      exact scale_amp contDiff_const (leftAmplitude hb)
    have hm' : IsAmplitudeKernel (left b) M := hm
    have h0 : IsAmplitudeKernel (0 : Amp n) (0 : Kernel U) := by
      simpa using kernel_sub (leftAmplitude hb) (leftAmplitude hb) hm' hm'
    have he : IsAmplitudeKernel (-left b) (-M) := by
      simpa using kernel_sub hz (leftAmplitude hb) h0 hm'
    change IsAmplitudeKernel (left a + left b) (L+M)
    simpa using kernel_sub (leftAmplitude ha) hn hl he
  · intro φ
    rw [show P+Q-(L+M) = P-L+(Q-M) by abel,add_apply,ef,eg]
    unfold kernelPairing
    simp only [Pi.add_apply,add_mul]
    exact (integral_add (testInt (kernelDomain U).isOpen hf.continuousOn φ φ.tsupport_subset)
      (testInt (kernelDomain U).isOpen hg.continuousOn φ φ.tsupport_subset)).symm

private def Germ (P : Kernel U) (m : ℝ) (x ξ : E n) (z : ℂ) : Prop :=
  ∃ (W : Opens (E n)) (L : Kernel W), x ∈ W ∧ KernelRestriction P L ∧ Realized m L ∧
    ∃ a χ c, HasLeftSymbol m L a ∧ ClassicalExpansion W m a χ c ∧ (ξ ≠ 0 → c 0 (x,ξ) = z)

variable {P Q : Kernel U} {x ξ : E n} {z w : ℂ}

private theorem restrictRealized {V : Opens (E n)} (h : V ≤ U) (hp : Realized m P) :
    Realized m (shrink h P) := by
  obtain ⟨a,ha,hp⟩ := hp
  exact ⟨a,⟨V.isOpen,ha.2.1.mono (prod_mono h (prod_mono h Subset.rfl)),
    fun X hx hc Y hy => ha.2.2 X (hx.trans h) hc Y (hy.trans h)⟩,shrinkAmp h hp⟩

private theorem restrictLeft {V : Opens (E n)} (h : V ≤ U) {a : Sym n} (hp : HasLeftSymbol m P a) :
    HasLeftSymbol m (shrink h P) a := by
  obtain ⟨ha,L,hl,f,hf,ef⟩ := hp
  refine ⟨symSub h ha,shrink h L,shrinkAmp h hl,f,hf.mono (prod_mono h h),?_⟩
  intro φ
  simp only [sub_apply,shrink_eval]
  exact ef (extendKernelTest h φ)

private theorem Germ.add (hp : Germ P m x ξ z) (hq : Germ Q m x ξ w) :
    Germ (P+Q) m x ξ (z+w) := by
  obtain ⟨V,L,hx,⟨hv,ev⟩,hr,a,χ,c,hl,hc,ec⟩ := hp
  obtain ⟨W,M,hy,⟨hw,ew⟩,hs,b,ψ,d,hm,hd,ed⟩ := hq
  have v : V ⊓ W ≤ V := inf_le_left
  have u : V ⊓ W ≤ W := inf_le_right
  refine ⟨V ⊓ W,shrink v L + shrink u M,⟨hx,hy⟩,⟨v.trans hv,?_⟩,
    realized_add (restrictRealized v hr) (restrictRealized u hs),
    a+b,χ,c+d,plusLeft (restrictLeft v hl) (restrictLeft u hm),
    plusExpansion (expSub v hc) (expSub u hd),fun h => congrArg₂ (· + ·) (ec h) (ed h)⟩
  intro φ
  rw [add_apply,add_apply,shrink_eval,shrink_eval,← ev,← ew]
  rfl

private theorem zeroGerm (hx : x ∈ U) (m : ℝ) (ξ : E n) : Germ (0 : Kernel U) m x ξ 0 := by
  obtain ⟨χ,hχ⟩ := symbolCutoffExists n
  have hh : HomogeneousOn U m (0 : Sym n) := fun _ _ _ _ _ _ => by simp
  have h : PrincipalHomogeneous U m (0 : Sym n) 0 := by
    simpa using! homogeneousCut hh contDiffOn_const hχ
  obtain ⟨_,c,hc,he⟩ := h
  refine ⟨U,0,hx,⟨le_rfl,fun _ => rfl⟩,realized_zero m U,0,_,c,
    ⟨hc.1,0,?_,0,contDiffOn_const,?_⟩,hc,fun hξ => (he x hx ξ hξ).symm⟩
  · obtain ⟨a,ha,hA⟩ := realized_zero m U
    change IsAmplitudeKernel (0 : Amp n) (0 : Kernel U)
    simpa using kernel_sub ha ha hA hA
  · intro φ
    simp [kernelPairing]

private theorem Germ.sum {I : Type} {L : I → Kernel U} {c : I → ℂ} (hx : x ∈ U)
    (h : ∀ i, Germ (L i) m x ξ (c i)) (S : Finset I) :
    Germ (∑ i ∈ S, L i) m x ξ (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using zeroGerm hx m ξ
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

private theorem Germ.congr {V : Opens (E n)} (hp : Germ P m x ξ z)
    (hv : V ≤ U) (hx : x ∈ V)
    (he : ∀ φ : KernelTest U, tsupport φ ⊆ kernelDomain V → P φ = Q φ) : Germ Q m x ξ z := by
  obtain ⟨W,L,hw,⟨hs,ew⟩,hr,a,χ,c,hl,hc,ec⟩ := hp
  have v : V ⊓ W ≤ V := inf_le_left
  have u : V ⊓ W ≤ W := inf_le_right
  refine ⟨V ⊓ W,shrink u L,⟨hx,hw⟩,⟨v.trans hv,?_⟩,restrictRealized u hr,
    a,χ,c,restrictLeft u hl,expSub u hc,ec⟩
  intro φ
  rw [← he _ (φ.tsupport_subset.trans (prod_mono v v)),shrink_eval,← ew]
  rfl

private theorem germ_of_classical (hp : IsClassicalPsi m P) (hx : x ∈ U)
    (hz : ξ ≠ 0 → ∀ c, Change.PrincipalAt P m x ξ c → c = z) : Germ P m x ξ z := by
  obtain ⟨V,hv,L,⟨hvu,ev⟩,p,hp',hl⟩ := hp.1.2 x hx
  obtain ⟨W,hw,a,⟨M,⟨hwu,ew⟩,hm⟩,χ,c,hc⟩ := hp.2 x hx
  have v : V ⊓ W ≤ V := inf_le_left
  have u : V ⊓ W ≤ W := inf_le_right
  have eq : shrink v L = shrink u M := by
    ext φ
    rw [shrink_eval,shrink_eval,← ev,← ew]
    rfl
  refine ⟨V ⊓ W,shrink v L,⟨hv,hw⟩,⟨v.trans hvu,?_⟩,restrictRealized v ⟨p,hp',hl⟩,
    a,χ,c,eq.symm ▸ restrictLeft u hm,expSub u hc,?_⟩
  · intro φ
    rw [shrink_eval,← ev]
    rfl
  · exact fun hξ => hz hξ _ ⟨W,a,c 0,hw,⟨M,⟨hwu,ew⟩,hm⟩,⟨χ,c,hc,fun _ _ _ _ => rfl⟩,rfl⟩

private theorem Germ.atPoint (h : Germ P m x ξ z) (hξ : ξ ≠ 0) :
    Change.PrincipalAt P m x ξ z := by
  obtain ⟨V,L,hv,hs,_,a,χ,c,hl,hc,ec⟩ := h
  exact ⟨V,a,c 0,hv,⟨L,hs,hl⟩,⟨χ,c,hc,fun _ _ _ _ => rfl⟩,(ec hξ).symm⟩

private theorem classical_of_germs (ho : SmoothOffDiagonal P)
    (h : ∀ x ∈ U, ∃ z, Germ P m x 0 z) : IsClassicalPsi m P := by
  refine ⟨⟨ho,?_⟩,?_⟩
  · intro x hx
    obtain ⟨_,V,L,hv,hs,hr,_⟩ := h x hx
    exact ⟨V,hv,L,hs,hr⟩
  · intro x hx
    obtain ⟨_,V,L,hv,hs,_,a,χ,c,hl,hc,_⟩ := h x hx
    exact ⟨V,hv,a,⟨L,hs,hl⟩,χ,c,hc⟩

private theorem diagonalSmooth {M : BundleKernel B R} (h : BundleSmoothOffDiagonal M)
    (i) (a b) : SmoothOffDiagonal (diagonalKernel M i a b) := by
  obtain ⟨f,hf,he⟩ := h i i a b
  have sub : offDiag (patch A i) ⊆ {z : Base n | z ∈ rectangle (patch A i) (patch A i) ∧
      (A.chart i).symm z.1 ≠ (A.chart i).symm z.2} :=
    fun _ hz => ⟨hz.1,fun e => hz.2 ((A.chart i).symm.injOn hz.1.1 hz.1.2 e)⟩
  exact ⟨f,hf.mono sub,fun φ hs => he φ (hs.trans sub)⟩

theorem Cutoffs.out_mem (C : Cutoffs A) (k) (y : A.Base)
    (hy : liftCut A (C.idx k) (C.outCut k) y ≠ 0) : y ∈ C.block k := by
  apply subset_tsupport
  change liftCut A (C.idx k) (C.inCut k) y ≠ 0
  unfold liftCut at *
  by_cases h : y ∈ (A.chart (C.idx k)).source
  · rw [indicator_of_mem h] at hy ⊢
    rw [(C.around k _ (subset_tsupport _ hy)).self_of_nhds]
    exact one_ne_zero
  · exact (hy (indicator_of_notMem h _)).elim

def Cutoffs.WeightedPrincipal (C : Cutoffs A) (K : C.I → BundleKernel B R) (m : ℝ)
    (a : Field A s r) : Prop :=
  ∀ k i x, x ∈ patch A i → ∀ ξ, ξ ≠ 0 → ∀ u v c,
    Change.PrincipalAt (diagonalKernel (K k) i u v) m x ξ c →
      c = liftCut A (C.idx k) (C.outCut k) ((A.chart i).symm x) * a i (x,ξ) u v

private theorem sumGerm (h : C.Supported K) {a : Field A s r}
    (hc : ∀ k, IsClassicalBundlePsi m (K k)) (hw : C.WeightedPrincipal K m a)
    (i : A.Index) (x) (hx : x ∈ patch A i) (ξ : E n) (u v) :
    Germ (diagonalKernel h.sumKernel i u v) m x ξ (a i (x,ξ) u v) := by
  classical
  obtain ⟨T,ht,hxt,hs⟩ := exists_compact_between isCompact_singleton (patch A i).isOpen
    (singleton_subset_iff.mpr hx)
  let V : Opens (E n) := ⟨interior T,isOpen_interior⟩
  let F := activeFinite C i i (T ×ˢ T) (ht.prod ht) (prod_mono hs hs)
  let S := F.toFinset
  let c := fun k => liftCut A (C.idx k) (C.outCut k) ((A.chart i).symm x) * a i (x,ξ) u v
  have he : ∑ k ∈ S, c k = a i (x,ξ) u v := by
    have hu := ((C.unity ((A.chart i).symm x)).mul_right (a i (x,ξ) u v)).tsum_eq
    rw [one_mul] at hu
    refine (tsum_eq_sum (f := c) (s := S) ?_).symm.trans hu
    intro k hk
    by_contra hn
    have hm := C.out_mem k _ (left_ne_zero_of_mul hn)
    exact hk (F.mem_toFinset.mpr ⟨_,⟨hm,hm⟩,(x,x),⟨interior_subset (hxt rfl),
      interior_subset (hxt rfl)⟩,rfl⟩)
  have hg (k) : Germ (diagonalKernel (K k) i u v) m x ξ (c k) :=
    germ_of_classical ((hc k).2 i u v) hx (fun hξ => hw k i x hx ξ hξ u v)
  have hsum := Germ.sum hx hg S
  rw [he] at hsum
  refine hsum.congr (V := V) (interior_subset.trans hs) (hxt rfl) ?_
  intro φ hφ
  rw [sum_apply]
  symm
  change (∑' k, (K k).val i i u v φ) = _
  refine tsum_eq_sum fun k hk => ?_
  by_contra hn
  obtain ⟨z,hz,hm⟩ := h k i i u v φ hn
  exact hk (F.mem_toFinset.mpr ⟨_,hm,z,⟨interior_subset (hφ hz).1,
    interior_subset (hφ hz).2⟩,rfl⟩)

theorem assembleQuantization (law : Change.Expected.framePrincipal) (h : C.Supported K)
    {a : Field A s r} (ha : Symbol B R m a)
    (hc : ∀ k, IsClassicalBundlePsi m (K k)) (hw : C.WeightedPrincipal K m a) :
    BundleProperlySupported h.sumKernel ∧ IsClassicalBundlePsi m h.sumKernel ∧
      Principal m h.sumKernel a := by
  have ho := h.sum_offDiagonal fun k => (hc k).1
  have hclass : IsClassicalBundlePsi m h.sumKernel :=
    ⟨ho,fun i u v => classical_of_germs (diagonalSmooth ho i u v)
      (fun x hx => ⟨_,sumGerm h hc hw i x hx 0 u v⟩)⟩
  refine ⟨h.sum_proper,hclass,ha,?_⟩
  intro i x hx ξ hξ u v c
  obtain ⟨M,hM⟩ := localLaw law hclass i i x (common_self i hx) ξ hξ
  have he := (sumGerm h hc hw i x hx ξ u v).atPoint hξ
  exact ⟨fun e => ((hM u v).2 _ e).trans ((hM u v).2 _ he).symm,fun e => e.symm ▸ he⟩

end Sums

theorem Cutoffs.block_subset (C : Cutoffs A) (k) :
    C.block k ⊆ (A.chart (C.idx k)).source := by
  let e := A.chart (C.idx k)
  let ψ := C.inCut k
  have hc := ψ.hasCompactSupport.image_of_continuousOn
    (e.continuousOn_symm.mono ψ.tsupport_subset)
  have sub : e.symm '' tsupport ψ ⊆ e.source := by
    rintro _ ⟨x,hx,rfl⟩
    exact e.map_target (ψ.tsupport_subset hx)
  refine (closure_minimal ?_ hc.isClosed).trans sub
  intro x hx
  change liftCut A (C.idx k) ψ x ≠ 0 at hx
  by_cases h : x ∈ e.source
  · rw [liftCut,indicator_of_mem h] at hx
    exact ⟨e x,subset_tsupport ψ hx,e.left_inv h⟩
  · exact (hx (indicator_of_notMem h _)).elim

private theorem liftGerm {P : Kernel U} {V : Opens (E n)} (h : V ≤ U) {x ξ c}
    (hg : Germ (shrink h P) m x ξ c) : Germ P m x ξ c := by
  obtain ⟨W,L,hx,⟨hw,he⟩,hr,hs⟩ := hg
  refine ⟨W,L,hx,⟨hw.trans h,?_⟩,hr,hs⟩
  intro φ
  rw [← he,shrink_eval]
  rfl

private theorem outsideGerm (h : C.Supported K) (k) (j : A.Index) (x) (hx : x ∈ patch A j)
    (hn : (A.chart j).symm x ∉ C.block k) (ξ : E n) (u v) :
    Germ (diagonalKernel (K k) j u v) m x ξ 0 := by
  let V : Opens (E n) := ⟨_,(A.chart j).symm.isOpen_inter_preimage (C.compact k).isClosed.isOpen_compl⟩
  have sub : V ≤ patch A j := fun _ h' => h'.1
  refine (zeroGerm hx m ξ).congr sub ⟨hx,hn⟩ ?_
  intro φ hφ
  change (0 : ℂ) = (K k).val j j u v φ
  symm
  by_contra he
  obtain ⟨z,hz,hm⟩ := h k j j u v φ he
  exact (hφ hz).1.2 hm.1

theorem chartExtensionClassical (conjugation : Change.Expected.conjugation) (h : C.Supported K)
    (k) (hoff : BundleSmoothOffDiagonal (K k))
    (hcl : EntrywiseKernel (IsClassicalPsi m) (diagonalKernel (K k) (C.idx k))) :
    IsClassicalBundlePsi m (K k) := by
  refine ⟨hoff,fun j u v => classical_of_germs (diagonalSmooth hoff j u v) ?_⟩
  intro x hx
  by_cases hn : (A.chart j).symm x ∈ C.block k
  · let i := C.idx k
    have ht : x ∈ common A i j := ⟨hx,C.block_subset k hn⟩
    have old : EntrywiseKernel (IsClassicalPsi m) (localK (K k) j i) :=
      fun a b => classicalSub (common_le A j i) (hcl a b)
    have new := (conjugation (chartChange A i j) (frames R i j) (frames B i j)
      false m _ (fun a b => (old a b).1)).2 _ (conjugateLocal (K k) i j)
    exact ⟨0,liftGerm (common_le A i j)
      (germ_of_classical (new.2.2.1 old u v) ht (fun h0 => (h0 rfl).elim))⟩
  · exact ⟨0,outsideGerm h k j x hx hn _ u v⟩

theorem chartExtensionLaw (law : Change.Expected.framePrincipal) (h : C.Supported K)
    {a : Field A s r} (ha : Symbol B R m a) (hc : ∀ k, IsClassicalBundlePsi m (K k))
    (hl : ∀ k u v, ∃ f, HasLeftSymbol m (diagonalKernel (K k) (C.idx k) u v) f ∧
      PrincipalHomogeneous (patch A (C.idx k)) m f
        (fun z => C.outCut k z.1 * a (C.idx k) z u v)) : C.WeightedPrincipal K m a := by
  intro k j x hx ξ hξ u v c hp
  let i := C.idx k
  let y := (A.chart j).symm x
  by_cases hn : y ∈ C.block k
  · have hi : y ∈ (A.chart i).source := C.block_subset k hn
    have ht : x ∈ common A i j := ⟨hx,hi⟩
    obtain ⟨M,hM⟩ := localLaw law (hc k) i j x ht ξ hξ
    let t := transition A i j x
    let η := cotangentTransition A i j x ξ
    have he : M = C.outCut k t • a i (t,η) := by
      ext b d
      obtain ⟨f,hf,hb⟩ := hl k b d
      symm
      exact (hM b d).1 _ ⟨patch A i,f,(fun z => C.outCut k z.1 * a i z b d),
        (trans_maps A i j ht).1,⟨_,⟨le_rfl,fun _ => rfl⟩,hf⟩,hb,rfl⟩
    rw [(hM u v).2 _ hp,he,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,
      show a i (t,η) * B.S i j x = _ from ha.2 i j x ht ξ hξ,
      Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr ((frames R i j).2 x ht))]
    unfold liftCut
    rw [indicator_of_mem hi]
    rfl
  · have hzero : liftCut A (C.idx k) (C.outCut k) y = 0 :=
      by_contra fun he => hn (C.out_mem k y he)
    obtain ⟨M,hM⟩ := localLaw law (hc k) j j x (common_self j hx) ξ hξ
    have he := (outsideGerm (m := m) h k j x hx hn ξ u v).atPoint hξ
    rw [show c = 0 from ((hM u v).2 _ hp).trans ((hM u v).2 _ he).symm,hzero,zero_mul]

/-- A chart square with compact kernel support can be extended by zero.
This extension statement is independent of the order and does
not require any symbol estimates or any order parameter. -/
def ChartExtension : Prop :=
  ∀ {n s r : ℕ} {A : SmoothAtlas n} (B : FrameBundle A r) (R : FrameBundle A s)
    (i : A.Index) (T : Set A.Base), IsCompact T → T ⊆ (A.chart i).source →
    ∀ L : MatrixKernel (patch A i) s r, EntrywiseKernel SmoothOffDiagonal L →
      (∀ u v, MapsTo (unchartPair A i i) (kernelSupport (L u v)) (T ×ˢ T)) →
      ∃ M : BundleKernel B R, diagonalKernel M i = L ∧ BundleSmoothOffDiagonal M ∧
        ∀ l j u v φ, M.val l j u v φ ≠ 0 → ∃ z ∈ tsupport φ, unchartPair A l j z ∈ T ×ˢ T

private theorem liftSupport (i : A.Index) (f : TestSpace (patch A i)) {t : E n}
    (ht : t ∈ tsupport f) : (A.chart i).symm t ∈ tsupport (liftCut A i f) := by
  have he := (A.chart i).continuousAt_symm (f.tsupport_subset ht)
  rw [tsupport,mem_closure_iff_frequently] at ht ⊢
  intro hn
  apply ht
  filter_upwards [he.eventually hn,(A.chart i).open_target.eventually_mem
    (f.tsupport_subset (show t ∈ tsupport f from mem_closure_iff_frequently.mpr ht))] with y hy hm
  intro hne
  apply hy
  change liftCut A i f ((A.chart i).symm y) ≠ 0
  rw [liftCut,indicator_of_mem ((A.chart i).map_target hm),(A.chart i).right_inv hm]
  exact hne

theorem quantize_of_extension (law : Change.Expected.framePrincipal)
    (conjugation : Change.Expected.conjugation) (extend : ChartExtension) : Expected.quantize := by
  intro n s r A B R m a ha
  obtain ⟨C⟩ := cutoffs_conditional A
  obtain ⟨L,hL⟩ := chartPieces ha C
  have maps (k : C.I) (u v) : MapsTo (unchartPair A (C.idx k) (C.idx k))
      (kernelSupport (L k u v)) (C.block k ×ˢ C.block k) := by
    intro z hz
    obtain ⟨hx,hy⟩ := (hL k u v).2.2.1 hz
    have hx' : z.1 ∈ tsupport (C.inCut k) :=
      subset_tsupport _ (show C.inCut k z.1 ≠ 0 by
        rw [(C.around k _ hx).self_of_nhds]; exact one_ne_zero)
    exact ⟨liftSupport _ _ hx',liftSupport _ _ hy⟩
  choose M hM ho hs using fun k => extend B R (C.idx k) (C.block k) (C.compact k)
    (C.block_subset k) (L k) (fun u v => (hL k u v).2.1.1.1) (maps k)
  have supp : C.Supported M := hs
  have hc (k) := chartExtensionClassical (m := m) conjugation supp k (ho k)
    (by rw [hM]; exact fun u v => (hL k u v).2.1)
  have hw := chartExtensionLaw law supp ha hc (fun k u v => by
    rw [hM]; exact (hL k u v).2.2.2)
  exact ⟨_,assembleQuantization law supp ha hc hw⟩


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
abbrev base (A : SmoothAtlas n) (I : Idx A) := unchartPair A I.1 I.2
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

private theorem base_move (hz : z ∈ dom A I J) : base A I (move A I J z) = base A J z :=
  Prod.ext ((A.chart I.1).left_inv hz.1.2) ((A.chart I.2).left_inv hz.2.2)

private theorem dom_of_base {w : Pair n} (hz : z ∈ box A J) (hw : w ∈ box A I)
    (e : base A I w = base A J z) : z ∈ dom A I J := by
  refine ⟨⟨hz.1,?_⟩,⟨hz.2,?_⟩⟩
  · change (base A J z).1 ∈ (A.chart I.1).source
    rw [← e]; exact (A.chart I.1).map_target hw.1
  · change (base A J z).2 ∈ (A.chart I.2).source
    rw [← e]; exact (A.chart I.2).map_target hw.2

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

private def transport (I J : Idx A) (a b c d) (φ : Test A I) :=
  pull (dom A I J) (wt B R I J a b c d) (move A I J) φ

private theorem transport_support (a b c d) (φ : Test A I) (hφ : tsupport φ ⊆ dom A J I) :
    tsupport (transport B R I J a b c d φ) ⊆ move A J I '' tsupport φ := by
  apply closure_minimal _ (φ.hasCompactSupport.image_of_continuousOn
    ((move_smooth A J I).continuousOn.mono hφ)).isClosed
  intro z hz
  change pull _ _ _ _ z ≠ 0 at hz
  unfold pull at hz
  by_cases h : z ∈ dom A I J
  · rw [indicator_of_mem h] at hz
    exact ⟨_,subset_tsupport φ (right_ne_zero_of_mul hz),back h⟩
  · exact (hz (indicator_of_notMem h _)).elim

private theorem transport_test (a b c d) (φ : Test A I) (hφ : tsupport φ ⊆ dom A J I) :
    ∃ ψ : Test A J, ⇑ψ = transport B R I J a b c d φ := by
  have hc := φ.hasCompactSupport.image_of_continuousOn ((move_smooth A J I).continuousOn.mono hφ)
  have ht := transport_support B R a b c d φ hφ
  have hs : tsupport (transport B R I J a b c d φ) ⊆ dom A I J := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := ht hx
    exact moved (hφ hy)
  exact ⟨⟨_,pullSmooth (op A I J) (wt_smooth B R _ _ _ _ _ _) (move_smooth A I J) φ.contDiff hs,
    hc.of_isClosed_subset (isClosed_tsupport _) ht,hs.trans (incl A I J)⟩,rfl⟩


private theorem meetClosed {S : Set (Pair n)} {T : Set (A.Base × A.Base)} (hc : IsClosed S)
    (hs : S ⊆ box A J) (ht : IsClosed T) : IsClosed (S ∩ base A J ⁻¹' T) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  by_cases h : z ∈ S
  · have cn := (unchartContinuous A J.1 J.2).continuousAt ((box A J).isOpen.mem_nhds (hs h))
    have hn : base A J z ∉ T := fun ha => hz ⟨h,ha⟩
    filter_upwards [cn.eventually (ht.isOpen_compl.eventually_mem hn)] with y hy
    exact fun h' => hy h'.2
  · filter_upwards [hc.isOpen_compl.eventually_mem h] with y hy
    exact fun h' => hy h'.1

private theorem cutTransport (I J : Idx A) (ρ : Test A J) (a b c d) :
    ∃ L : Test A I →L[ℂ] Test A J, ∀ φ z, L φ z = ρ z * transport B R I J a b c d φ z := by
  let g := fun z => ρ z * wt B R I J a b c d z
  have hs (S : Compacts (Pair n)) (hS : (S : Set (Pair n)) ⊆ box A I) :
      ∃ D : Compacts (Pair n), (D : Set _) ⊆ dom A I J ∧
        ∀ φ : Fixed S, tsupport (pull (dom A I J) g (move A I J) φ) ⊆ D := by
    have hc := S.isCompact.image_of_continuousOn ((unchartContinuous A I.1 I.2).mono hS)
    have hcl := meetClosed (A := A) (J := J) (isClosed_tsupport ρ) ρ.tsupport_subset hc.isClosed
    refine ⟨⟨_,ρ.hasCompactSupport.of_isClosed_subset hcl inter_subset_left⟩,?_,?_⟩
    · rintro z ⟨hz,w,hw,he⟩
      exact dom_of_base (ρ.tsupport_subset hz) (hS hw) he
    · intro φ
      apply closure_minimal _ hcl
      intro z hz
      change pull _ _ _ _ z ≠ 0 at hz
      unfold pull g at hz
      by_cases h : z ∈ dom A I J
      · rw [indicator_of_mem h] at hz
        exact ⟨subset_tsupport ρ (left_ne_zero_of_mul (left_ne_zero_of_mul hz)),
          _,φ.tsupport_subset (subset_tsupport φ (right_ne_zero_of_mul hz)),base_move h⟩
      · exact (hz (indicator_of_notMem h _)).elim
  obtain ⟨L,hL⟩ := pullMap (op A I J) (incl A I J)
    (ρ.contDiff.contDiffOn.mul (wt_smooth B R I J a b c d)) (move_smooth A I J) hs
  refine ⟨L,fun φ z => ?_⟩
  rw [hL]
  by_cases hz : z ∈ dom A I J <;> simp [transport,pull,hz,mul_assoc]

private theorem chain (i j k : A.Index) {x} (hj : x ∈ overlap A j k) :
    transition A i j (transition A j k x) = transition A i k x := by
  unfold transition
  rw [(A.chart j).left_inv hj.2]

private theorem jac_chain (i j k : A.Index) {x} (hj : x ∈ overlap A j k)
    (hi : x ∈ overlap A i k) :
    absJacobian (transition A i k) x =
      absJacobian (transition A i j) (transition A j k x) * absJacobian (transition A j k) x := by
  have he : transition A i j ∘ transition A j k =ᶠ[𝓝 x] transition A i k :=
    eventually_of_mem ((common A j k).isOpen.mem_nhds hj) (fun _ h => chain i j k h)
  have h : transition A j k x ∈ overlap A i j := by
    refine ⟨(A.chart j).map_source hj.2,?_⟩
    change (A.chart j).symm (A.chart j ((A.chart k).symm x)) ∈ (A.chart i).source
    rw [(A.chart j).left_inv hj.2]
    exact hi.2
  have d (a b : A.Index) (t) (h' : t ∈ overlap A a b) :
      DifferentiableAt ℝ (transition A a b) t :=
    ((A.smooth a b).contDiffAt ((common A a b).isOpen.mem_nhds h')).differentiableAt (by simp)
  unfold absJacobian
  rw [← he.fderiv_eq,fderiv_comp x (d i j _ h) (d j k _ hj)]
  change |LinearMap.det ((fderiv ℝ (transition A i j) (transition A j k x)).toLinearMap.comp
    (fderiv ℝ (transition A j k) x).toLinearMap)| = _
  rw [LinearMap.det_comp,abs_mul]

private theorem third (hj : z ∈ dom A J H) (hi : z ∈ dom A I H) :
    move A J H z ∈ dom A I J :=
  dom_of_base (incl A H J (moved hj)) (incl A H I (moved hi))
    ((base_move hi).trans (base_move hj).symm)

private theorem move_chain (I : Idx A) (hj : z ∈ dom A J H) :
    move A I J (move A J H z) = move A I H z :=
  Prod.ext (chain _ _ _ hj.1) (chain _ _ _ hj.2)

private theorem wt_chain (hj : z ∈ dom A J H) (hi : z ∈ dom A I H) (a b e f) :
    wt B R I H a b e f z = ∑ c, ∑ d, wt B R J H c d e f z *
      wt B R I J a b c d (move A J H z) := by
  have ho := R.cocycle I.1 J.1 H.1 _ hj.1 hi.1
  have hi' := B.cocycle H.2 J.2 I.2 _ (third hi hj).2 (moved hi).2
  change B.S H.2 J.2 (transition A J.2 I.2 (transition A I.2 H.2 z.2)) *
    B.S J.2 I.2 (transition A I.2 H.2 z.2) = B.S H.2 I.2 (transition A I.2 H.2 z.2) at hi'
  rw [chain _ _ _ hi.2] at hi'
  simp only [wt,move,Prod.map_fst,Prod.map_snd,chain I.2 J.2 H.2 hj.2]
  rw [← ho,← hi',jac_chain _ _ _ hj.1 hi.1,Complex.ofReal_mul,Matrix.mul_apply,Matrix.mul_apply,
    Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem transport_chain (a b e f) (φ : Test A I) (hφ : tsupport φ ⊆ dom A J I)
    (ψ : Fin s → Fin r → Test A J)
    (he : ∀ c d, ⇑(ψ c d) = transport B R I J a b c d φ) (z : Pair n) :
    transport B R I H a b e f φ z =
      ∑ c, ∑ d, transport B R J H c d e f (ψ c d) z := by
  by_cases hj : z ∈ dom A J H
  · simp only [transport,pull,indicator_of_mem hj]
    by_cases hi : z ∈ dom A I H
    · rw [indicator_of_mem hi,wt_chain B R hj hi,Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [he,transport,pull,indicator_of_mem (third hj hi),move_chain I hj,mul_assoc]
    · have h : move A J H z ∉ dom A I J := by
        intro hx
        exact hi (dom_of_base (incl A J H hj) (incl A J I (moved hx))
          ((base_move hx).trans (base_move hj)))
      simp [hi,he,transport,pull,h]
  · simp only [transport,pull,indicator_of_notMem hj,Finset.sum_const_zero]
    by_cases hi : z ∈ dom A I H
    · have h : move A I H z ∉ tsupport φ := by
        intro hx
        have h' := hφ hx
        exact hj (dom_of_base (incl A I H hi) (incl A I J (moved h'))
          ((base_move h').trans (base_move hi)))
      rw [indicator_of_mem hi,image_eq_zero_of_notMem_tsupport h,mul_zero]
    · exact indicator_of_notMem hi _

private theorem self_move (hz : z ∈ box A I) : move A I I z = z :=
  Prod.ext ((A.chart I.1).right_inv hz.1) ((A.chart I.2).right_inv hz.2)

private theorem self_jac (i : A.Index) {x} (hx : x ∈ patch A i) :
    absJacobian (transition A i i) x = 1 := by
  have e : transition A i i =ᶠ[𝓝 x] id :=
    eventually_of_mem ((patch A i).isOpen.mem_nhds hx) fun _ h => (A.chart i).right_inv h
  rw [absJacobian,e.fderiv_eq,fderiv_id]
  simp

private theorem transport_self (a b c d) (φ : Test A I) (hz : z ∈ box A I) :
    transport B R I I a b c d φ z =
      (1 : Matrix (Fin s) (Fin s) ℂ) a c * (1 : Matrix (Fin r) (Fin r) ℂ) d b * φ z := by
  have h : z ∈ dom A I I := ⟨common_self _ hz.1,common_self _ hz.2⟩
  rw [transport,pull,indicator_of_mem h,self_move hz,wt,R.unit _ _ hz.1,
    show transition A I.2 I.2 z.2 = z.2 from (A.chart I.2).right_inv hz.2,
    B.unit _ _ hz.2,self_jac _ hz.1,Complex.ofReal_one,mul_one]

variable {i : A.Index}
private def cutMap (ρ : KernelTest (patch A i)) (I : Idx A) (a : Fin s) (b : Fin r) (c : Fin s) (d : Fin r) :
    Test A I →L[ℂ] KernelTest (patch A i) :=
  (cutTransport B R I (i,i) ρ a b c d).choose

private theorem cutMap_apply (ρ : KernelTest (patch A i)) (I : Idx A) (a b c d) (φ : Test A I) (z) :
    cutMap B R ρ I a b c d φ z = ρ z * transport B R I (i,i) a b c d φ z :=
  (cutTransport B R I (i,i) ρ a b c d).choose_spec _ _

variable (ρ : KernelTest (patch A i)) (L : MatrixKernel (patch A i) s r)

private def entry (I : Idx A) (a : Fin s) (b : Fin r) : Test A I →L[ℂ] ℂ :=
  ∑ c, ∑ d, (L c d).comp (cutMap B R ρ I a b c d)

private theorem entry_apply (I : Idx A) (a b) (φ : Test A I) :
    entry B R ρ L I a b φ = ∑ c, ∑ d, L c d (cutMap B R ρ I a b c d φ) := by
  simp only [entry,sum_apply,ContinuousLinearMap.comp_apply]

private theorem entry_comp (a b) (φ : Test A I) (hφ : tsupport φ ⊆ dom A J I)
    (ψ : Fin s → Fin r → Test A J)
    (he : ∀ c d, ⇑(ψ c d) = transport B R I J a b c d φ) :
    entry B R ρ L I a b φ = ∑ c, ∑ d, entry B R ρ L J c d (ψ c d) := by
  have eq (e f) : cutMap B R ρ I a b e f φ =
      ∑ c, ∑ d, cutMap B R ρ J c d e f (ψ c d) := by
    ext z
    change cutMap _ _ _ _ _ _ _ _ _ z =
      (FunLike.coeAddMonoidHom (KernelTest (patch A i)) (Pair n) ℂ (∑ c, ∑ d,
        cutMap B R ρ J c d e f (ψ c d))) z
    simp only [map_sum,Finset.sum_apply,FunLike.coeAddMonoidHom_apply,cutMap_apply,
      transport_chain B R a b e f φ hφ ψ he,Finset.mul_sum]
  simp only [entry_apply,eq,map_sum]
  let G := fun (p q : Fin s × Fin r) => L p.1 p.2 (cutMap B R ρ J q.1 q.2 p.1 p.2 (ψ q.1 q.2))
  simpa only [Fintype.sum_prod_type,G] using (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := G))

private def extendKernel : BundleKernel B R where
  val l j a b := entry B R ρ L (l,j) a b
  glue := by
    intro l j k t a b φ hφ
    choose ψ he using fun c d => transport_test B R (I := (l,j)) (J := (k,t)) a b c d φ hφ
    refine ⟨ψ,?_,entry_comp B R ρ L (I := (l,j)) (J := (k,t)) a b φ hφ ψ he⟩
    intro c d
    rw [he,transport,pull]
    apply indicator_congr
    intro z hz
    simp only [wt,move]
    rw [mul_right_comm]
    rfl

private theorem recover (hρ : ∀ c d z, z ∈ kernelSupport (L c d) → ∀ᶠ w in 𝓝 z, ρ w = 1) :
    diagonalKernel (extendKernel B R ρ L) i = L := by
  funext a b
  ext φ
  change entry B R ρ L (i,i) a b φ = _
  erw [entry_apply]
  have he (c d) : L c d (cutMap B R ρ (i,i) a b c d φ) =
      ((1 : Matrix (Fin s) (Fin s) ℂ) a c * (1 : Matrix (Fin r) (Fin r) ℂ) d b) • L c d φ := by
    rw [← map_smul,← sub_eq_zero,← map_sub]
    apply ProperAction.vanish
    intro z hz
    filter_upwards [hρ c d z hz,(kernelDomain (patch A i)).isOpen.eventually_mem hz.1] with w hw h
    change cutMap _ _ _ _ _ _ _ _ _ w - _ * φ w = 0
    erw [cutMap_apply,hw,one_mul,transport_self B R _ _ _ _ _ h,sub_self]
  simp [he,Matrix.one_apply,ite_mul,mul_ite]

private theorem base_support {T : Set A.Base}
    (hs : ∀ u v, MapsTo (base A (i,i)) (kernelSupport (L u v)) (T ×ˢ T))
    (I : Idx A) (a b) (φ : Test A I) (hn : entry B R ρ L I a b φ ≠ 0) :
    ∃ z ∈ tsupport φ, base A I z ∈ T ×ˢ T := by
  by_contra h
  apply hn
  rw [entry_apply]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  apply ProperAction.vanish
  intro z hz
  have hc := φ.hasCompactSupport.image_of_continuousOn
    ((unchartContinuous A I.1 I.2).mono φ.tsupport_subset)
  have h0 : base A (i,i) z ∉ base A I '' tsupport φ := by
    rintro ⟨w,hw,he⟩
    exact h ⟨w,hw,he.symm ▸ hs c d hz⟩
  have cn := (unchartContinuous A i i).continuousAt ((kernelDomain (patch A i)).isOpen.mem_nhds hz.1)
  filter_upwards [cn.eventually (hc.isClosed.isOpen_compl.eventually_mem h0)] with w hw
  rw [cutMap_apply,transport,pull]
  by_cases hy : w ∈ dom A I (i,i)
  · have h' : move A I (i,i) w ∉ tsupport φ := fun hx => hw ⟨_,hx,base_move hy⟩
    rw [indicator_of_mem hy,image_eq_zero_of_notMem_tsupport h',mul_zero,mul_zero]
  · rw [indicator_of_notMem hy,mul_zero]

private def off (A : SmoothAtlas n) (I : Idx A) : Set (Pair n) :=
  {z | z ∈ box A I ∧ (base A I z).1 ≠ (base A I z).2}

private theorem off_open (A : SmoothAtlas n) (I : Idx A) : IsOpen (off A I) :=
  (unchartContinuous A I.1 I.2).isOpen_inter_preimage (box A I).isOpen
    isClosed_diagonal.isOpen_compl

private theorem cut_off (I : Idx A) (a b c d) (φ : Test A I) (hs : tsupport φ ⊆ off A I) :
    tsupport (cutMap B R ρ I a b c d φ) ⊆ KernelLimit.offDiag (patch A i) := by
  have hc := φ.hasCompactSupport.image_of_continuousOn
    ((unchartContinuous A I.1 I.2).mono φ.tsupport_subset)
  have hcl := meetClosed (A := A) (J := (i,i)) (isClosed_tsupport ρ) ρ.tsupport_subset hc.isClosed
  refine (closure_minimal ?_ hcl).trans ?_
  · intro z hz
    change cutMap _ _ _ _ _ _ _ _ _ z ≠ 0 at hz
    rw [cutMap_apply,transport,pull] at hz
    by_cases h : z ∈ dom A I (i,i)
    · rw [indicator_of_mem h] at hz
      exact ⟨subset_tsupport ρ (left_ne_zero_of_mul hz),_,subset_tsupport φ
        (right_ne_zero_of_mul (right_ne_zero_of_mul hz)),base_move h⟩
    · exact (hz (by rw [indicator_of_notMem h _,mul_zero])).elim
  · rintro z ⟨hz,w,hw,he⟩
    refine ⟨ρ.tsupport_subset hz,fun e => (hs hw).2 ?_⟩
    change base A I w = _ at he
    rw [he]
    exact congrArg (A.chart i).symm e

private def jac (A : SmoothAtlas n) (I J : Idx A) (x : Pair n) :=
  absJacobian (transition A I.1 J.1) x.1 * absJacobian (transition A I.2 J.2) x.2

private theorem jac_smooth_pair (A : SmoothAtlas n) (I J : Idx A) :
    ContDiffOn ℝ ∞ (jac A I J) (dom A I J) :=
  ((jac_smooth _ _ _).comp contDiffOn_fst (fun _ h => h.1)).mul
    ((jac_smooth _ _ _).comp contDiffOn_snd (fun _ h => h.2))

private theorem subst_pair (A : SmoothAtlas n) (I J : Idx A) (f : Pair n → ℂ) :
    (∫ y in dom A J I, f y ∂volume.prod volume) =
      ∫ x in dom A I J, jac A I J x • f (move A I J x) ∂volume.prod volume := by
  have he : move A I J '' dom A I J = dom A J I := by
    ext y
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact moved hx,fun hy => ⟨_,moved hy,back hy⟩⟩
  have hin : InjOn (move A I J) (dom A I J) :=
    fun x hx y hy h => (back hx).symm.trans ((congrArg _ h).trans (back hy))
  let D := fun x : Pair n => (fderiv ℝ (transition A I.1 J.1) x.1).prodMap
    (fderiv ℝ (transition A I.2 J.2) x.2)
  have hd : ∀ x ∈ dom A I J, HasFDerivWithinAt (move A I J) (D x) (dom A I J) x :=
    fun x hx => (HasFDerivAt.prodMap x ((chartChange A I.1 J.1).hasFDerivAt hx.1)
      ((chartChange A I.2 J.2).hasFDerivAt hx.2)).hasFDerivWithinAt
  rw [← he,integral_image_eq_integral_abs_det_fderiv_smul _ (op _ _ _).measurableSet hd hin f]
  apply setIntegral_congr_fun (op _ _ _).measurableSet
  intro x _
  have eq : |(D x).det| = jac A I J x := by
    change |LinearMap.det ((fderiv ℝ (transition A I.1 J.1) x.1).toLinearMap.prodMap
      (fderiv ℝ (transition A I.2 J.2) x.2).toLinearMap)| = _
    rw [LinearMap.det_prodMap,abs_mul]
    rfl
  dsimp only
  rw [eq]

private def transformed (I : Idx A) (a : Fin s) (b : Fin r) (c : Fin s) (d : Fin r) (f : Pair n → ℂ) : Pair n → ℂ :=
  (dom A (i,i) I).indicator fun x =>
    let y := move A (i,i) I x
    jac A (i,i) I x • (f y * (ρ y * wt B R I (i,i) a b c d y))

private theorem transformed_pair (I : Idx A) (a b c d) (f : Pair n → ℂ) (φ : Test A I) :
    kernelPairing f (cutMap B R ρ I a b c d φ) =
      ∫ x, transformed B R ρ I a b c d f x * φ x ∂(euclideanVolume n).prod (euclideanVolume n) := by
  unfold kernelPairing euclideanVolume
  have h0 (y) (hy : y ∉ dom A I (i,i)) : f y * cutMap B R ρ I a b c d φ y = 0 := by
    rw [cutMap_apply,transport,pull,indicator_of_notMem hy,mul_zero,mul_zero]
  have h1 (x) (hx : x ∉ dom A (i,i) I) : transformed B R ρ I a b c d f x * φ x = 0 := by
    rw [transformed,indicator_of_notMem hx,zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0,subst_pair,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero h1]
  apply setIntegral_congr_fun (op _ _ _).measurableSet
  intro x hx
  dsimp only
  rw [transformed,indicator_of_mem hx,cutMap_apply,transport,pull,indicator_of_mem (moved hx),back hx]
  simp only [Complex.real_smul]
  ring

private theorem transformed_smooth (I : Idx A) (a b c d) {f : Pair n → ℂ}
    (hf : ContDiffOn ℝ ∞ f (KernelLimit.offDiag (patch A i))) :
    ContDiffOn ℝ ∞ (transformed B R ρ I a b c d f) (off A I) := by
  intro x hx
  by_cases h : x ∈ dom A (i,i) I
  · have nh := (op _ _ _).mem_nhds h
    have hy : move A (i,i) I x ∈ KernelLimit.offDiag (patch A i) := by
      refine ⟨incl A I (i,i) (moved h),fun e => hx.2 ?_⟩
      rw [← base_move h]
      exact congrArg (A.chart i).symm e
    have hm := (move_smooth A (i,i) I).contDiffAt nh
    have hf' := hf.contDiffAt ((KernelLimit.open_offDiag _).mem_nhds hy)
    have hw := (wt_smooth B R I (i,i) a b c d).contDiffAt ((op _ _ _).mem_nhds (moved h))
    have hd := ((jac_smooth_pair A (i,i) I).contDiffAt nh).smul
      ((hf'.mul (ρ.contDiff.contDiffAt.mul hw)).comp x hm)
    exact (hd.congr_of_eventuallyEq (eventually_of_mem nh fun _ h' =>
      indicator_of_mem h' _)).contDiffWithinAt
  · have hc := ρ.hasCompactSupport.image_of_continuousOn
      ((unchartContinuous A i i).mono ρ.tsupport_subset)
    have hn : base A I x ∉ base A (i,i) '' tsupport ρ := by
      rintro ⟨z,hz,e⟩
      exact h (dom_of_base hx.1 (ρ.tsupport_subset hz) e)
    have cn := (unchartContinuous A I.1 I.2).continuousAt ((box A I).isOpen.mem_nhds hx.1)
    apply ContDiffAt.contDiffWithinAt
    refine (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [cn.eventually (hc.isClosed.isOpen_compl.eventually_mem hn)] with y hy
    by_cases h' : y ∈ dom A (i,i) I
    · have hz : move A (i,i) I y ∉ tsupport ρ := fun he => hy ⟨_,he,base_move h'⟩
      simp [transformed,h',image_eq_zero_of_notMem_tsupport hz]
    · exact indicator_of_notMem h' _

private theorem smoothExtension (hl : EntrywiseKernel SmoothOffDiagonal L) :
    BundleSmoothOffDiagonal (extendKernel B R ρ L) := by
  intro l j a b
  let I : Idx A := (l,j)
  choose f hf he using fun c d => hl c d
  let g := fun c d => transformed B R ρ I a b c d (f c d)
  have hg (c d) : ContDiffOn ℝ ∞ (g c d) (off A I) :=
    transformed_smooth B R ρ I a b c d (hf c d)
  refine ⟨fun z => ∑ c, ∑ d, g c d z,
    ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => hg c d,?_⟩
  intro φ hs
  change entry B R ρ L I a b φ = _
  rw [entry_apply]
  have hInt (c d) := testInt (off_open A I) (hg c d).continuousOn φ hs
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hInt c d))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun d _ => hInt c d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [he c d _ (cut_off B R ρ I a b c d φ hs)]
  exact transformed_pair B R ρ I a b c d _ φ

theorem chartExtension : ChartExtension := by
  intro n s r A B R i T hc ht L hL hs
  have hct := hc.image_of_continuousOn ((A.chart i).continuousOn.mono ht)
  have sub : A.chart i '' T ⊆ patch A i := by
    rintro _ ⟨x,hx,rfl⟩
    exact (A.chart i).map_source (ht hx)
  obtain ⟨χ,hχ⟩ := ProperAction.compact_cutoff (U := patch A i) hct sub
  let ρ : KernelTest (patch A i) := productTest χ χ
  have hρ (c d z) (hz : z ∈ kernelSupport (L c d)) : ∀ᶠ w in 𝓝 z, ρ w = 1 := by
    have h := hs c d hz
    have h1 := hχ _ (show z.1 ∈ A.chart i '' T from ⟨_,h.1,(A.chart i).right_inv hz.1.1⟩)
    have h2 := hχ _ (show z.2 ∈ A.chart i '' T from ⟨_,h.2,(A.chart i).right_inv hz.1.2⟩)
    filter_upwards [continuousAt_fst.eventually h1,continuousAt_snd.eventually h2] with w hw hv
    change χ w.1 * χ w.2 = 1
    rw [hw,hv,one_mul]
  exact ⟨extendKernel B R ρ L,recover B R ρ L hρ,smoothExtension B R ρ L hL,
    fun l j => base_support B R ρ L hs (l,j)⟩
end Extension

theorem quantize_conditional : Expected.quantize :=
  quantize_of_extension Change.framePrincipal Change.conjugation Extension.chartExtension

end JointExpansions.AN19.BundleCalculus

namespace JointExpansions.AN19.BundleCalculus
open Extension
namespace FormalAdjoint
variable {n r s : ℕ} {A : SmoothAtlas n} {B : FrameBundle A r} {R : FrameBundle A s}
variable (G : HermitianMetric B) (H : HermitianMetric R) (μ : PositiveDensity A)

def weight (i : A.Index) (x : E n) := (μ.weight i x : ℂ) • G.gram i x

lemma regular (i : A.Index) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun x => weight G μ i x a b) (patch A i : Set _) :=
  (Complex.ofRealCLM.contDiff.comp_contDiffOn (μ.smooth i)).mul (G.smooth i a b)

lemma nonsing (i : A.Index) (x : E n) (hx : x ∈ patch A i) :
    (weight G μ i x).det ≠ 0 := by
  have hn : (G.gram i x).det ≠ 0 := by
    intro he
    obtain ⟨v,hv,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
    have := G.positive i x hx v hv
    simp [fiberPair,h] at this
  rw [weight, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (μ.positive i x hx).ne')) hn

lemma invRegular (i : A.Index) (a b : Fin r) :
    ContDiffOn ℝ ∞ (fun x => (weight G μ i x)⁻¹ a b) (patch A i : Set _) :=
  Coordinate.inverse_smooth (regular G μ i) (nonsing G μ i) a b

lemma herm (i : A.Index) (x : E n) (hx : x ∈ patch A i) (a b : Fin r) :
    conj (weight G μ i x a b) = weight G μ i x b a := by
  simp [weight,G.hermitian i x hx b a]

lemma glue (i j : A.Index) (x : E n) (hx : x ∈ overlap A i j) :
    weight G μ j x = (absJacobian (transition A i j) x : ℂ) •
      ((B.S i j x).conjTranspose * (weight G μ i (transition A i j x) * B.S i j x)) := by
  ext a b : 1
  have h := G.glue i j x hx (Pi.single b 1) (Pi.single a 1)
  simp [fiberPair,Pi.single_apply,ite_mul,Matrix.col] at h
  simp only [weight, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,smul_eq_mul,
    μ.glue i j x hx,Complex.ofReal_mul,h,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.mulVec,dotProduct,Matrix.transpose_apply,starRingEnd_apply]
  ring

lemma dual (i : A.Index) (u : Tests A i r) : ∃ v, DualTest G μ i u v := by
  let f := fun b x => conj ((weight G μ i x).mulVec (fun a => u a x) b)
  let T := ⋃ a, tsupport (u a)
  have hc : IsCompact T := isCompact_iUnion (fun a => (u a).hasCompactSupport)
  have ht : T ⊆ patch A i := iUnion_subset fun a => (u a).tsupport_subset
  have hs (b) : tsupport (f b) ⊆ T := by
    apply closure_minimal _ hc.isClosed
    intro x hx
    by_contra hn
    have hz (a) : u a x = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hn (mem_iUnion.mpr ⟨a,h⟩))
    exact hx (by simp [f,hz,Matrix.mulVec,dotProduct])
  have hd (b) : ContDiff ℝ ∞ (f b) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ patch A i
    · have h : ContDiffOn ℝ ∞ (f b) (patch A i : Set _) := by
        apply Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
        exact ContDiffOn.sum (s := Finset.univ) fun a _ => (regular G μ i b a).mul (u a).contDiff.contDiffOn
      exact h.contDiffAt ((patch A i).isOpen.mem_nhds hx)
    · exact contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (ht (hs b h))))
  refine ⟨fun b => ⟨f b,hd b,hc.of_isClosed_subset (isClosed_tsupport _) (hs b),
    (hs b).trans ht⟩,?_⟩
  intro x hx b
  change f b x = _
  simp [f,weight,Matrix.smul_mulVec]

lemma dual_apply (i : A.Index) (u v : Tests A i r) (h : DualTest G μ i u v)
    (x : E n) (hx : x ∈ patch A i) (a) :
    conj (v a x) = (weight G μ i x).mulVec (fun b => u b x) a := by
  simp [h x hx a,weight,Matrix.smul_mulVec]

lemma contract (i : A.Index) (u v : Tests A i r) (h : DualTest G μ i u v)
    (x : E n) (hx : x ∈ patch A i) (d) :
    ∑ a, conj ((weight G μ i x)⁻¹ a d * v a x) = u d x := by
  have hh : (weight G μ i x).conjTranspose = weight G μ i x :=
    Matrix.ext fun a b => herm G μ i x hx b a
  have he (a) : conj ((weight G μ i x)⁻¹ a d) = (weight G μ i x)⁻¹ d a := by
    change ((weight G μ i x)⁻¹).conjTranspose d a = _
    rw [Matrix.conjTranspose_nonsing_inv,hh]
  simp only [map_mul,he,dual_apply G μ i u v h x hx]
  change ((weight G μ i x)⁻¹).mulVec ((weight G μ i x).mulVec (fun b => u b x)) d = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (nonsing G μ i x hx)),Matrix.one_mulVec]

lemma pair (i : A.Index) (u v : Tests A i r) (h : DualTest G μ i u v)
    (x : E n) (hx : x ∈ patch A i) (c) :
    ∑ b, conj (weight G μ i x c b * u b x) = v c x := by
  rw [← map_sum]
  change conj ((weight G μ i x).mulVec (fun b => u b x) c) = _
  rw [← dual_apply G μ i u v h x hx,starRingEnd_self_apply]

def coeff (i j : A.Index) (a : Fin r) (b : Fin s) (c : Fin s) (d : Fin r)
    (z : Pair n) := (weight G μ i z.2)⁻¹ a d * weight H μ j z.1 c b

lemma swapMap (i j : A.Index) (a : Fin r) (b : Fin s) (c : Fin s) (d : Fin r) :
    ∃ L : Test A (i,j) →L[ℂ] Test A (j,i), ∀ φ z,
      L φ z = coeff G H μ i j a b c d z * φ z.swap := by
  have hg : ContDiffOn ℝ ∞ (coeff G H μ i j a b c d) (box A (j,i) : Set _) :=
    ((invRegular G μ i a d).comp contDiffOn_snd (fun _ h => h.2)).mul
      ((regular H μ j c b).comp contDiffOn_fst (fun _ h => h.1))
  have hs (S : Compacts (Pair n)) (hS : (S : Set (Pair n)) ⊆ box A (i,j)) :
      ∃ D : Compacts (Pair n), (D : Set (Pair n)) ⊆ box A (j,i) ∧ ∀ φ : Fixed S,
      tsupport (Extension.pull (box A (j,i)) (coeff G H μ i j a b c d) Prod.swap φ) ⊆ D := by
    refine ⟨⟨_,S.isCompact.image continuous_swap⟩,?_,?_⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨(hS hz).2,(hS hz).1⟩
    intro φ
    apply closure_minimal _ (S.isCompact.image continuous_swap).isClosed
    intro z hz
    refine ⟨z.swap,φ.support_subset ?_,rfl⟩
    intro he
    exact hz (by simp [Extension.pull, indicator, he])
  obtain ⟨L,hL⟩ := Extension.pullMap (V := box A (i,j)) (box A (j,i)).isOpen
    (Subset.refl _) hg (contDiff_snd.prodMk contDiff_fst).contDiffOn hs
  refine ⟨L,fun φ z => ?_⟩
  rw [hL]
  by_cases hz : z ∈ box A (j,i)
  · exact indicator_of_mem hz _
  · have h : φ z.swap = 0 := image_eq_zero_of_notMem_tsupport
      (fun he => hz ⟨(φ.tsupport_subset he).2,(φ.tsupport_subset he).1⟩)
    rw [Extension.pull,indicator_of_notMem hz,h,mul_zero]

def bar {I : Idx A} : Test A I →L[ℝ] Test A I :=
  TestFunction.postcompCLM Complex.conjCLE.toContinuousLinearMap

def conjugate {I : Idx A} (k : Test A I →L[ℂ] ℂ) : Test A I →L[ℂ] ℂ where
  toFun φ := conj (k (bar φ))
  map_add' φ ψ := by rw [map_add,map_add,map_add]
  map_smul' c φ := by
    have he : bar (c • φ) = conj c • bar φ := by
      ext z
      exact map_mul (starRingEnd ℂ) c (φ z)
    simp [he]
  cont := Complex.continuous_conj.comp (k.continuous.comp bar.continuous)

def flip (i j : A.Index) (a : Fin r) (b : Fin s) (c : Fin s) (d : Fin r)
    (φ : Test A (i,j)) : Test A (j,i) :=
  bar ((swapMap G H μ i j a b c d).choose φ)

lemma flip_apply (i j : A.Index) (a : Fin r) (b : Fin s) (c : Fin s) (d : Fin r)
    (φ : Test A (i,j)) (z : Pair n) :
    flip G H μ i j a b c d φ z = conj (coeff G H μ i j a b c d z * φ z.swap) :=
  congrArg (starRingEnd ℂ) ((swapMap G H μ i j a b c d).choose_spec φ z)

def entry (K : BundleKernel B R) (i j : A.Index) (a : Fin r) (b : Fin s) :
    Test A (i,j) →L[ℂ] ℂ :=
  ∑ c, ∑ d, (conjugate (K.val j i c d)).comp (swapMap G H μ i j a b c d).choose

lemma entry_apply (K : BundleKernel B R) (i j : A.Index) (a : Fin r) (b : Fin s)
    (φ : RectangleTest (patch A i) (patch A j)) : entry G H μ K i j a b φ =
      ∑ c, ∑ d, conj (K.val j i c d (flip G H μ i j a b c d φ)) := by
  simp only [entry,sum_apply]
  rfl

lemma flip_sum (i j : A.Index) (u u' : Tests A j r) (v v' : Tests A i s)
    (hu : DualTest G μ j u u') (hv : DualTest H μ i v v') (c d) :
    productTest (v' c) (u d) = ∑ a, ∑ b,
      flip G H μ j i a b c d (productTest (u' a) (v b)) := by
  ext z
  by_cases hz : z ∈ box A (i,j)
  · change v' c z.1 * u d z.2 =
      (FunLike.coeAddMonoidHom (Test A (i,j)) (Pair n) ℂ (∑ a, ∑ b,
        flip G H μ j i a b c d (productTest (u' a) (v b)))) z
    simp only [map_sum,Finset.sum_apply,FunLike.coeAddMonoidHom_apply,flip_apply,coeff]
    rw [← contract G μ j u u' hu z.2 hz.2 d, ← pair H μ i v v' hv z.1 hz.1 c,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b _
    change _ = conj (_ * (u' a z.2 * v b z.1))
    simp only [map_mul]
    ring
  · have zero (φ : Test A (i,j)) : φ z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hz (φ.tsupport_subset h))
    exact (zero _).trans (zero _).symm

lemma pairing (K : BundleKernel B R) (L : BundleKernel R B)
    (he : ∀ i j a b, L.val i j a b = entry G H μ K i j a b) :
    IsAdjoint G H μ K L := by
  intro i j u v
  obtain ⟨u',hu⟩ := dual G μ j u
  obtain ⟨v',hv⟩ := dual H μ i v
  refine ⟨u',v',hu,hv,?_⟩
  have hh (a b) : L.val j i a b (productTest (u' a) (v b)) =
      ∑ c, ∑ d, conj (K.val i j c d (flip G H μ j i a b c d (productTest (u' a) (v b)))) := by
    rw [he]; exact entry_apply G H μ K j i a b _
  simp only [bundleKernelAction,hh,flip_sum G H μ i j u u' v v' hu hv,
    map_sum,starRingEnd_self_apply]
  let f := fun (p : Fin s × Fin r) (q : Fin r × Fin s) =>
    K.val i j p.1 p.2 (flip G H μ j i q.1 q.2 p.1 p.2 (productTest (u' q.1) (v q.2)))
  simpa only [Fintype.sum_prod_type,f] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := f))

lemma output (i j : A.Index) (x : E n) (hx : x ∈ overlap A i j) :
    weight G μ j x * B.S j i (transition A i j x) =
      (absJacobian (transition A i j) x : ℂ) •
        ((B.S i j x).conjTranspose * weight G μ i (transition A i j x)) := by
  have hs := mul_eq_one_comm.mp (frameInv B i j x hx)
  rw [glue G μ i j x hx, Matrix.smul_mul,Matrix.mul_assoc,Matrix.mul_assoc,hs,Matrix.mul_one]

lemma input (i j : A.Index) (x : E n) (hx : x ∈ overlap A i j) :
    (weight G μ i (transition A i j x))⁻¹ * (B.S j i (transition A i j x)).conjTranspose =
      (absJacobian (transition A i j) x : ℂ) • (B.S i j x * (weight G μ j x)⁻¹) := by
  have hs := congrArg Matrix.conjTranspose (mul_eq_one_comm.mp (frameInv B i j x hx))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at hs
  have hi := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    (nonsing G μ i _ (trans_maps A i j hx).1))
  have hj := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (nonsing G μ j x hx.1))
  calc
    _ = _ * (weight G μ j x * (weight G μ j x)⁻¹) := by rw [hj, Matrix.mul_one]
    _ = _ := by
      nth_rw 1 [glue G μ i j x hx]
      rw [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc
        _ (Matrix.conjTranspose _) (Matrix.conjTranspose _), hs, Matrix.mul_one,
        ← Matrix.mul_assoc,hi,Matrix.one_mul]

lemma flip_support (i j : A.Index) (a b c d) (φ : Test A (i,j)) :
    tsupport (flip G H μ i j a b c d φ) ⊆ Prod.swap ⁻¹' tsupport φ := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage continuous_swap)
  intro z hz
  by_contra hn
  have he : φ z.swap = 0 := image_eq_zero_of_notMem_tsupport hn
  exact hz (by rw [flip_apply,he,mul_zero,map_zero])

lemma factors (i j k l : A.Index) (a : Fin r) (b p : Fin s) (q : Fin r)
    (z : Pair n) (hx : z.1 ∈ overlap A j l) (hy : z.2 ∈ overlap A i k) (w : ℂ) :
    ∑ c, ∑ d, R.S j l z.1 c p * B.S k i (transition A i k z.2) q d *
      conj (coeff G H μ i j a b c d (move A (j,i) (l,k) z) * w) *
      (absJacobian (transition A j l) z.1 : ℂ) =
    ∑ e, ∑ f, conj (coeff G H μ k l e f p q z *
      (B.S i k z.2 a e * R.S l j (transition A j l z.1) f b * w *
        (absJacobian (transition A i k) z.2 : ℂ))) := by
  have eq := congrArg₂ (fun (M : Matrix (Fin s) (Fin s) ℂ) (N : Matrix (Fin r) (Fin r) ℂ) =>
    conj (M p b * N a q * w)) (output H μ j l z.1 hx).symm (input G μ i k z.2 hy)
  refine Eq.trans ?_ (eq.trans ?_)
  · simp only [coeff,move,Prod.map_fst,Prod.map_snd,Matrix.smul_apply,smul_eq_mul,
      Matrix.mul_apply,Matrix.conjTranspose_apply,← starRingEnd_apply,map_mul,map_sum,
      starRingEnd_self_apply,Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring
  ·
    simp only [coeff,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,map_mul,map_sum,
      Complex.conj_ofReal,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring

def kernel (K : BundleKernel B R) : BundleKernel R B where
  val := entry G H μ K
  glue := by
    intro i j k l a b φ hφ
    choose ψ he using fun e f => Extension.transport_test R B
      (I := (i,j)) (J := (k,l)) a b e f φ hφ
    have hh (e f) : ⇑(ψ e f) = (overlap A i k ×ˢ overlap A j l).indicator (fun z =>
        B.S i k z.1 a e * R.S l j (transition A j l z.2) f b *
        φ (transition A i k z.1, transition A j l z.2) *
        (absJacobian (transition A i k) z.1 : ℂ)) := by
      rw [he,Extension.transport,Extension.pull]
      apply indicator_congr
      intro z hz
      simp only [Extension.wt,move]
      rw [mul_right_comm]
      rfl
    refine ⟨ψ,hh,?_⟩
    have hs (c d) : tsupport (flip G H μ i j a b c d φ) ⊆
        overlap A l j ×ˢ overlap A k i := by
      intro z hz
      have h := hφ (flip_support G H μ i j a b c d φ hz)
      exact ⟨h.2,h.1⟩
    choose χ hχ hk using fun c d => K.glue j i l k c d _ (hs c d)
    have eq (p q) : (∑ c, ∑ d, χ c d p q) =
        ∑ e, ∑ f, flip G H μ k l e f p q (ψ e f) := by
      apply TestFunction.ext
      intro z
      let E := FunLike.coeAddMonoidHom (Test A (l,k)) (Pair n) ℂ
      change E _ z = E _ z
      simp only [map_sum,Finset.sum_apply,E,FunLike.coeAddMonoidHom_apply,hχ,flip_apply,hh]
      by_cases hz : z ∈ overlap A j l ×ˢ overlap A i k
      · have ht : z.swap ∈ overlap A i k ×ˢ overlap A j l := ⟨hz.2,hz.1⟩
        simp only [indicator_of_mem hz,indicator_of_mem ht]
        refine Eq.trans ?_ (factors G H μ i j k l a b p q z hz.1 hz.2 (φ (transition A i k z.2, transition A j l z.1)))
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        erw [flip_apply]
        rfl
      · have ht : z.swap ∉ overlap A i k ×ˢ overlap A j l := fun h => hz ⟨h.2,h.1⟩
        simp only [indicator_of_notMem hz,indicator_of_notMem ht,mul_zero,map_zero,Finset.sum_const_zero]
    have reorder (T : Fin s → Fin r → Fin s → Fin r → Test A (l,k)) :
        (∑ c, ∑ d, ∑ p, ∑ q, conj (K.val l k p q (T c d p q))) =
        ∑ p, ∑ q, conj (K.val l k p q (∑ c, ∑ d, T c d p q)) := by
      let f := fun (x y : Fin s × Fin r) => conj (K.val l k y.1 y.2 (T x.1 x.2 y.1 y.2))
      simpa only [map_sum,Fintype.sum_prod_type,f] using
        (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := f))
    change entry G H μ K i j a b φ = ∑ e, ∑ f, entry G H μ K k l e f (ψ e f)
    simp only [entry_apply,hk,map_sum]
    rw [reorder χ]
    simp only [eq,map_sum]
    let f := fun (x : Fin s × Fin r) (y : Fin r × Fin s) =>
      conj (K.val l k x.1 x.2 (flip G H μ k l y.1 y.2 x.1 x.2 (ψ y.1 y.2)))
    simpa only [Fintype.sum_prod_type,f] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := f))

theorem kernel_adjoint (K : BundleKernel B R) : IsAdjoint G H μ K (kernel G H μ K) :=
  pairing G H μ K _ fun _ _ _ _ => rfl

lemma support (K : BundleKernel B R) :
    bundleKernelSupport (kernel G H μ K) ⊆ Prod.swap ⁻¹' bundleKernelSupport K := by
  intro z hz
  rintro ⟨i,j,W,hi,hj,ho,hw,hs,h⟩
  refine hz ⟨j,i,Prod.swap ⁻¹' W,hj,hi,ho.preimage continuous_swap,hw,?_,?_⟩
  · exact fun t ht => ⟨(hs ht).2,(hs ht).1⟩
  intro a b φ hφ
  change entry G H μ K j i a b φ = _
  rw [entry_apply]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  rw [h,map_zero]
  exact fun t ht => hφ (flip_support G H μ j i a b c d φ ht)

theorem proper (K : BundleKernel B R) (h : BundleProperlySupported K) :
    BundleProperlySupported (kernel G H μ K) := by
  constructor
  · intro C hc
    refine ((h.2 C hc).image continuous_swap).of_isClosed_subset
      ((supportClosed _).inter (hc.isClosed.preimage continuous_fst)) ?_
    exact fun z hz => ⟨z.swap,⟨support G H μ K hz.1,hz.2⟩,rfl⟩
  · intro C hc
    refine ((h.1 C hc).image continuous_swap).of_isClosed_subset
      ((supportClosed _).inter (hc.isClosed.preimage continuous_snd)) ?_
    exact fun z hz => ⟨z.swap,⟨support G H μ K hz.1,hz.2⟩,rfl⟩

theorem smooth (K : BundleKernel B R) (h : BundleSmoothOffDiagonal K) :
    BundleSmoothOffDiagonal (kernel G H μ K) := by
  intro i j a b
  choose f hf he using fun c d => h j i c d
  let g := fun c d (z : Pair n) => conj (f c d z.swap) * coeff G H μ i j a b c d z.swap
  have hg (c d) : ContDiffOn ℝ ∞ (g c d) (Extension.off A (i,j)) := by
    have sw : ContDiffOn ℝ ∞ (@Prod.swap (E n) (E n)) (Extension.off A (i,j)) :=
      (contDiff_snd.prodMk contDiff_fst).contDiffOn
    exact (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn
      ((hf c d).comp sw (fun _ hz => ⟨⟨hz.1.2,hz.1.1⟩,Ne.symm hz.2⟩))).mul
      (((invRegular G μ i a d).comp contDiffOn_fst (fun _ h => h.1.1)).mul
        ((regular H μ j c b).comp contDiffOn_snd (fun _ h => h.1.2)))
  refine ⟨fun z => ∑ c, ∑ d, g c d z,
    ContDiffOn.sum fun c _ => ContDiffOn.sum fun d _ => hg c d,?_⟩
  intro φ hs
  change entry G H μ K i j a b φ = _
  rw [entry_apply]
  have hInt (c d) := testInt (Extension.off_open A (i,j)) (hg c d).continuousOn φ hs
  simp only [Finset.sum_mul]
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => hInt c d))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun d _ => hInt c d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  have ht : tsupport (flip G H μ i j a b c d φ) ⊆ Extension.off A (j,i) := by
    intro z hz
    have hp := hs (flip_support G H μ i j a b c d φ hz)
    exact ⟨⟨hp.1.2,hp.1.1⟩,Ne.symm hp.2⟩
  let : SFinite (euclideanVolume n) := inferInstanceAs (SFinite (volume : Measure (E n)))
  rw [he c d _ ht,← integral_conj,← integral_prod_swap]
  apply integral_congr_ae
  filter_upwards with z
  dsimp only [g]
  erw [flip_apply]
  simp only [map_mul,starRingEnd_self_apply,Prod.swap_swap,mul_assoc]

lemma frame (i : A.Index) : Change.Frames (patch A i) (weight G μ i) :=
  ⟨regular G μ i,nonsing G μ i⟩

lemma weighted (i : A.Index) (x : E n) (hx : x ∈ patch A i) (M : Matrix (Fin r) (Fin s) ℂ) :
    (weight G μ i x)⁻¹ * M * weight H μ i x = (G.gram i x)⁻¹ * M * H.gram i x := by
  have hn : (G.gram i x).det ≠ 0 := by
    intro he
    apply nonsing G μ i x hx
    rw [weight,Matrix.det_smul,he,mul_zero]
  have h : (μ.weight i x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (μ.positive i x hx).ne'
  let := invertibleOfNonzero h
  rw [weight,weight,Matrix.inv_smul _ _ (isUnit_iff_ne_zero.mpr hn),Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_smul,invOf_eq_inv,inv_smul_smul₀ h]

lemma transfer (K : BundleKernel B R) (i : A.Index) (D : MatrixKernel (patch A i) r s)
    (h : ∀ a b, Adjoint.StarKernel (fun _ => 1) (diagonalKernel K i b a) (D a b)) :
    Change.Conjugate false (P102.U4.SmoothChart.refl (patch A i))
      (weight G μ i) (weight H μ i) D (diagonalKernel (kernel G H μ K) i) := by
  intro a b φ
  let f (c d) := (swapMap G H μ i i a b d c).choose φ
  let ψ : Fin r → Fin s → KernelTest (patch A i) := fun c d =>
    ⟨fun z => f c d z.swap,(f c d).contDiff.comp (contDiff_snd.prodMk contDiff_fst),
      (f c d).hasCompactSupport.comp_homeomorph (Homeomorph.prodComm _ _),by
        intro z hz
        have ht : z.swap ∈ tsupport (f c d) :=
          tsupport_comp_subset_preimage (f c d) continuous_swap hz
        exact ⟨((f c d).tsupport_subset ht).2,((f c d).tsupport_subset ht).1⟩⟩
  refine ⟨ψ,?_,?_⟩
  · intro c d
    funext z
    by_cases hz : z ∈ kernelDomain (patch A i)
    · rw [indicator_of_mem hz]
      change f c d z.swap = _
      dsimp only [f]
      erw [(swapMap G H μ i i a b d c).choose_spec]
      simp only [P102.U4.SmoothChart.inverseJacobian_refl, Bool.false_eq_true,ite_false,
        Complex.ofReal_one,mul_one,coeff]
      rfl
    · rw [indicator_of_notMem hz]
      exact image_eq_zero_of_notMem_tsupport (fun he => hz ((ψ c d).tsupport_subset he))
  · change entry G H μ K i i a b φ = _
    erw [entry_apply,Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨χ,hχ,he⟩ := h c d (ψ c d)
    have eq : χ = flip G H μ i i a b d c φ := by
      ext z
      by_cases hz : z ∈ kernelDomain (patch A i)
      · rw [hχ z hz]
        simp only [Complex.ofReal_one,div_one,one_mul]
        rfl
      · have zero (u : KernelTest (patch A i)) : u z = 0 :=
          image_eq_zero_of_notMem_tsupport (fun h => hz (u.tsupport_subset h))
        exact (zero _).trans (zero _).symm
    rw [he,eq]
    rfl

lemma refl_dual (i : A.Index) (x : E n) :
    Coordinate.dualInv (fderiv ℝ (P102.U4.SmoothChart.refl (patch A i)).toFun x) =
      ContinuousLinearMap.id ℝ (E n) := by
  change Coordinate.dualInv (fderiv ℝ (id : E n → E n) x) = _
  rw [fderiv_id]
  unfold Coordinate.dualInv
  rw [ContinuousLinearMap.adjoint_id]
  apply ContinuousLinearMap.inverse_eq <;> rfl

lemma transferPrincipal (law : Change.Expected.framePrincipal) (K : BundleKernel B R)
    {m : ℝ} (i : A.Index) (D : MatrixKernel (patch A i) r s)
    (h : ∀ a b, Adjoint.StarKernel (fun _ => 1) (diagonalKernel K i b a) (D a b))
    (hc : EntrywiseKernel (IsClassicalPsi m) D)
    (x : E n) (hx : x ∈ patch A i) (ξ : E n) (hξ : ξ ≠ 0)
    (a : Composition.MatrixSym n s r)
    (hp : ∀ u v, Change.PrincipalAt (D u v) m x ξ (conj (a (x,ξ) v u))) (u v c) :
    Change.PrincipalAt (diagonalKernel (kernel G H μ K) i u v) m x ξ c ↔
      c = star G H i a (x,ξ) u v := by
  obtain ⟨M,hM⟩ := law _ (frame G μ i) (frame H μ i) false m D _ hc
    (transfer G H μ K i D h) x hx ξ hξ
  have eq : (a (x,ξ)).conjTranspose = M := by
    ext b d
    apply ((hM b d).1 _).mp
    rw [refl_dual]
    exact hp b d
  rw [(hM u v).2,← eq,weighted G H μ i x hx]
  rfl

lemma classical (law : Change.Expected.framePrincipal) (change : Change.Expected.conjugation)
    (scalar : BundleAdjointLocal.Expected.scalarClassical) {K : BundleKernel B R} {m : ℝ} (h : IsClassicalBundlePsi m K) :
    IsClassicalBundlePsi m (kernel G H μ K) ∧
      ∀ a, Principal m K a → Principal m (kernel G H μ K) (fun i => star G H i (a i)) := by
  choose D hd hc hp using fun i b a => scalar (h.2 i a b)
  have hL : IsClassicalBundlePsi m (kernel G H μ K) := by
    refine ⟨smooth G H μ K h.1,fun i => ?_⟩
    exact (change _ (frame G μ i) (frame H μ i) false m (D i)
      (fun b a => (hc i b a).1)).2 _ (transfer G H μ K i (D i) (hd i)) |>.2.2.1 (hc i)
  refine ⟨hL,fun a ha => ?_⟩
  apply principalOfValues law hL
  intro i x hx ξ hξ u v c
  exact transferPrincipal G H μ law K i (D i) (hd i) (hc i) x hx ξ hξ (a i)
    (fun b d => hp i b d x hx ξ hξ _ ((ha.2 i x hx ξ hξ d b _).mpr rfl)) u v c

lemma psi (change : Change.Expected.conjugation)
    (scalar : BundleAdjointLocal.Expected.scalarPsi)
    {K : BundleKernel B R} {m : ℝ} (h : IsBundlePsi m K) : IsBundlePsi m (kernel G H μ K) := by
  refine ⟨smooth G H μ K h.1,fun i => ?_⟩
  choose D hd hc using fun b a => scalar (h.2 i a b)
  exact (change _ (frame G μ i) (frame H μ i) false m D hc).2 _
    (transfer G H μ K i D hd) |>.1

end FormalAdjoint


/-- Use the same cutoffs for the product construction and the local symbol laws.
The latter apply to every kernel satisfying the test action identity. -/
theorem composition_conditional
    (existsProper : BundleProductKernel.Expected.existsProper)
    (laws : BundleProductSymbols.Expected.laws) : Expected.composition := by
  intro n p q r A D B R m l K L hK hL
  obtain ⟨C⟩ := cutoffs_conditional A
  obtain ⟨existsM, support⟩ := existsProper C hK hL
  refine ⟨existsM, ?_⟩
  intro M hM
  have hs := support M hM
  obtain ⟨hψ, leading, classical⟩ := laws C hK hL M hM hs
  exact ⟨⟨hs, hψ⟩, leading, classical⟩

/-- The diagonal restriction of the global adjoint uses exactly the weighted
swapped tests of the local leading symbol formula, on the entire given open. -/
theorem adjoint_conditional
    (scalarClassical : BundleAdjointLocal.Expected.scalarClassical)
    (scalarPsi : BundleAdjointLocal.Expected.scalarPsi)
    (weightedLeading : BundleAdjointLocal.Expected.weightedLeading) : Expected.adjoint := by
  intro n p q A B R G H μ m K hK
  refine ⟨FormalAdjoint.kernel G H μ K, FormalAdjoint.kernel_adjoint G H μ K,
    ⟨FormalAdjoint.proper G H μ K hK.1,
      FormalAdjoint.psi G H μ Change.conjugation scalarPsi hK.2⟩, ?_,
    FormalAdjoint.classical G H μ Change.framePrincipal Change.conjugation scalarClassical⟩
  intro i V a hV ha
  refine weightedLeading G H μ i (K := diagonalKernel K i)
    (L := diagonalKernel (FormalAdjoint.kernel G H μ K) i) ?_ V a hV ha
  intro u v φ
  exact ⟨fun c d => FormalAdjoint.flip G H μ i i u v c d φ,
    fun c d z => FormalAdjoint.flip_apply G H μ i i u v c d φ z,
    FormalAdjoint.entry_apply G H μ K i i u v φ⟩

theorem ideal_conditional
    (existsProper : BundleProductKernel.Expected.existsProper)
    (laws : BundleProductSymbols.Expected.laws) : Expected.ideal :=
  ideal_of_composition (composition_conditional existsProper laws)

end JointExpansions.AN19.BundleCalculus

theorem _root_.«JointExpansions».«AN19».«BundleCalculus».«adjoint» : _root_.«JointExpansions».«AN19».«BundleCalculus».«Expected».«adjoint» :=
  @_root_.«JointExpansions».«AN19».«BundleCalculus».«adjoint_conditional» (@_root_.«JointExpansions».«AN19».«BundleAdjointLocal».«scalarClassical») (@_root_.«JointExpansions».«AN19».«BundleAdjointLocal».«scalarPsi») (@_root_.«JointExpansions».«AN19».«BundleAdjointLocal».«weightedLeading»)
theorem _root_.«JointExpansions».«AN19».«BundleCalculus».«composition» : _root_.«JointExpansions».«AN19».«BundleCalculus».«Expected».«composition» :=
  @_root_.«JointExpansions».«AN19».«BundleCalculus».«composition_conditional» (@_root_.«JointExpansions».«AN19».«BundleProductKernel».«existsProper») (@_root_.«JointExpansions».«AN19».«BundleProductSymbols».«laws»)
theorem _root_.«JointExpansions».«AN19».«BundleCalculus».«cutoffs» : _root_.«JointExpansions».«AN19».«BundleCalculus».«Expected».«cutoffs» :=
  @_root_.«JointExpansions».«AN19».«BundleCalculus».«cutoffs_conditional»
theorem _root_.«JointExpansions».«AN19».«BundleCalculus».«ideal» : _root_.«JointExpansions».«AN19».«BundleCalculus».«Expected».«ideal» :=
  @_root_.«JointExpansions».«AN19».«BundleCalculus».«ideal_conditional» (@_root_.«JointExpansions».«AN19».«BundleProductKernel».«existsProper») (@_root_.«JointExpansions».«AN19».«BundleProductSymbols».«laws»)
theorem _root_.«JointExpansions».«AN19».«BundleCalculus».«principal» : _root_.«JointExpansions».«AN19».«BundleCalculus».«Expected».«principal» :=
  @_root_.«JointExpansions».«AN19».«BundleCalculus».«principal_conditional»
theorem _root_.«JointExpansions».«AN19».«BundleCalculus».«quantize» : _root_.«JointExpansions».«AN19».«BundleCalculus».«Expected».«quantize» :=
  @_root_.«JointExpansions».«AN19».«BundleCalculus».«quantize_conditional»
theorem _root_.«JointExpansions».«AN19».«BundleCalculus».«smoothing» : _root_.«JointExpansions».«AN19».«BundleCalculus».«Expected».«smoothing» :=
  @_root_.«JointExpansions».«AN19».«BundleCalculus».«smoothing_conditional»
