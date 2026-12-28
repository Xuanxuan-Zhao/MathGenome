import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.DegreeData
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.D01_01
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN02.C04_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.RegularCount
import Mathlib.MeasureTheory.Function.Jacobian

noncomputable section
namespace FourVolumeAnalysis.AN17.Brouwer
open D04 MeasureTheory Set
open Forms (field smooth integral top pullback)
open scoped ContDiff
variable {n : ℕ}

private theorem coeff (G : E n → E n) (a : field n n) (x : E n) :
    top (Forms.pullback G a) x = top a (G x) * (fderiv ℝ G x).det := by
  have h := (AN02.SignedForms.topPullback G (top a) x).2 (standardBasis n)
  rw [Orientation.volumeForm_basis, mul_one] at h
  refine Eq.trans ?_ h
  change a (G x) (fun i => fderiv ℝ G x (standardBasis n i)) = _
  conv => lhs; rw [AN02.Forms.expansion (a (G x))]
  rfl

private theorem top_zero {a : field n n} {x : E n} (hx : x ∉ tsupport a) :
    top a x = 0 := by
  have hz : a x = 0 := image_eq_zero_of_notMem_tsupport hx
  simp [top, hz, AN02.Forms.coefficient]

private theorem top_int {a : field n n} (ha : smooth a) (hk : HasCompactSupport a) :
    Integrable (top a) volume := by
  have hc : Continuous (top a) := (continuous_eval_const (⇑(standardBasis n))).comp
    (show ContDiff ℝ ∞ a from ha).continuous
  apply hc.integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact hk (fun x hx =>
    Classical.byContradiction fun h => hx (top_zero h))

private theorem chartIntegral {G : E n → E n} {B : Set (E n)} (ho : IsOpen B)
    (hd : ∀ x ∈ B, HasFDerivAt G (fderiv ℝ G x) x) (hi : InjOn G B)
    (σ : ℝ) (hs : ∀ x ∈ B, Real.sign (fderiv ℝ G x).det = σ)
    {a : field n n} (ha : smooth a) (hk : HasCompactSupport a)
    (ht : tsupport a ⊆ G '' B) (hone : integral univ a = 1) :
    IntegrableOn (top (Forms.pullback G a)) B volume ∧
    integral B (Forms.pullback G a) = σ := by
  have hm := ho.measurableSet
  have hw : ∀ x ∈ B, HasFDerivWithinAt G (fderiv ℝ G x) B x :=
    fun x hx => (hd x hx).hasFDerivWithinAt
  have he : EqOn (fun x => σ * (|(fderiv ℝ G x).det| • top a (G x)))
      (top (Forms.pullback G a)) B := by
    intro x hx
    dsimp only
    rw [coeff, ← hs x hx, smul_eq_mul, ← mul_assoc, Orientation.sign_mul_abs, mul_comm]
  have h := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm hw hi
    (top a)).mp (top_int ha hk).integrableOn
  refine ⟨IntegrableOn.congr_fun (h.const_mul σ) he hm, ?_⟩
  have h1 : (∫ y, top a y) = 1 := by simpa [Forms.integral] using hone
  unfold Forms.integral
  rw [← setIntegral_congr_fun hm he, integral_const_mul,
    ← integral_image_eq_integral_abs_det_fderiv_smul volume hm hw hi (top a),
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => top_zero (mt (@ht y) hy)),
    h1, mul_one]

private theorem compactFiber {G : E n → E n} {U : Set (E n)} {z : E n}
    (hu : IsOpen U) (hb : Bornology.IsBounded U) (hc : ContinuousOn G (closure U))
    (hz : z ∉ G '' frontier U) : IsCompact {x ∈ U | G x = z} := by
  let := isCompact_iff_compactSpace.mp hb.isCompact_closure
  have h : IsClosed {x : closure U | G x = z} :=
    isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc) continuous_const
  convert h.isCompact.image (continuous_subtype_val (p := fun x => x ∈ closure U)) using 1
  ext x
  constructor
  · exact fun hx => ⟨⟨x, subset_closure hx.1⟩, hx.2, rfl⟩
  · rintro ⟨⟨y, hy⟩, he, rfl⟩
    refine ⟨?_, he⟩
    by_contra hn
    exact hz ⟨y, by rw [hu.frontier_eq]; exact ⟨hy, hn⟩, he⟩

private theorem neighborhoods {G : E n → E n} {U : Set (E n)}
    (hu : IsOpen U) (hg : ContDiffOn ℝ 1 G U) {x : E n} (hx : x ∈ U)
    (hi : Function.Bijective (fderiv ℝ G x)) :
    ∃ A : Set (E n), IsOpen A ∧ x ∈ A ∧ A ⊆ U ∧ InjOn G A ∧
      (∀ B ⊆ A, IsOpen B → IsOpen (G '' B)) ∧
      ∀ y ∈ A, Real.sign (fderiv ℝ G y).det = Real.sign (fderiv ℝ G x).det := by
  obtain ⟨e, rfl, hxe, hs, _, _, _, he, _⟩ :=
    AN02.banach_inverse_function U G x hu hx hg hi
  have sub : connectedComponentIn e.source x ⊆ e.source := connectedComponentIn_subset _ _
  refine ⟨_, e.open_source.connectedComponentIn, mem_connectedComponentIn hxe,
    sub.trans hs, e.injOn.mono sub, fun B hB ho =>
      e.isOpen_image_of_subset_source ho (hB.trans sub), ?_⟩
  exact (AN02.SignedForms.componentSign (U := e.source) (V := e.target) e
    ⟨rfl, rfl, hg.mono hs, he⟩ x hxe).2

private theorem separate (s : Finset (E n)) :
    ∃ D : E n → Set (E n), (∀ x, IsOpen (D x)) ∧ (∀ x, x ∈ D x) ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∀ t ∈ D x, t ∉ D y := by
  classical
  let D := fun x : E n => ⋂ y ∈ s.erase x, {t | dist t x < dist t y}
  refine ⟨D, fun x => isOpen_biInter_finset fun y _ =>
    isOpen_lt (by fun_prop) (by fun_prop), fun x => mem_iInter₂.mpr fun y hy => ?_, ?_⟩
  · change dist x x < dist x y
    rw [dist_self]
    exact dist_pos.mpr (Finset.mem_erase.mp hy).1.symm
  · intro x hx y hy hne t ht ht'
    exact lt_asymm (show dist t x < dist t y from
      mem_iInter₂.mp ht y (Finset.mem_erase.mpr ⟨hne.symm, hy⟩))
      (mem_iInter₂.mp ht' x (Finset.mem_erase.mpr ⟨hne, hx⟩))

theorem regularCount {n : ℕ} (G : E n → E n) (U V : Set (E n)) (z : E n)
    (hu : IsOpen U) (hb : Bornology.IsBounded U) (_hv : IsOpen V) (huv : closure U ⊆ V)
    (hg : ContDiffOn ℝ ∞ G V) (hz : z ∉ G '' frontier U)
    (hr : ∀ x ∈ U, G x = z → Function.Bijective (fderiv ℝ G x)) :
    ∃ h : {x ∈ U | G x = z}.Finite,
      ∃ W : Set (E n), IsOpen W ∧ z ∈ W ∧
        ∀ a : field n n, smooth a → HasCompactSupport a → tsupport a ⊆ W →
          Forms.integral univ a = 1 →
          choiceIntegral U G a = ∑ x ∈ h.toFinset, Real.sign (fderiv ℝ G x).det := by
  classical
  let S := {x ∈ U | G x = z}
  have hc := hg.continuousOn.mono huv
  have h1 : ContDiffOn ℝ 1 G U :=
    (hg.of_le (by simp)).mono (subset_closure.trans huv)
  have hd : ∀ x ∈ U, HasFDerivAt G (fderiv ℝ G x) x := fun x hx =>
    ((h1.contDiffAt (hu.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt
  choose! A ho ha hsub hi him hsign using
    fun x (hx : x ∈ S) => neighborhoods hu h1 hx.1 (hr x hx.1 hx.2)
  have hf : S.Finite := by
    apply (compactFiber hu hb hc hz).finite
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr fun x hx =>
      ⟨A x, ho x hx, ?_⟩
    ext y
    constructor
    · exact fun hy => hi x hx hy.1 (ha x hx) (hy.2.2.trans hx.2.symm)
    · rintro rfl
      exact ⟨ha _ hx, hx⟩
  let s := hf.toFinset
  have mem : ∀ x ∈ s, x ∈ S := fun _ hx => hf.mem_toFinset.mp hx
  obtain ⟨D, od, md, dd⟩ := separate s
  let B := fun x => connectedComponentIn (A x ∩ D x) x
  have bo : ∀ x ∈ s, IsOpen (B x) := fun x hx =>
    ((ho x (mem x hx)).inter (od x)).connectedComponentIn
  have bm : ∀ x ∈ s, x ∈ B x := fun x hx =>
    mem_connectedComponentIn ⟨ha x (mem x hx), md x⟩
  have bs (x) : B x ⊆ A x ∩ D x := connectedComponentIn_subset _ _
  have ba (x) : B x ⊆ A x := (bs x).trans inter_subset_left
  have bu : ∀ x ∈ s, B x ⊆ U := fun x hx => (ba x).trans (hsub x (mem x hx))
  let K := closure U \ ⋃ x ∈ s, B x
  have ck : IsCompact (G '' K) :=
    (hb.isCompact_closure.diff (isOpen_iUnion fun x => isOpen_iUnion (bo x))).image_of_continuousOn
      (hc.mono sdiff_subset)
  refine ⟨hf, (G '' K)ᶜ ∩ ⋂ x ∈ s, G '' B x, ck.isClosed.isOpen_compl.inter
    (isOpen_biInter_finset fun x hx => him x (mem x hx) _ (ba x) (bo x hx)), ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨x, ⟨hx, hn⟩, he⟩
    have xu : x ∈ U := by
      by_contra hh
      exact hz ⟨x, by rw [hu.frontier_eq]; exact ⟨hx, hh⟩, he⟩
    have xs : x ∈ s := hf.mem_toFinset.mpr ⟨xu, he⟩
    exact hn (mem_iUnion₂.mpr ⟨x, xs, bm x xs⟩)
  · exact mem_iInter₂.mpr fun x hx => ⟨x, bm x hx, (mem x hx).2⟩
  intro a hs hk ht hone
  let f := top (Forms.pullback G a)
  have chart : ∀ x ∈ s, IntegrableOn f (B x) volume ∧
      (∫ t in B x, f t) = Real.sign (fderiv ℝ G x).det := by
    intro x hx
    exact chartIntegral (bo x hx) (fun t h => hd t (bu x hx h))
      ((hi x (mem x hx)).mono (ba x)) _
      (fun t h => hsign x (mem x hx) t (ba x h)) hs hk
      (fun _ h => mem_iInter₂.mp (ht h).2 x hx) hone
  have eq : U.indicator f = fun t => ∑ x ∈ s, (B x).indicator f t := by
    funext t
    by_cases h : t ∈ ⋃ x ∈ s, B x
    · obtain ⟨x, hx, htx⟩ := mem_iUnion₂.mp h
      rw [indicator_of_mem (bu x hx htx), Finset.sum_eq_single_of_mem x hx,
        indicator_of_mem htx]
      intro y hy hyx
      exact indicator_of_notMem (fun hty =>
        dd y hy x hx hyx t (bs y hty).2 (bs x htx).2) _
    · rw [Finset.sum_eq_zero (fun x hx => indicator_of_notMem
        (fun ht' => h (mem_iUnion₂.mpr ⟨x, hx, ht'⟩)) f)]
      by_cases hu' : t ∈ U
      · have hn : G t ∉ tsupport a := fun ht' =>
          (ht ht').1 ⟨t, ⟨subset_closure hu', h⟩, rfl⟩
        rw [indicator_of_mem hu']
        unfold f
        rw [coeff, top_zero hn, zero_mul]
      · exact indicator_of_notMem hu' _
  change (∫ t in U, f t) = ∑ x ∈ s, Real.sign (fderiv ℝ G x).det
  rw [← integral_indicator hu.measurableSet, eq, integral_finsetSum s (f := fun x =>
    (B x).indicator f) (fun x hx => (integrable_indicator_iff (bo x hx).measurableSet).mpr
      (chart x hx).1)]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [integral_indicator (bo x hx).measurableSet, (chart x hx).2]

end FourVolumeAnalysis.AN17.Brouwer
