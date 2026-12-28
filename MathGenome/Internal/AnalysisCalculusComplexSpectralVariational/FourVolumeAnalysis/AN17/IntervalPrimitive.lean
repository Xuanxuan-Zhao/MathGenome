import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.IntervalPrimitive
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Function.L2Space
open Filter MeasureTheory Set intervalIntegral Function
open scoped ContDiff InnerProductSpace Topology Interval
namespace FourVolumeAnalysis.AN17

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {a b c : ℝ} {p q : ℝ → V}

private lemma enclose (hc : c ∈ Ioo a b) {s : Set ℝ} (hs : IsCompact s) (ht : s ⊆ Ioo a b) :
    ∃ l r : ℝ, a < l ∧ r < b ∧ c ∈ Ioo l r ∧ s ⊆ Ioo l r := by
  have h : insert c s ⊆ Ioo a b := insert_subset hc ht
  obtain ⟨x,hx⟩ := (hs.insert c).exists_isLeast (insert_nonempty _ _)
  obtain ⟨y,hy⟩ := (hs.insert c).exists_isGreatest (insert_nonempty _ _)
  obtain ⟨l,hl,hx'⟩ := exists_between (h hx.1).1
  obtain ⟨r,hy',hr⟩ := exists_between (h hy.1).2
  have sub : insert c s ⊆ Ioo l r :=
    fun z hz => ⟨hx'.trans_le (hx.2 hz), (hy.2 hz).trans_lt hy'⟩
  exact ⟨l,r,hl,hr,sub (mem_insert _ _), (subset_insert _ _).trans sub⟩

omit [FiniteDimensional ℝ V] in
private lemma testInt (hp : LocallyIntegrableOn p (Ioo a b)) {g : ℝ → ℝ}
    (hg : Continuous g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ Ioo a b) :
    Integrable (fun x => g x • p x) := by
  apply (integrableOn_iff_integrable_of_support_subset
    (s := tsupport g) (fun x hx => subset_tsupport _ (show x ∈ support g from
      fun h => hx (by simp [h])))).mp
  exact (hp.integrableOn_compact_subset hs hk).continuousOn_smul hg.continuousOn hk

private lemma primitiveTest (hc : c ∈ Ioo a b) {g : ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g) (hs : tsupport g ⊆ Ioo a b)
    (hz : ∫ x, g x = 0) :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo a b ∧ deriv f = g := by
  obtain ⟨l,r,hl,hr,hc',ht⟩ := enclose hc hk hs
  let f := fun x => ∫ t in l..x, g t
  have hd : ∀ x, HasDerivAt f (g x) x := fun x => (hg.continuous.integral_hasStrictDerivAt l x).hasDerivAt
  have he : deriv f = g := funext fun x => (hd x).deriv
  have hf : tsupport f ⊆ Icc l r := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hn : (∫ t in l..x, g t) ≠ 0 := hx
    constructor
    · by_contra! h
      apply hn
      rw [integral_symm, integral_of_le h.le, setIntegral_eq_zero_of_forall_eq_zero]
      · simp
      · intro t ht'
        exact image_eq_zero_of_notMem_tsupport (fun hm => (ht hm).1.not_ge ht'.2)
    · by_contra! h
      apply hn
      rw [integral_eq_integral_of_support_subset, hz]
      exact fun t hm => ⟨(ht (subset_tsupport _ hm)).1,
        ((ht (subset_tsupport _ hm)).2.trans h).le⟩
  exact ⟨f,contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt, he.symm ▸ hg⟩,
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hf,
    hf.trans (fun x hx => ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩), he⟩

private lemma weakConst (hc : c ∈ Ioo a b) (hp : LocallyIntegrableOn p (Ioo a b))
    (hw : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → tsupport f ⊆ Ioo a b →
      (∫ x, deriv f x • p x) = 0) :
    ∃ k : V, ∀ᵐ x ∂volume.restrict (Ioo a b), p x = k := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds hc)
  let B : ContDiffBump c := ⟨r/2,r,by linarith,by linarith⟩
  let u := B.normed volume
  have hu : ContDiff ℝ ∞ u := B.contDiff_normed
  have hk : HasCompactSupport u := B.hasCompactSupport_normed
  have ht : tsupport u ⊆ Ioo a b := by
    unfold u
    rw [B.tsupport_normed_eq]
    exact hs
  let k := ∫ x, u x • p x
  refine ⟨k, (ae_restrict_iff' measurableSet_Ioo).mpr ?_⟩
  suffices h : ∀ᵐ x, x ∈ Ioo a b → (p - (fun _ : ℝ => k)) x = 0 by
    simpa [sub_eq_zero] using h
  apply isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hp.sub (locallyIntegrableOn_const k))
  intro g hg hgk hgt
  let d := ∫ x, g x
  have hd : (∫ x, g x - d • u x) = 0 := by
    rw [MeasureTheory.integral_sub (g := fun x => d • u x) (hg.continuous.integrable_of_hasCompactSupport hgk)
      ((hu.continuous.integrable_of_hasCompactSupport hk).smul d), MeasureTheory.integral_smul]
    simp [u, B.integral_normed, d]
  obtain ⟨f,hf,hfk,hft,he⟩ := primitiveTest hc (hg.sub (contDiff_const.smul hu))
    (hgk.sub (hk.smul_left (f := fun _ => d)))
    ((tsupport_sub _ _).trans (union_subset hgt ((tsupport_smul_subset_right (fun _ => d) u).trans ht))) hd
  have h := hw f hf hfk hft
  rw [he] at h
  change (∫ x, (g x - d • u x) • p x) = 0 at h
  simp_rw [sub_smul, smul_assoc] at h
  rw [MeasureTheory.integral_sub (g := fun x => d • (u x • p x)) (testInt hp hg.continuous hgk hgt)
    ((testInt hp hu.continuous hk ht).smul d), MeasureTheory.integral_smul] at h
  simp only [Pi.sub_apply, smul_sub]
  rw [MeasureTheory.integral_sub (testInt hp hg.continuous hgk hgt)
    ((hg.continuous.integrable_of_hasCompactSupport hgk).smul_const k),
    _root_.integral_smul_const]
  exact h

omit [FiniteDimensional ℝ V] in
private lemma acPrimitive (hq : IntervalIntegrable q volume a b) (hc : c ∈ [[a,b]]) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in c..x, q t) a b := by
  have h := hq.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  rw [absolutelyContinuousOnInterval_iff] at h ⊢
  intro ε he
  obtain ⟨δ,hd,H⟩ := h ε he
  refine ⟨δ,hd,fun E hE hδ => lt_of_le_of_lt (Finset.sum_le_sum ?_) (H E hE hδ)⟩
  intro i hi
  obtain ⟨hx,hy⟩ := hE.1 i hi
  have h1 := hq.mono_set (uIcc_subset_uIcc hc hx)
  have h2 := hq.mono_set (uIcc_subset_uIcc hc hy)
  rw [dist_eq_norm_sub, Real.dist_eq, integral_interval_sub_left h1 h2,
    integral_interval_sub_left h1.norm h2.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

private lemma localPrim (hc : c ∈ Ioo a b) (hq : LocallyIntegrableOn q (Ioo a b)) :
    LocallyIntegrableOn (fun x => ∫ t in c..x, q t) (Ioo a b) := by
  refine ContinuousOn.locallyIntegrableOn ?_ measurableSet_Ioo
  intro x hx
  obtain ⟨l,r,hl,hr,hc',ht⟩ := enclose hc isCompact_singleton (singleton_subset_iff.mpr hx)
  have hle := hc'.1.le.trans hc'.2.le
  have hi : IntervalIntegrable q volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
      (hq.integrableOn_compact_subset (fun t h => ⟨hl.trans_le h.1,h.2.trans_lt hr⟩) isCompact_Icc)
  have hu : [[l,r]] = Icc l r := uIcc_of_le hle
  have H := (acPrimitive hi (by rw [hu]; exact Ioo_subset_Icc_self hc')).continuousOn
  rw [hu] at H
  exact (H.continuousAt (Icc_mem_nhds (ht (mem_singleton x)).1 (ht (mem_singleton x)).2)).continuousWithinAt

private lemma scalarIBP (hc : c ∈ Ioo a b) (hq : LocallyIntegrableOn q (Ioo a b))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ Ioo a b)
    (v : V) :
    (∫ x, (deriv f x * ⟪v, ∫ t in c..x, q t⟫_ℝ + f x * ⟪v,q x⟫_ℝ)) = 0 := by
  obtain ⟨l,r,hl,hr,hc',ht⟩ := enclose hc hk hs
  have hle := hc'.1.le.trans hc'.2.le
  have hi : IntervalIntegrable q volume l r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr
      (hq.integrableOn_compact_subset (fun t h => ⟨hl.trans_le h.1,h.2.trans_lt hr⟩) isCompact_Icc)
  have hu : c ∈ [[l,r]] := by rw [uIcc_of_le hle]; exact Ioo_subset_Icc_self hc'
  let L := innerSL ℝ v
  have hj : IntervalIntegrable (fun t => L (q t)) volume l r :=
    intervalIntegrable_iff.mpr (L.integrable_comp (intervalIntegrable_iff.mp hi))
  have H := (hf.contDiffOn (s := [[l,r]]) |>.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)
    |>.absolutelyContinuousOnInterval).integral_deriv_mul_eq_sub
      (hj.absolutelyContinuousOnInterval_intervalIntegral hu)
  have hzero : ∀ x, x ∉ Ioo l r → f x = 0 ∧ deriv f x = 0 := fun x hx =>
    ⟨image_eq_zero_of_notMem_tsupport (mt (@ht x) hx),
     image_eq_zero_of_notMem_tsupport (fun hm => hx (ht (tsupport_deriv_subset hm)))⟩
  rw [(hzero r (by simp)).1, (hzero l (by simp)).1, zero_mul, zero_mul, sub_zero] at H
  rw [← integral_eq_integral_of_support_subset (a := l) (b := r)]
  · refine Eq.trans (intervalIntegral.integral_congr_ae ?_) H
    filter_upwards [hj.ae_hasDerivAt_integral] with x hx h
    have hx' := uIoc_subset_uIcc h
    rw [(hx hx' c hu).deriv, L.intervalIntegral_comp_comm (hi.mono_set (uIcc_subset_uIcc hu hx'))]
    rfl
  · intro x hx
    by_contra hm
    obtain ⟨h1,h2⟩ := hzero x (fun hm' => hm (Ioo_subset_Ioc_self hm'))
    exact hx (by simp [h1,h2])

private lemma weakVector (hp : LocallyIntegrableOn p (Ioo a b))
    (hq : LocallyIntegrableOn q (Ioo a b))
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) (hs : tsupport f ⊆ Ioo a b)
    (h : ∀ v : V, (∫ x, (deriv f x * ⟪v,p x⟫_ℝ + f x * ⟪v,q x⟫_ℝ)) = 0) :
    (∫ x, deriv f x • p x) + (∫ x, f x • q x) = 0 := by
  have h1 := testInt hp (contDiff_infty_iff_deriv.mp hf).2.continuous hk.deriv
    (tsupport_deriv_subset.trans hs)
  have h2 := testInt hq hf.continuous hk hs
  rw [← MeasureTheory.integral_add h1 h2]
  apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ (h1.add h2)
  intro v
  simp only [Pi.add_apply, inner_add_right, real_inner_smul_right]
  exact h v

private lemma interior (hp : LocallyIntegrableOn p (Ioo a b))
    (hq : LocallyIntegrableOn q (Ioo a b)) (hw : WeakIntervalDerivative a b p q)
    (hc : c ∈ Ioo a b) :
    ∃ k : V, ∀ᵐ x ∂volume.restrict (Ioo a b), p x = k + ∫ t in c..x, q t := by
  have hP := localPrim hc hq
  simp_rw [← sub_eq_iff_eq_add]
  apply weakConst hc (hp.sub hP)
  intro f hf hk hs
  have H := weakVector hP hq hf hk hs (scalarIBP hc hq hf hk hs)
  have G : (∫ x, deriv f x • p x) + (∫ x, f x • q x) = 0 := by
    apply weakVector hp hq hf hk hs
    intro v
    have W := hw (fun x => f x • v) (hf.smul contDiff_const)
      (hk.smul_right (f' := fun _ => v)) ((tsupport_smul_subset_left f (fun _ => v)).trans hs)
    have hd : deriv (fun x => f x • v) = fun x => deriv f x • v :=
      funext fun x => (((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt.smul_const v).deriv
    rw [hd] at W
    simp only [real_inner_smul_right, real_inner_comm v] at W
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero] at W
    · exact W
    · intro x hx
      have hn : x ∉ tsupport f := fun hm => hx (hs hm)
      have hn' : x ∉ tsupport (deriv f) := fun hm => hn (tsupport_deriv_subset hm)
      simp [image_eq_zero_of_notMem_tsupport hn, image_eq_zero_of_notMem_tsupport hn']
  have hd := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have ht := tsupport_deriv_subset.trans hs
  simp only [Pi.sub_apply, smul_sub]
  rw [MeasureTheory.integral_sub (testInt hp hd hk.deriv ht) (testInt hP hd hk.deriv ht)]
  exact sub_eq_zero.mpr (add_right_cancel (G.trans H.symm))

private lemma closedPrimitive (hab : a < b) (hp : LocallyIntegrableOn p (Ioo a b))
    (hq : LocallyIntegrableOn q (Ioo a b)) (hw : WeakIntervalDerivative a b p q)
    (hi : IntervalIntegrable q volume a b) :
    ∃ k : V, (∀ᵐ x ∂volume.restrict (Ioo a b), p x = k + ∫ t in a..x, q t) ∧
      AbsolutelyContinuousOnInterval (fun x => k + ∫ t in a..x, q t) a b := by
  obtain ⟨c,hc⟩ := nonempty_Ioo.mpr hab
  obtain ⟨d,hd⟩ := interior hp hq hw hc
  let k := d - ∫ t in a..c, q t
  refine ⟨k,?_,?_⟩
  · filter_upwards [hd, ae_restrict_mem measurableSet_Ioo] with x hx h
    have H : ∀ y ∈ Ioo a b, IntervalIntegrable q volume a y := by
      intro y hy
      apply hi.mono_set
      rw [uIcc_of_le hab.le]
      exact uIcc_subset_Icc ⟨le_rfl,hab.le⟩ (Ioo_subset_Icc_self hy)
    unfold k
    rw [hx, ← integral_interval_sub_left (H x h) (H c hc)]
    abel
  · have hk : ContDiffOn ℝ 1 (fun _ : ℝ => k) [[a,b]] := contDiffOn_const
    exact hk.absolutelyContinuousOnInterval.add (acPrimitive hi left_mem_uIcc)

theorem intervalPrimitive :
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {a b : ℝ} {p q : ℝ → V}, a < b →
    LocallyIntegrableOn p (Ioo a b) → LocallyIntegrableOn q (Ioo a b) →
    WeakIntervalDerivative a b p q →
    (∀ c ∈ Ioo a b, ∃ k : V, ∀ᵐ x ∂volume.restrict (Ioo a b),
      p x = k + ∫ t in c..x, q t) ∧
    (IntervalIntegrable q volume a b → ∃ k : V,
      (∀ᵐ x ∂volume.restrict (Ioo a b), p x = k + ∫ t in a..x, q t) ∧
      AbsolutelyContinuousOnInterval (fun x => k + ∫ t in a..x, q t) a b) ∧
    (ContinuousOn p (Icc a b) → ContinuousOn q (Icc a b) →
      ContDiffOn ℝ 1 p (Icc a b) ∧
      ∀ x ∈ Icc a b, HasDerivWithinAt p (q x) (Icc a b) x) := by
  intro E _ _ _ l r u w hl hu hw h
  refine ⟨fun _ hc => interior hu hw h hc, closedPrimitive hl hu hw h, ?_⟩
  intro huc hwc
  have hi : IntervalIntegrable w volume l r :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hl.le]; exact hwc)
  obtain ⟨k,hk,hac⟩ := closedPrimitive hl hu hw h hi
  have hc := hac.continuousOn
  rw [uIcc_of_le hl.le] at hc
  rw [restrict_Ioo_eq_restrict_Icc] at hk
  have he := Measure.eqOn_Icc_of_ae_eq volume hl.ne (f := u) (g := fun x => k + ∫ t in l..x, w t) hk huc hc
  let W := IccExtend hl.le ((Icc l r).domRestrict w)
  have hW : Continuous W := continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hwc)
  have e : EqOn W w (Icc l r) := fun x hx => IccExtend_of_mem hl.le _ hx
  have H : ∀ x ∈ Icc l r, u x = k + ∫ t in l..x, W t := by
    intro x hx
    rw [he hx]
    exact congrArg (k + ·) (intervalIntegral.integral_congr
      (e.symm.mono (uIcc_subset_Icc ⟨le_rfl,hl.le⟩ hx)))
  have D : ∀ x ∈ Icc l r, HasDerivWithinAt u (w x) (Icc l r) x := by
    intro x hx
    rw [← e hx]
    exact ((hW.integral_hasStrictDerivAt l x).hasDerivAt.const_add k).hasDerivWithinAt.congr H (H x hx)
  refine ⟨(contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hl)).mpr
    ⟨fun x hx => (D x hx).differentiableWithinAt, hwc.congr ?_⟩, D⟩
  exact fun x hx => (D x hx).derivWithin (uniqueDiffOn_Icc hl x hx)

end FourVolumeAnalysis.AN17
