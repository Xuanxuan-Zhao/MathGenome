import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtFirst
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtComplete
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Change
import Mathlib.Analysis.ODE.ExistUnique

noncomputable section

open Set MeasureTheory
open scoped ENNReal ContDiff

namespace YeChenII.Returns.RtFirst

open RtCompleteSpec RtFirstSpec Specs.YeChenII.FlowExist

private theorem avoidCaps {S C : Set ℂ} {f : ℝ → ℂ} {L : ℝ}
    (hf : Continuous f) (h₀ : f 0 ∉ frontier S)
    (hfirst : ∀ t > (0 : ℝ), f t ∈ frontier S →
      (∀ s ∈ Ico 0 t, f s ∉ frontier S) → ∃ s ∈ Ioo 0 t, f s ∈ C)
    (hret : ∀ s ∈ Ioo 0 L, f s ∉ C) :
    ∀ t ∈ Icc 0 L, f t ∉ frontier S := by
  intro t ht hcap
  let A := Icc 0 t ∩ f ⁻¹' frontier S
  have hA : IsCompact A := isCompact_Icc.inter_right (isClosed_frontier.preimage hf)
  obtain ⟨s, hs, hmin⟩ := hA.exists_isLeast ⟨t, ⟨ht.1, le_rfl⟩, hcap⟩
  have hs₀ : 0 < s := lt_of_le_of_ne hs.1.1 (fun he => h₀ (he.symm ▸ hs.2))
  obtain ⟨r, hr, hrret⟩ := hfirst s hs₀ hs.2
    (fun q hq hqc => (not_le_of_gt hq.2) (hmin ⟨⟨hq.1, hq.2.le.trans hs.1.2⟩, hqc⟩))
  exact hret r ⟨hr.1, hr.2.trans_le (hs.1.2.trans ht.2)⟩ hrret

private theorem injectiveStrip {F : Field} {σ : ℝ → ℂ} {J : Set ℝ}
    {L : ℝ} {C : Set ℂ}
    (hzero : ∀ x, flow F 0 x = x)
    (hlaw : ∀ x s t, flow F t (flow F s x) = flow F (s + t) x)
    (hinj : InjOn σ J) (hσ : MapsTo σ J C)
    (hret : ∀ v ∈ J, ∀ t ∈ Ioo 0 L, flow F t (σ v) ∉ C) :
    InjOn (returnMap F σ) (timeStrip (Ico 0 L) J) := by
  intro x hx y hy he
  wlog hxy : x.re ≤ y.re generalizing x y
  · exact (this hy hx he.symm (le_of_not_ge hxy)).symm
  have hback := congrArg (flow F (-x.re)) he
  change flow F (-x.re) (flow F x.re (σ x.im)) =
    flow F (-x.re) (flow F y.re (σ y.im)) at hback
  rw [hlaw, hlaw, add_neg_cancel, hzero, ← sub_eq_add_neg] at hback
  have hre : x.re = y.re := by
    by_contra hne
    have hp : 0 < y.re - x.re := sub_pos.mpr (lt_of_le_of_ne hxy hne)
    have hL : y.re - x.re < L := lt_of_le_of_lt (sub_le_self _ hx.1.1) hy.1.2
    exact hret y.im hy.2 _ ⟨hp, hL⟩ (hback ▸ hσ hx.2)
  rw [← hre, sub_self, hzero] at hback
  exact Complex.ext hre (hinj hx.2 hy.2 hback)

private theorem stripArea {P form X : ℂ → ℂ} {K : Set ℂ}
    {L a b : ℝ} (hL : 0 < L)
    (hinj : InjOn P (timeStrip (Ioo 0 L) (Ioo a b)))
    (hmap : MapsTo P (timeStrip (Ioo 0 L) (Ioo a b)) K)
    (hder : ∀ w ∈ timeStrip (Ioo 0 L) (Ioo a b), HasDerivAt P (X (P w)) w)
    (hpull : ∀ w ∈ timeStrip (Ioo 0 L) (Ioo a b),
      ∀ h : ℂ, form (P w) * (fderiv ℝ P w) h = h) :
    ENNReal.ofReal (L * (b - a)) ≤ ∫⁻ z in K, ENNReal.ofReal (‖form z‖ ^ 2) ∂volume := by
  let R := timeStrip (Ioo 0 L) (Ioo a b)
  have hm : MeasurableSet R := (measurableSet_Ioo.prod measurableSet_Ioo).preimage
    Complex.measurableEquivRealProd.measurable
  have hvol : volume R = ENNReal.ofReal (L * (b - a)) := by
    change volume (Complex.measurableEquivRealProd ⁻¹' (Ioo 0 L ×ˢ Ioo a b)) = _
    rw [Complex.volume_preserving_equiv_real_prod.measure_preimage_equiv]
    change (volume.prod volume) (Ioo 0 L ×ˢ Ioo a b) = _
    rw [Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_mul hL.le]
  let g : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (‖form z‖ ^ 2)
  have hf := YeChenII.Change.plane_change P R (fderiv ℝ P) hm hinj
    (fun w hw => by
      have hd := (hder w hw).hasFDerivAt.restrictScalars ℝ
      rw [hd.fderiv]
      exact hd.hasFDerivWithinAt)
  have he : (∫⁻ z in P '' R, g z ∂volume) = volume R := by
    change (∫⁻ z in P '' R, g z ∂DiskSpec.planeArea) = _
    rw [hf.2.1 g]
    have hp : ∀ w ∈ R, ENNReal.ofReal |(fderiv ℝ P w).det| * g (P w) = 1 := by
      intro w hw
      have hd := hder w hw
      have hmul : form (P w) * X (P w) = 1 := by
        have h := hpull w hw 1
        rw [(hd.hasFDerivAt.restrictScalars ℝ).fderiv] at h
        change form (P w) * (ContinuousLinearMap.toSpanSingleton ℂ (X (P w))) 1 = 1 at h
        simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using h
      have hn := congrArg norm hmul
      rw [norm_mul, norm_one, mul_comm] at hn
      rw [YeChenII.Change.abs_det_complex P w hd.differentiableAt, hd.deriv]
      dsimp [g]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow, hn]
      simp
    change (∫⁻ w in R, _ ∂volume) = _
    rw [setLIntegral_congr_fun hm hp]
    simp
  rw [← hvol, ← he]
  exact lintegral_mono_set (mapsTo_iff_image_subset.mp hmap)

private theorem leastReturn {φ : ℝ → ℂ → ℂ} {B C : Set ℂ} {t₀ : ℝ}
    (hφ : Continuous (fun q : ℝ × ℂ => φ q.1 q.2))
    (hB : IsCompact B) (hC : IsClosed C)
    (hex : ∃ t ≥ t₀, ∃ x ∈ B, φ t x ∈ C) :
    ∃ T ≥ t₀, (∃ x ∈ B, φ T x ∈ C) ∧
      ∀ t ≥ t₀, (∃ x ∈ B, φ t x ∈ C) → T ≤ t := by
  obtain ⟨τ, hτ, x, hx, hxret⟩ := hex
  let A : Set (ℝ × ℂ) := (Icc t₀ τ ×ˢ B) ∩ (fun q : ℝ × ℂ => φ q.1 q.2) ⁻¹' C
  have hA : IsCompact A := (isCompact_Icc.prod hB).inter_right (hC.preimage hφ)
  have hne : (Prod.fst '' A).Nonempty := ⟨τ, (τ, x), ⟨⟨⟨hτ, le_rfl⟩, hx⟩, hxret⟩, rfl⟩
  obtain ⟨T, hT, hmin⟩ := (hA.image continuous_fst).exists_isLeast hne
  obtain ⟨⟨r, y⟩, hy, rfl⟩ := hT
  refine ⟨r, hy.1.1.1, ⟨y, hy.1.2, hy.2⟩, ?_⟩
  rintro t ht ⟨z, hz, hzret⟩
  by_cases h : t ≤ τ
  · exact hmin ⟨(t, z), ⟨⟨⟨ht, h⟩, hz⟩, hzret⟩, rfl⟩
  · exact hy.1.1.2.trans (le_of_not_ge h)

private theorem translateReturn {F : Field} {σ : ℝ → ℂ} {a b c d v₀ δ T : ℝ}
    (hab : a < b) (hJ : Icc a b ⊆ Icc c d)
    (hs : ContDiff ℝ ∞ (velocity F)) (hsupp : HasCompactSupport (velocity F))
    (hφ : ContDiff ℝ ∞ (flow F T))
    (hσ : ∀ v ∈ Icc c d, HasDerivAt σ (Complex.I * velocity F (σ v)) v)
    (htrans : ∀ v ∈ Ioo a b, HasDerivAt (fun u => flow F T (σ u))
      (Complex.I * velocity F (flow F T (σ v))) v)
    (hv₀ : v₀ ∈ Icc a b) (he : flow F T (σ v₀) = σ (v₀ + δ))
    (hδ : MapsTo (fun v => v + δ) (Icc a b) (Icc c d)) :
    EqOn (fun v => flow F T (σ v)) (fun v => σ (v + δ)) (Icc a b) := by
  let f : ℝ → ℂ := fun v => flow F T (σ v)
  let g : ℝ → ℂ := fun v => σ (v + δ)
  let Y : ℂ → ℂ := fun z => Complex.I * velocity F z
  have hcσ : ContinuousOn σ (Icc c d) := fun v hv =>
    (hσ v hv).continuousAt.continuousWithinAt
  have hcf : ContinuousOn f (Icc a b) := hφ.continuous.comp_continuousOn (hcσ.mono hJ)
  have hcg : ContinuousOn g (Icc a b) :=
    hcσ.comp (continuous_id.add continuous_const).continuousOn hδ
  let D : ℝ → ℂ := fun v => fderiv ℝ (flow F T) (σ v) (Y (σ v))
  have hD (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt f (D v) v := by
    exact (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt
      v (hσ v (hJ hv))
  have hDc : ContinuousOn D (Icc a b) :=
    (((hφ.continuous_fderiv (by simp)).comp_continuousOn (hcσ.mono hJ)).clm_apply
      ((continuous_const.mul hs.continuous).comp_continuousOn (hcσ.mono hJ)))
  -- The chain rule gives a continuous derivative on the closed interval.
  have hDe : EqOn D (Y ∘ f) (Icc a b) := by
    refine EqOn.of_subset_closure (s := Ioo a b) ?_ hDc
      ((continuous_const.mul hs.continuous).comp_continuousOn hcf) Ioo_subset_Icc_self ?_
    · intro v hv
      exact (hD v (Ioo_subset_Icc_self hv)).deriv.symm.trans (htrans v hv).deriv
    · rw [closure_Ioo hab.ne]
  have hf' (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt f (Y (f v)) v := by
    have heD : D v = Y (f v) := hDe hv
    rw [← heD]
    exact hD v hv
  have hg' (v : ℝ) (hv : v ∈ Icc a b) : HasDerivAt g (Y (g v)) v := by
    have harg : HasDerivAt (fun u : ℝ => u + δ) 1 v :=
      (hasDerivAt_id v).add_const δ
    simpa only [g, Y, one_smul, Function.comp_def] using (hσ (v + δ) (hδ hv)).scomp v harg
  obtain ⟨K, hK⟩ := hs.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  have hY : LipschitzWith K Y := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (Y x) (Y y) = dist (velocity F x) (velocity F y) := by
        simp [Y, dist_eq_norm, ← mul_sub]
      _ ≤ _ := hK.dist_le_mul x y
  have hl : EqOn f g (Icc a v₀) := by
    have hsub : Icc a v₀ ⊆ Icc a b := fun _ hv => ⟨hv.1, hv.2.trans hv₀.2⟩
    exact ODE_solution_unique_of_mem_Icc_left
      (v := fun _ => Y) (s := fun _ => univ) (fun _ _ => hY.lipschitzOnWith)
      (hcf.mono hsub) (fun v hv => (hf' v (hsub (Ioc_subset_Icc_self hv))).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (hcg.mono hsub)
      (fun v hv => (hg' v (hsub (Ioc_subset_Icc_self hv))).hasDerivWithinAt)
      (fun _ _ => mem_univ _) he
  have hr : EqOn f g (Icc v₀ b) := by
    have hsub : Icc v₀ b ⊆ Icc a b := fun _ hv => ⟨hv₀.1.trans hv.1, hv.2⟩
    exact ODE_solution_unique_of_mem_Icc_right
      (v := fun _ => Y) (s := fun _ => univ) (fun _ _ => hY.lipschitzOnWith)
      (hcf.mono hsub) (fun v hv => (hf' v (hsub (Ico_subset_Icc_self hv))).hasDerivWithinAt)
      (fun _ _ => mem_univ _) (hcg.mono hsub)
      (fun v hv => (hg' v (hsub (Ico_subset_Icc_self hv))).hasDerivWithinAt)
      (fun _ _ => mem_univ _) he
  rw [← Icc_union_Icc_eq_Icc hv₀.1 hv₀.2]
  exact hl.union hr

theorem firstReturn : firstReturn_type := by
  intro S U poles form X F σ c d a b t₀ hS hU hSU hPS hPf hX hform hrec hpole
    hF hca hab hbd ht₀ hσmap hσinj hσ hsmall hcapfirst
  have hComplete := hF
  obtain ⟨hFd, hFs, hFsupp, ⟨W, hW, hSW, hEq⟩, hFt, hFlow⟩ := hComplete
  have hJ : Icc a b ⊆ Icc c d := Icc_subset_Icc hca hbd
  have hcσ : ContinuousOn σ (Icc c d) := fun v hv =>
    (hσ v hv).continuousAt.continuousWithinAt
  let B := σ '' Icc c d
  have hB : IsCompact B := isCompact_Icc.image_of_continuousOn hcσ
  obtain ⟨K, hK, hKS, hKA, hres⟩ :=
    YeChenII.preCapCompact S U poles B form X F hS hU hSU hPS hPf hB
      (mapsTo_iff_image_subset.mp hσmap) hform hrec hpole hF
  have hC1 : C1 F := (hFs.of_le (by simp)).contDiffOn
  have hdom (x : ℂ) : x ∈ F.domain := by rw [hFd]; trivial
  have htime (x : ℂ) (t : ℝ) : t ∈ (timeInterval F x).carrier := by rw [hFt]; trivial
  have hzero (x : ℂ) : flow F 0 x = x :=
    (YeChenII.FlowExist.maximalTrajectory F hC1 x (hdom x)).2.2.1
  have hlaw (x : ℂ) (s t : ℝ) : flow F t (flow F s x) = flow F (s + t) x :=
    ((YeChenII.FlowExist.flowLaw F hC1 x (hdom x) s (htime x s)).2 t).2 (htime _ t)
  have hc (x : ℂ) : Continuous (fun t => flow F t x) :=
    hFlow.continuous.comp (continuous_id.prodMk continuous_const)
  have hcap (L : ℝ) (hn : ∀ v ∈ Icc a b, ∀ t ∈ Ioo 0 L, flow F t (σ v) ∉ B) :
      ∀ v ∈ Icc a b, ∀ t ∈ Icc 0 L, flow F t (σ v) ∉ frontier S := by
    intro v hv
    apply avoidCaps (hc (σ v)) ?_ (hcapfirst v hv) (hn v hv)
    rw [hzero]
    exact fun hf => (disjoint_left.mp disjoint_interior_frontier) (hσmap (hJ hv)).1 hf
  have hmap (L : ℝ) (hL : 0 ≤ L)
      (hn : ∀ v ∈ Icc a b, ∀ t ∈ Ioo 0 L, flow F t (σ v) ∉ B) :
      MapsTo (returnMap F σ) (timeStrip (Icc 0 L) (Icc a b)) K := by
    intro w hw
    exact hres (σ w.im) (mem_image_of_mem σ (hJ hw.2)) L hL
      (fun t ht => hcap L hn w.im hw.2 t (Ico_subset_Icc_self ht)) hw.1
  have hinj (L : ℝ) (hn : ∀ v ∈ Icc a b, ∀ t ∈ Ioo 0 L, flow F t (σ v) ∉ B) :
      InjOn (returnMap F σ) (timeStrip (Ico 0 L) (Icc a b)) :=
    injectiveStrip hzero hlaw (hσinj.mono hJ) (fun _ hv => mem_image_of_mem σ (hJ hv)) hn
  have hKrec (z : ℂ) (hz : z ∈ K) : form z * X z = 1 :=
    hrec z ⟨hSU (hKS hz).1, (hKS hz).2⟩
  have hKW : K ⊆ U ∩ W := fun _ hz => ⟨hSU (hKS hz).1, hSW (hKS hz).1⟩
  have hrect (L : ℝ) (hL : 0 ≤ L)
      (hm : MapsTo (returnMap F σ) (timeStrip (Icc 0 L) (Icc a b)) K) :
      ∀ w ∈ timeStrip (Icc 0 L) (Ioo a b),
        HasDerivAt (fun v => flow F w.re (σ v)) (Complex.I * X (returnMap F σ w)) w.im ∧
        HasDerivAt (returnMap F σ) (X (returnMap F σ w)) w ∧
        ∀ h : ℂ, form (returnMap F σ w) * (fderiv ℝ (returnMap F σ) w) h = h := by
    have hmt : ∀ v ∈ Ioo a b, MapsTo (fun t => flow F t (σ v)) (Icc 0 L) K := by
      intro v hv t ht
      exact hm (x := (⟨t, v⟩ : ℂ)) ⟨ht, Ioo_subset_Icc_self hv⟩
    have hr := YeChenII.rectangleTimeForm F (U ∩ W) K form X a b L σ
      hFd hFs hFt (hU.inter hW) hKW (hX.mono inter_subset_left)
      (hEq.mono inter_subset_right) hKrec hL
      (fun v hv => hσ v (hJ (Ioo_subset_Icc_self hv))) hmt
    exact fun w hw => (hr.2 w hw).2
  have harea (L : ℝ) (hL : 0 < L)
      (hn : ∀ v ∈ Icc a b, ∀ t ∈ Ioo 0 L, flow F t (σ v) ∉ B) :
      ENNReal.ofReal (L * (b - a)) ≤ ∫⁻ z in K, ENNReal.ofReal (‖form z‖ ^ 2) ∂volume := by
    have hm := hmap L hL.le hn
    have hi : timeStrip (Ioo 0 L) (Ioo a b) ⊆ timeStrip (Ico 0 L) (Icc a b) :=
      fun _ hw => ⟨Ioo_subset_Ico_self hw.1, Ioo_subset_Icc_self hw.2⟩
    have hs : timeStrip (Ioo 0 L) (Ioo a b) ⊆ timeStrip (Icc 0 L) (Icc a b) :=
      fun _ hw => ⟨Ioo_subset_Icc_self hw.1, Ioo_subset_Icc_self hw.2⟩
    exact stripArea hL (InjOn.mono hi (hinj L hn)) (hm.mono_left hs)
      (fun w hw => (hrect L hL.le hm w ⟨Ioo_subset_Icc_self hw.1, hw.2⟩).2.1)
      (fun w hw => (hrect L hL.le hm w ⟨Ioo_subset_Icc_self hw.1, hw.2⟩).2.2)
  -- A strip with no returns at any positive time would have arbitrarily large area.
  have hex : ∃ t ≥ t₀, ∃ x ∈ σ '' Icc a b, flow F t x ∈ B := by
    by_contra hn
    let A := ∫⁻ z in K, ENNReal.ofReal (‖form z‖ ^ 2) ∂volume
    have hab' : 0 < b - a := sub_pos.mpr hab
    let L := (A.toReal + 1) / (b - a)
    have hL : 0 < L := div_pos (by positivity) hab'
    have h := harea L hL (by
      intro v hv t ht
      by_cases h : t < t₀
      · exact (hsmall v hv t ⟨ht.1, h⟩).2
      · exact fun he => hn ⟨t, le_of_not_gt h, σ v, mem_image_of_mem σ hv, he⟩)
    change ENNReal.ofReal (L * (b - a)) ≤ A at h
    have hh := ENNReal.toReal_mono hKA.ne h
    rw [ENNReal.toReal_ofReal (mul_nonneg hL.le hab'.le), div_mul_cancel₀ _ hab'.ne'] at hh
    linarith
  obtain ⟨T, hT, ⟨x, ⟨v₀, hv₀, rfl⟩, hx⟩, hmin⟩ :=
    leastReturn hFlow.continuous (isCompact_Icc.image_of_continuousOn (hcσ.mono hJ))
      hB.isClosed hex
  obtain ⟨u₀, hu₀, he⟩ := hx
  have hT₀ : 0 ≤ T := ht₀.le.trans hT
  have hn (v : ℝ) (hv : v ∈ Icc a b) (t : ℝ) (ht : t ∈ Ioo 0 T) :
      flow F t (σ v) ∉ B := by
    by_cases h : t < t₀
    · exact (hsmall v hv t ⟨ht.1, h⟩).2
    · exact fun he' => (not_le_of_gt ht.2)
        (hmin t (le_of_not_gt h) ⟨σ v, mem_image_of_mem σ hv, he'⟩)
  have hm := hmap T hT₀ hn
  refine ⟨K, T, v₀, u₀, hK, hKS, hKA, hT, hv₀, hu₀, he.symm, hn, hcap T hn,
    hm, hinj T hn, ?_, fun w hw => (hrect T hT₀ hm w hw).2, ?_⟩
  · intro L hL
    exact harea L hL.1 (fun v hv t ht => hn v hv t ⟨ht.1, ht.2.trans hL.2⟩)
  · intro δ hδ hδmap
    apply translateReturn hab hJ hFs hFsupp
      (hFlow.comp (contDiff_const.prodMk contDiff_id)) ?_ ?_ hv₀ (hδ ▸ he.symm) hδmap
    · intro v hv
      rw [hEq (hSW (interior_subset (hσmap hv).1))]
      exact hσ v hv
    · intro v hv
      have hw : (⟨T, v⟩ : ℂ) ∈ timeStrip (Icc 0 T) (Ioo a b) := ⟨⟨hT₀, le_rfl⟩, hv⟩
      have h := (hrect T hT₀ hm _ hw).1
      have heq : velocity F (flow F T (σ v)) = X (flow F T (σ v)) :=
        hEq (hKW (hm (x := (⟨T, v⟩ : ℂ)) ⟨hw.1, Ioo_subset_Icc_self hv⟩)).2
      rw [heq]
      exact h

end YeChenII.Returns.RtFirst
