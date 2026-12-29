import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D01_01
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.C01_03
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Set Filter MeasureTheory intervalIntegral
open scoped Topology
noncomputable section
namespace FourVolumes.EQ02.Clock

variable {b s : ℝ} {q : ℝ → ℝ}

-- Monotone substitution also handles the waiting set, where the product is zero.
private lemma necessary (hb : 0 < b) (hc : ContinuousOn q (Icc 0 b)) (hz : q 0 = 0)
    (hp : ∀ u ∈ Ioc 0 b, 0 < q u) (hl : Leaves b q s) :
    IntegrableOn (fun u => (q u)⁻¹) (Ioc 0 b) := by
  obtain ⟨I,y,⟨⟨hi,hg,cy,cv,dy⟩,hs,ys⟩,t,ht,hst,hy⟩ := hl
  have sub := hi.1.uIcc_subset hs ht
  let v := fun r => q (y r)
  have d : ∀ r ∈ Ioo (min s t) (max s t), HasDerivAt y (v r) r :=
    fun r hr => (dy r (sub (Ioo_subset_Icc_self hr))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds hr.1 hr.2) sub)
  have nn : ∀ r ∈ Ioo (min s t) (max s t), 0 ≤ v r := by
    intro r hr
    have m : y r ∈ Icc 0 b := (hg r (sub (Ioo_subset_Icc_self hr))).2
    rcases m.1.eq_or_lt with h|h
    · simp [v, ← h, hz]
    exact (hp _ ⟨h,m.2⟩).le
  have hv : AEStronglyMeasurable v (volume.restrict (uIoc s t)) :=
    (cv.mono (uIoc_subset_uIcc.trans sub)).aestronglyMeasurable measurableSet_uIoc
  have h := (integrable_comp_mul_deriv_iff_of_deriv_nonneg
    (g := fun u => (q u)⁻¹) (cy.mono sub) d nn).mp
  rw [ys] at h
  rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le]
  refine IntervalIntegrable.trans (h ?_) ?_
  · refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (hv.inv₀.mul hv) ?_
    apply ae_of_all
    intro r
    change ‖(v r)⁻¹ * v r‖ ≤ ‖(1 : ℝ)‖
    by_cases h0 : v r = 0
    · simp [h0]
    simp [h0]
  · have htb : y t ≤ b := (hg t ht).2.2
    have sub' : uIcc (y t) b ⊆ Ioc 0 b := by
      rw [uIcc_of_le htb]
      exact fun _ h => ⟨hy.trans_le h.1,h.2⟩
    exact ((hc.mono (sub'.trans Ioc_subset_Icc_self)).inv₀
      fun _ hu => (hp _ (sub' hu)).ne').intervalIntegrable

private lemma inverseContinuous {H : ℝ → ℝ} {T e : ℝ}
    (hc : ContinuousOn H (Icc 0 b)) (hm : InjOn H (Icc 0 b))
    (hs : Icc T e ⊆ H '' Icc 0 b) :
    ContinuousOn (Function.invFunOn H (Icc 0 b)) (Icc T e) := by
  apply continuousOn_iff_isClosed.mpr
  intro A hA
  refine ⟨H '' (Icc 0 b ∩ A), ((isCompact_Icc.inter_right hA).image_of_continuousOn
    (hc.mono inter_subset_left)).isClosed, ?_⟩
  ext t
  constructor
  · rintro ⟨h,ht⟩
    obtain ⟨u,hu,rfl⟩ := hs ht
    rw [mem_preimage, hm.leftInvOn_invFunOn hu] at h
    exact ⟨⟨u,⟨hu,h⟩,rfl⟩,ht⟩
  · rintro ⟨⟨u,⟨hu,h⟩,rfl⟩,ht⟩
    exact ⟨by rwa [mem_preimage, hm.leftInvOn_invFunOn hu],ht⟩

private lemma depart (hb : 0 < b) (hc : ContinuousOn q (Icc 0 b))
    (hp : ∀ u ∈ Ioc 0 b, 0 < q u) (hi : IntegrableOn (fun u => (q u)⁻¹) (Ioc 0 b))
    (T : ℝ) :
    let e := T + ∫ u in (0 : ℝ)..b, (q u)⁻¹
    T < e ∧ ∃ y, ClassicalIVP (univ ×ˢ Icc 0 b) (fun _ => q) (Icc T e) y T 0 ∧
      (∀ t ∈ Ioc T e, 0 < y t) ∧ y e = b := by
  intro e
  let H := fun t => T + ∫ u in (0 : ℝ)..t, (q u)⁻¹
  have h0 : H 0 = T := by simp [H]
  have he : H b = e := rfl
  have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr hi
  have cH : ContinuousOn H (Icc 0 b) := by
    have c := continuousOn_primitive_interval' hI left_mem_uIcc
    rw [uIcc_of_le hb.le] at c
    exact continuousOn_const.add c
  have cr : ContinuousOn (fun u => (q u)⁻¹) (Ioo 0 b) :=
    (hc.mono Ioo_subset_Icc_self).inv₀ fun _ h => (hp _ ⟨h.1,h.2.le⟩).ne'
  have dH : ∀ u ∈ Ioo 0 b, HasStrictDerivAt H (q u)⁻¹ u := by
    intro u hu
    have sub : uIcc 0 u ⊆ uIcc 0 b := by
      rw [uIcc_of_le hu.1.le,uIcc_of_le hb.le]
      exact Icc_subset_Icc le_rfl hu.2.le
    exact (integral_hasStrictDerivAt_right (hI.mono_set sub)
      (cr.stronglyMeasurableAtFilter isOpen_Ioo u hu)
      (cr.continuousAt (isOpen_Ioo.mem_nhds hu))).const_add T
  have hm : StrictMonoOn H (Icc 0 b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cH
    rw [interior_Icc]
    intro u hu
    rw [(dH u hu).hasDerivAt.deriv]
    exact inv_pos.mpr (hp _ ⟨hu.1,hu.2.le⟩)
  have ht : T < e := h0 ▸ hm (left_mem_Icc.mpr hb.le) (right_mem_Icc.mpr hb.le) hb
  have hs : Icc T e ⊆ H '' Icc 0 b := by
    rw [← h0, ← he]
    exact intermediate_value_Icc hb.le cH
  let y := Function.invFunOn H (Icc 0 b)
  have cy : ContinuousOn y (Icc T e) := inverseContinuous cH hm.injOn hs
  have my : MapsTo y (Icc T e) (Icc 0 b) := by
    intro t h
    obtain ⟨u,hu,rfl⟩ := hs h
    rwa [show y (H u) = u from hm.injOn.leftInvOn_invFunOn hu]
  have eq : ∀ t ∈ Icc T e, H (y t) = t := fun _ h => Function.invFunOn_eq (hs h)
  have yT : y T = 0 := by
    rw [← h0]
    exact hm.injOn.leftInvOn_invFunOn (left_mem_Icc.mpr hb.le)
  have pos : ∀ t ∈ Ioc T e, 0 < y t := by
    intro t h
    have m := Ioc_subset_Icc_self h
    refine (my m).1.lt_of_ne fun a => h.1.ne ?_
    exact h0.symm.trans ((congrArg H a).trans (eq t m))
  refine ⟨ht,y,?_,pos,hm.injOn.leftInvOn_invFunOn (right_mem_Icc.mpr hb.le)⟩
  have cv : ContinuousOn (fun t => q (y t)) (Icc T e) := hc.comp cy my
  have si : SolutionInterval (Icc T e) := ⟨ordConnected_Icc, ⟨T, left_mem_Icc.mpr ht.le, e, right_mem_Icc.mpr ht.le, ht.ne⟩⟩
  have mT := left_mem_Icc.mpr ht.le
  apply (ivp_iff_integral_along (U := univ ×ˢ Icc 0 b) (f := fun _ => q) (ξ := 0) si mT (fun t h => ⟨trivial,my h⟩) cy cv).mpr
  intro t h
  have sub := si.1.uIcc_subset mT h
  change y t = 0 + ∫ r in T..t, q (y r)
  suffices (∫ r in T..t, q (y r)) = y t - y T by rw [this,yT,sub_zero,zero_add]
  apply integral_eq_sub_of_hasDeriv_right (cy.mono sub) _ (cv.mono sub).intervalIntegrable
  rw [min_eq_left h.1,max_eq_right h.1]
  intro r hr
  have mr : r ∈ Icc T e := ⟨hr.1.le,hr.2.le.trans h.2⟩
  have mu : y r ∈ Ioo 0 b := by
    refine ⟨pos r ⟨hr.1,mr.2⟩,(my mr).2.lt_of_ne fun a => (hr.2.trans_le h.2).ne ?_⟩
    exact (eq r mr).symm.trans ((congrArg H a).trans he)
  have di := (dH _ mu).to_local_left_inverse (inv_ne_zero (hp _ ⟨mu.1,mu.2.le⟩).ne')
    (g := y) (by
      filter_upwards [Icc_mem_nhds mu.1 mu.2] with u hu using hm.injOn.leftInvOn_invFunOn hu)
  rw [eq r mr,inv_inv] at di
  exact di.hasDerivAt.hasDerivWithinAt

theorem clock : Types.clock := by
  intro b q hb hc hz hp s
  have wait : IntegrableOn (fun u => (q u)⁻¹) (Ioc 0 b) → ∀ T : ℝ, s ≤ T →
      let e := T + ∫ u in (0 : ℝ)..b, (q u)⁻¹
      T < e ∧ ∃ y, ClassicalIVP (univ ×ˢ Icc 0 b) (fun _ => q) (Iic e) y s 0 ∧
        EqOn y (fun _ => 0) (Iic T) ∧ (∀ t ∈ Ioc T e, 0 < y t) ∧ y e = b := by
    intro hi T hs e
    obtain ⟨ht,y,⟨sol,_,yT⟩,pos,ye⟩ := depart hb hc hp hi T
    have si : SolutionInterval (Iic T) :=
      ⟨ordConnected_Iic, T-1, mem_Iic.mpr (sub_le_self T zero_le_one), T, (mem_Iic.mpr le_rfl), (sub_lt_self T zero_lt_one).ne⟩
    have zero : ClassicalSolution (univ ×ˢ Icc 0 b) (fun _ => q) (Iic T) (fun _ => 0) := by
      simpa only [one_mul] using Separation.equilibrium (a := fun _ => 1) si
        (subset_univ _) (left_mem_Icc.mpr hb.le) hz
    obtain ⟨z,sz,ez,ey⟩ := zero.glue sol ⟨T,(mem_Iic.mpr le_rfl),left_mem_Icc.mpr ht.le⟩ (by
      intro t h
      rw [show t = T from le_antisymm h.1 h.2.1,yT])
    rw [Iic_union_Icc_eq_Iic ht.le] at sz
    refine ⟨ht,z,⟨sz,hs.trans ht.le,ez hs⟩,ez,?_,(ey (right_mem_Icc.mpr ht.le)).trans ye⟩
    intro t h
    rw [ey (Ioc_subset_Icc_self h)]
    exact pos t h
  refine ⟨⟨necessary hb hc hz hp,fun hi => ?_⟩,wait⟩
  obtain ⟨ht,y,sol,_,_,ye⟩ := wait hi s le_rfl
  exact ⟨_,y,sol,_,(mem_Iic.mpr le_rfl),ht,ye.symm ▸ hb⟩

private lemma sqrtReciprocal (a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => |(Real.sign u * Real.sqrt |u|)⁻¹|) volume a b := by
  let g := fun u : ℝ => |(Real.sign u * Real.sqrt |u|)⁻¹|
  have right : ∀ t : ℝ, 0 ≤ t → IntervalIntegrable g volume 0 t := by
    intro t ht
    refine IntervalIntegrable.congr (f := fun u : ℝ => u ^ (-(1 / 2 : ℝ))) ?_
      (intervalIntegrable_rpow' (by norm_num))
    rw [uIoc_of_le ht]
    intro u hu
    dsimp [g]
    rw [Real.sign_of_pos hu.1,one_mul,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),
      abs_of_pos hu.1,Real.sqrt_eq_rpow,Real.rpow_neg hu.1.le]
  have both : ∀ t : ℝ, IntervalIntegrable g volume 0 t := by
    intro t
    rcases le_total 0 t with h|h
    · exact right t h
    rw [IntervalIntegrable.iff_comp_neg,neg_zero]
    refine IntervalIntegrable.congr ?_ (right (-t) (neg_nonneg.mpr h))
    intro u _
    simp [g, Real.sign_neg]
  exact (both a).symm.trans (both b)

theorem caveat : Types.caveat := by
  refine ⟨sqrtReciprocal,?_⟩
  rintro I y ⟨⟨hi,_,cy,_,dy⟩,h0,y0⟩ t ht
  let k := fun r => 2 * (Real.sign (y r) * y r) * Real.sqrt |y r|
  have kn : ∀ r, 0 ≤ k r := fun r =>
    mul_nonneg (mul_nonneg zero_le_two (Real.sign_mul_nonneg _)) (Real.sqrt_nonneg _)
  have d : ∀ {J : Set ℝ}, J ⊆ I → ∀ r ∈ interior J,
      HasDerivWithinAt (fun u => y u ^ 2) (-r * k r) (interior J) r := by
    intro J sub r hr
    have h := (dy r (sub (interior_subset hr))).pow 2
    convert h.mono (interior_subset.trans sub) using 1
    dsimp [k]
    ring
  suffices y t ^ 2 ≤ 0 by
    change y t = 0
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  rcases le_total t 0 with h|h
  · have sub := hi.1.out ht h0
    have m := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t 0)
      ((cy.mono sub).pow 2) (d sub) (fun r hr =>
        mul_nonneg (neg_nonneg.mpr (interior_subset hr).2) (kn r))
    simpa [y0] using m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h
  · have sub := hi.1.out h0 ht
    have m := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t)
      ((cy.mono sub).pow 2) (d sub) (fun r hr =>
        mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (interior_subset hr).1) (kn r))
    simpa [y0] using m (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

end FourVolumes.EQ02.Clock
