import MathGenome.Internal.RiemannianGeometry01.Geo0701.SpaceCurveData
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.SpaceArcLength
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Order.MonotoneContinuity

open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

namespace Geo0701.SpaceArcLength

open SpaceCurveData
open Specs.Geo0701.SpaceArcLength

private theorem contDiffOn_squaredSpeed {I : Set ℝ} {γ : ℝ → Vec3}
    (hI : IsDifferentiationInterval I) (hγ : SmoothOn I γ) :
    ContDiffOn ℝ ∞ (fun t => dotProduct (tangent I γ t) (tangent I γ t)) I := by
  have hT : ContDiffOn ℝ ∞ (tangent I γ) I :=
    (contDiffOn_infty_iff_derivWithin (uniqueDiffOn hI)).mp hγ |>.2
  unfold dotProduct
  exact ContDiffOn.sum (fun i _ =>
    ((contDiffOn_pi.mp hT) i).mul ((contDiffOn_pi.mp hT) i))

private theorem speed_continuousOn {I : Set ℝ} {γ : ℝ → Vec3}
    (hI : IsDifferentiationInterval I) (hγ : SmoothOn I γ) :
    ContinuousOn (speed I γ) I :=
  Real.continuous_sqrt.comp_continuousOn (contDiffOn_squaredSpeed hI hγ).continuousOn

private theorem speed_contDiffOn {I : Set ℝ} {γ : ℝ → Vec3}
    (hI : IsDifferentiationInterval I) (hγ : SmoothOn I γ) (hreg : IsRegularOn I γ) :
    ContDiffOn ℝ ∞ (speed I γ) I :=
  (contDiffOn_squaredSpeed hI hγ).sqrt (fun t ht he => by
    have hp := hreg t ht
    change 0 < Real.sqrt (dotProduct (tangent I γ t) (tangent I γ t)) at hp
    rw [he, Real.sqrt_zero] at hp
    exact lt_irrefl _ hp)

private theorem intervalIntegrable_speed {I : Set ℝ} {γ : ℝ → Vec3} {a b : ℝ}
    (hI : IsDifferentiationInterval I) (hv : ContinuousOn (speed I γ) I)
    (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (speed I γ) volume a b :=
  (hv.mono (hI.1.uIcc_subset ha hb)).intervalIntegrable

theorem arcLengthEqCoordinateSub : ArcLengthEqCoordinateSub := by
  intro I γ t₀ a b hI hγ _ h₀ ha hb
  have hv := speed_continuousOn hI hγ
  exact (intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_speed hI hv h₀ hb) (intervalIntegrable_speed hI hv h₀ ha)).symm

/-- A compact subinterval containing a relative neighborhood of the specified point. -/
private theorem exists_compact_neighborhood {I : Set ℝ} {t : ℝ} (ht : t ∈ I) :
    ∃ a ∈ I, ∃ b ∈ I, t ∈ Icc a b ∧ Icc a b ∈ 𝓝[I] t := by
  have left : ∃ a ∈ I, a ≤ t ∧ Ici a ∈ 𝓝[I] t := by
    by_cases h : ∃ a ∈ I, a < t
    · obtain ⟨a, ha, hat⟩ := h
      exact ⟨a, ha, hat.le, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat)⟩
    · exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin
        (fun a ha => le_of_not_gt (fun hat => h ⟨a, ha, hat⟩))⟩
  have right : ∃ b ∈ I, t ≤ b ∧ Iic b ∈ 𝓝[I] t := by
    by_cases h : ∃ b ∈ I, t < b
    · obtain ⟨b, hb, htb⟩ := h
      exact ⟨b, hb, htb.le, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htb)⟩
    · exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin
        (fun b hb => le_of_not_gt (fun htb => h ⟨b, hb, htb⟩))⟩
  obtain ⟨a, ha, hat, hleft⟩ := left
  obtain ⟨b, hb, htb, hright⟩ := right
  exact ⟨a, ha, b, hb, ⟨hat, htb⟩, inter_mem hleft hright⟩

theorem arcCoordinateDerivative : ArcCoordinateDerivative := by
  intro I γ t₀ hI hγ _ h₀ t ht
  obtain ⟨a, ha, b, hb, htab, hnear⟩ := exists_compact_neighborhood ht
  let : Fact (t ∈ Icc a b) := ⟨htab⟩
  have hv := speed_continuousOn hI hγ
  have hvc := hv.mono (hI.1.out ha hb)
  have hd : HasDerivWithinAt (arcCoordinate I γ t₀) (speed I γ t) (Icc a b) t :=
    intervalIntegral.integral_hasDerivWithinAt_right
      (intervalIntegrable_speed hI hv h₀ ht)
      (hvc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hvc t htab)
  exact hd.mono_of_mem_nhdsWithin hnear

private theorem euclideanLength_smul (c : ℝ) (v : Vec3) :
    euclideanLength (c • v) = |c| * euclideanLength v := by
  change Real.sqrt (dotProduct (c • v) (c • v)) = |c| * Real.sqrt (dotProduct v v)
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem arcLengthParametrization : ArcLengthParametrization := by
  classical
  intro I γ t₀ hI hγ hreg h₀
  let s := arcCoordinate I γ t₀
  let J := arcLengthInterval I γ t₀
  have hsDeriv : ∀ x ∈ I, HasDerivWithinAt s (speed I γ x) I x :=
    arcCoordinateDerivative hI hγ hreg h₀
  have hsCont : ContinuousOn s I := fun x hx => (hsDeriv x hx).continuousWithinAt
  have hsMono : StrictMonoOn s I := by
    intro x hx y hy hxy
    have hsub := hI.1.out hx hy
    have hp : 0 < arcLength I γ x y :=
      intervalIntegral.integral_pos hxy ((speed_continuousOn hI hγ).mono hsub)
        (fun z hz => (hreg z (hsub (Ioc_subset_Icc_self hz))).le)
        ⟨x, left_mem_Icc.mpr hxy.le, hreg x hx⟩
    change 0 < Specs.Geo0701.SpaceCurveData.arcLength I γ x y at hp
    rw [arcLengthEqCoordinateSub hI hγ hreg h₀ hx hy] at hp
    exact sub_pos.mp hp
  have hJord : J.OrdConnected := (hI.1.isPreconnected.image s hsCont).ordConnected
  have hJ : IsDifferentiationInterval J := by
    obtain ⟨y, hy⟩ := hI.2
    obtain ⟨x, hxy, hx⟩ : ∃ x, x < y ∧ x ∈ I :=
      Eventually.exists_lt (mem_interior_iff_mem_nhds.mp hy)
    have hyI := interior_subset hy
    have hJsub : Icc (s x) (s y) ⊆ J :=
      hJord.out (mem_image_of_mem s hx) (mem_image_of_mem s hyI)
    refine ⟨hJord, ?_⟩
    apply Nonempty.mono (interior_mono hJsub)
    rw [interior_Icc]
    exact nonempty_Ioo.mpr (hsMono hx hyI hxy)
  let : I.OrdConnected := hI.1
  let : J.OrdConnected := hJord
  let e : I ≃o J := hsMono.orderIso s I
  let u : ℝ → ℝ := fun r => if hr : r ∈ J then (e.symm ⟨r, hr⟩).val else t₀
  have huVal (r : ℝ) (hr : r ∈ J) : u r = (e.symm ⟨r, hr⟩).val := dite_eq_left hr
  have huMap : MapsTo u J I := fun r hr => huVal r hr ▸ (e.symm ⟨r, hr⟩).property
  have huLeft : LeftInvOn u s I := by
    intro x hx
    rw [huVal (s x) (mem_image_of_mem s hx)]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)
  have huRight : RightInvOn u s J := by
    intro r hr
    rw [huVal r hr]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨r, hr⟩)
  have huMono : StrictMonoOn u J := by
    intro x hx y hy hxy
    rw [huVal x hx, huVal y hy]
    exact e.symm.strictMono (show (⟨x, hx⟩ : J) < ⟨y, hy⟩ from hxy)
  have huCont : ContinuousOn u J := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.toHomeomorph.continuous).congr
      (fun r => (huVal r.val r.property).symm)
  have huDeriv (r : ℝ) (hr : r ∈ J) :
      HasDerivWithinAt u (speed I γ (u r))⁻¹ J r := by
    have hp : speed I γ (u r) ≠ 0 := (hreg _ (huMap hr)).ne'
    have hd := (hsDeriv _ (huMap hr)).hasFDerivWithinAt.of_comp_of_leftInverse
      (f'symm := ContinuousLinearMap.toSpanSingleton ℝ (speed I γ (u r))⁻¹)
      ((huCont r hr).tendsto_nhdsWithin huMap) (hasFDerivWithinAt_id r J)
      (eventually_nhdsWithin_of_forall huRight)
      (by intro z; simp [hp]) hr
    simpa using hd.hasDerivWithinAt
  have huSmooth : ContDiffOn ℝ ∞ u J := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr huCont
    | succ n ih =>
      have hspeed := (contDiffOn_infty.mp (speed_contDiffOn hI hγ hreg)) n
      have hi := ((hspeed.comp ih huMap).inv (fun r hr => (hreg _ (huMap hr)).ne'))
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin (uniqueDiffOn hJ)]
      refine ⟨fun r hr => (huDeriv r hr).differentiableWithinAt, by simp, hi.congr ?_⟩
      exact fun r hr => (huDeriv r hr).derivWithin (uniqueDiffOn hJ r hr)
  refine ⟨hsMono, hJ, u, huMono, huSmooth, huMap, huLeft, huRight,
    huDeriv, hγ.comp huSmooth huMap, ?_, ?_⟩
  · intro r hr
    have hγd := (hγ.differentiableOn (by simp) _ (huMap hr)).hasDerivWithinAt
    have hd := (hγd.scomp r (huDeriv r hr) huMap).derivWithin (uniqueDiffOn hJ r hr)
    change euclideanLength (derivWithin (γ ∘ u) J r) = 1
    rw [hd, euclideanLength_smul, abs_of_pos (inv_pos.mpr (hreg _ (huMap hr)))]
    exact inv_mul_cancel₀ (hreg _ (huMap hr)).ne'
  · intro x hx
    exact (congrArg γ (huLeft hx)).symm

theorem arcLengthReparametrization : ArcLengthReparametrization := by
  intro I K γ φ a b hI hK hγ _ hφ hmap hmono ha hb hab
  have hsub : uIcc a b ⊆ K := hK.1.uIcc_subset ha hb
  have hφd (x : ℝ) (hx : x ∈ K) :
      HasDerivWithinAt φ (derivWithin φ K x) K x :=
    (hφ.differentiableOn (by simp) x hx).hasDerivWithinAt
  change (∫ x in a..b, speed K (γ ∘ φ) x) = _
  calc
    _ = ∫ x in a..b, (speed I γ ∘ φ) x * derivWithin φ K x := by
      apply intervalIntegral.integral_congr
      intro x hx
      have hγd := (hγ.differentiableOn (by simp) _ (hmap (hsub hx))).hasDerivWithinAt
      have hd := (hγd.scomp x (hφd x (hsub hx)) hmap).derivWithin (uniqueDiffOn hK x (hsub hx))
      change euclideanLength (derivWithin (γ ∘ φ) K x) = _
      rw [hd, euclideanLength_smul, abs_of_nonneg hmono.monotoneOn.derivWithin_nonneg, mul_comm]
      rfl
    _ = _ := by
      apply intervalIntegral.integral_comp_mul_deriv''
        (hφ.continuousOn.mono hsub) ?_
        ((hφ.continuousOn_derivWithin (uniqueDiffOn hK) (by simp)).mono hsub)
        ((speed_continuousOn hI hγ).mono (image_subset_iff.mpr (hmap.mono hsub subset_rfl)))
      intro x hx
      have hnx : K ∈ 𝓝 x :=
        mem_of_superset (isOpen_Ioo.mem_nhds hx) (Ioo_subset_Icc_self.trans hsub)
      exact ((hφd x (mem_of_mem_nhds hnx)).hasDerivAt hnx).hasDerivWithinAt

end Geo0701.SpaceArcLength
