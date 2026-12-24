import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtRectangle
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtFlat
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SimpleIndex
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtComplete
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.FlowInterval
noncomputable section

open Set Filter
open scoped Topology

namespace YeChenII

open RtFlowDataSpec RtFirstSpec RtCompleteSpec FlowPeriodsSpec
open RtCylDataSpec (CylinderCaps CylinderLiftOnStrip CylinderEnd CylinderInterval)
open Specs.YeChenII.FlowExist
local notation "FlowDomain" => RtFlowDataSpec.FlowDomain
open private cylinderFlowStrip from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtComplete
open private isOpen_strip periodic_int_translations from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEndChart

private theorem point_re (t v : ℝ) : (flowPoint t v).re = t := by
  simp [RtFlowDataSpec.flowPoint, Complex.add_re, Complex.mul_re]

private theorem point_im (t v : ℝ) : (flowPoint t v).im = v := by
  simp [RtFlowDataSpec.flowPoint, Complex.add_im, Complex.mul_im]

private theorem point_eta (w : ℂ) : flowPoint w.re w.im = w := by
  apply Complex.ext <;> simp [point_re, point_im]

private theorem point_shift (w : ℂ) (T δ : ℝ) :
    w - (T : ℂ) + (δ : ℂ) * Complex.I = flowPoint (w.re - T) (w.im + δ) := by
  apply Complex.ext <;> simp [point_re, point_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]

private theorem point_deriv (t v : ℝ) :
    HasDerivAt (fun u : ℝ => flowPoint u v) (1 : ℂ) t := by
  simpa [RtFlowDataSpec.flowPoint] using
    (Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.add_const ((v : ℂ) * Complex.I)

private theorem box_open (a b c d : ℝ) : IsOpen (timeStrip (Ioo a b) (Ioo c d)) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter
    (isOpen_Ioo.preimage Complex.continuous_im)

private theorem box_convex (a b c d : ℝ) : Convex ℝ (timeStrip (Ioo a b) (Ioo c d)) := by
  exact ((convex_Ioo a b).linear_preimage Complex.reCLM.toLinearMap).inter
    ((convex_Ioo c d).linear_preimage Complex.imCLM.toLinearMap)

private theorem half_subset {a b : ℝ} (hab : a < b) :
    flowHalvedInterval a b ⊆ Ioo a b := by
  intro v hv
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

private theorem cylinder_periodic_field {C : RtCylDataSpec.CylinderData}
    {upper : Bool} {a : ℝ} {b : Option ℝ} {η : ℝ}
    (he : (FlowDomain.cylinder C).omegaLift = RtEndChartSpec.strip upper a b)
    (hsub : (FlowDomain.cylinder C).omegaLift ⊆ C.heights.strip 4)
    (hper : CylinderLiftOnStrip C) :
    RtEndChartSpec.UnitPeriodicOn (RtEndChartSpec.strip upper a b)
      (flowField η (FlowDomain.cylinder C).Δ) := by
  intro z hz
  have h : (fun w => C.Δ (w + 1)) =ᶠ[𝓝 z] C.Δ :=
    Filter.eventually_of_mem ((isOpen_strip upper a b).mem_nhds hz) fun w hw => hper.2.1 w (hsub (he ▸ hw))
  have h₁ := Filter.EventuallyEq.deriv_eq h
  rw [deriv_comp_add_const] at h₁
  have h₂ := Filter.EventuallyEq.iteratedDeriv_eq 2 h
  rw [iteratedDeriv_comp_add_const] at h₂
  change iteratedDeriv 2 C.Δ (z + 1) = iteratedDeriv 2 C.Δ z at h₂
  rw [show (FlowDomain.cylinder C).Δ = C.Δ from rfl]
  simp only [RtFlowDataSpec.flowField, RtFlowDataSpec.flowTimeForm, h.eq_of_nhds, h₁, h₂]

private theorem cylinder_strip_subset {C : RtCylDataSpec.CylinderData} {m : ℝ}
    (hlo : C.heights.lower ≠ ⊤) (hhi : C.heights.upper ≠ ⊥)
    (hcaps : CylinderCaps C m) :
    (FlowDomain.cylinder C).omegaLift ⊆ C.heights.strip 4 := by
  intro z hz
  change C.truncatedHeights.lower < ((z.im + 0 : ℝ) : EReal) ∧
    ((z.im - 0 : ℝ) : EReal) < C.truncatedHeights.upper at hz
  refine ⟨?_, ?_⟩
  · cases h : C.heights.lower using EReal.rec with
    | bot => exact EReal.bot_lt_coe _
    | top => exact (hlo h).elim
    | coe e =>
      have he := (hcaps.2 .lower e h).1.1
      have hz' : C.capHeight .lower < z.im := by
        simpa [RtCylDataSpec.CylinderData.truncatedHeights, h] using hz.1
      rw [EReal.coe_lt_coe_iff]
      linarith [he]
  · cases h : C.heights.upper using EReal.rec with
    | bot => exact (hhi h).elim
    | top => exact EReal.coe_lt_top _
    | coe e =>
      have he := (hcaps.2 .upper e h).1.1
      have hz' : z.im < C.capHeight .upper := by
        simpa [RtCylDataSpec.CylinderData.truncatedHeights, h] using hz.2
      rw [EReal.coe_lt_coe_iff]
      linarith [he]

private theorem cylinder_coordinate {C : RtCylDataSpec.CylinderData} {η : ℝ}
    {upper : Bool} {a : ℝ} {b : Option ℝ}
    (hs : (FlowDomain.cylinder C).exponentialFactor = RtEndChartSpec.scale upper)
    (hp : RtEndChartSpec.UnitPeriodicOn (RtEndChartSpec.strip upper a b)
      (flowField η (FlowDomain.cylinder C).Δ)) :
    ∀ z ∈ RtEndChartSpec.strip upper a b,
      flowCoordinateField (.cylinder C) η (RtEndChartSpec.chart upper z) =
        (RtEndChartSpec.chart upper z * RtEndChartSpec.scale upper) *
          flowField η (FlowDomain.cylinder C).Δ z := by
  intro z hz
  let D := FlowDomain.cylinder C
  let q := RtEndChartSpec.chart upper
  let k := RtEndChartSpec.scale upper
  obtain ⟨_, _, _, hder, hfib⟩ := stripExponential upper a b
  have hn := (hder z).2
  have he : q (D.representative (q z)) = q z := by
    change Complex.exp (k * (Complex.log (q z) / D.exponentialFactor)) = q z
    rw [hs, mul_comm, div_mul_cancel₀ _ (right_ne_zero_of_mul hn)]
    exact Complex.exp_log (left_ne_zero_of_mul hn)
  obtain ⟨j, hj⟩ := (hfib z _).mp he.symm
  change D.exponentialFactor * q z * flowField η D.Δ (D.representative (q z)) = _
  rw [hs, hj, periodic_int_translations hp hz j, mul_comm k (q z)]

private theorem unique_forward {X : ℂ → ℂ} {F : Field} {S : Set ℂ}
    (hF : CompleteExtension S X F) {f g : ℝ → ℂ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, f t ∈ S ∧ HasDerivAt f (X (f t)) t)
    (hg : ∀ t ∈ Icc a b, g t ∈ S ∧ HasDerivAt g (X (g t)) t)
    (he : f a = g a) : EqOn f g (Icc a b) := by
  obtain ⟨_, hFs, hFsupp, ⟨W, _, hSW, hEq⟩, _, _⟩ := hF
  obtain ⟨K, hK⟩ := hFs.lipschitzWith_of_hasCompactSupport hFsupp (by simp)
  exact ODE_solution_unique_of_mem_Icc_right
    (v := fun _ => velocity F) (s := fun _ => univ) (fun _ _ => hK.lipschitzOnWith)
    (fun t ht => (hf t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (hEq (hSW (hf t (Ico_subset_Icc_self ht)).1)).symm ▸
      (hf t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun _ _ => mem_univ _)
    (fun t ht => (hg t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (hEq (hSW (hg t (Ico_subset_Icc_self ht)).1)).symm ▸
      (hg t (Ico_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun _ _ => mem_univ _) he

private theorem unique_backward {X : ℂ → ℂ} {F : Field} {S : Set ℂ}
    (hF : CompleteExtension S X F) {f g : ℝ → ℂ} {a b : ℝ}
    (hf : ∀ t ∈ Icc a b, f t ∈ S ∧ HasDerivAt f (X (f t)) t)
    (hg : ∀ t ∈ Icc a b, g t ∈ S ∧ HasDerivAt g (X (g t)) t)
    (he : f b = g b) : EqOn f g (Icc a b) := by
  obtain ⟨_, hFs, hFsupp, ⟨W, _, hSW, hEq⟩, _, _⟩ := hF
  obtain ⟨K, hK⟩ := hFs.lipschitzWith_of_hasCompactSupport hFsupp (by simp)
  exact ODE_solution_unique_of_mem_Icc_left
    (v := fun _ => velocity F) (s := fun _ => univ) (fun _ _ => hK.lipschitzOnWith)
    (fun t ht => (hf t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (hEq (hSW (hf t (Ioc_subset_Icc_self ht)).1)).symm ▸
      (hf t (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun _ _ => mem_univ _)
    (fun t ht => (hg t ht).2.continuousAt.continuousWithinAt)
    (fun t ht => (hEq (hSW (hg t (Ioc_subset_Icc_self ht)).1)).symm ▸
      (hg t (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt)
    (fun _ _ => mem_univ _) he

/-- Glue the projected initial charts to the middle by uniqueness of the
real ODE on the overlaps. The end pieces are distinguished by the sign of
the real coordinate in the initial chart. -/
private theorem projected_rectangle {D : FlowDomain} {η M a b T δ : ℝ}
    {F : Field} {Φ₀ Q P : ℂ → ℂ}
    (hM : 0 < M)
    (hQ : Q = D.project ∘ Φ₀)
    (hP : P = returnMap F (D.project ∘ flowTransversal Φ₀))
    (hF : CompleteExtension D.compactification (flowCoordinateField D η) F)
    (hret : FlowFirstReturn D η M a b T δ Φ₀ (flow F))
    (hPi : InjOn P (timeStrip (Ico 0 T) (Ioo a b)))
    (hPd : ∀ w ∈ timeStrip (Icc 0 T) (Ioo a b),
      HasDerivAt P (flowCoordinateField D η (P w)) w)
    (hQi : InjOn Q (flowClosedSquare M))
    (hQd : ∀ w ∈ flowClosedSquare M,
      Q w ∈ D.omega ∧ HasDerivAt Q (flowCoordinateField D η (Q w)) w) :
    ∃ G : ℂ → ℂ,
      (∀ w ∈ flowRectangle M a b T,
        G w ∈ D.omega ∧ HasDerivAt G (flowCoordinateField D η (G w)) w) ∧
      EqOn G P (timeStrip (Icc 0 T) (flowHalvedInterval a b)) ∧
      InjOn G (flowRectangle M a b T ∩ {w | w.re ∈ Ico 0 T}) ∧
      InjOn G (flowRectangle M a b T \ {w | w.re ∈ Ico 0 T}) ∧
      (∀ w, |w.re| < M / 16 → w.im ∈ flowHalvedInterval a b → G w = Q w) ∧
      ∀ w, |w.re - T| < M / 16 → w.im ∈ flowHalvedInterval a b →
        G w = Q (w - (T : ℂ) + (δ : ℂ) * Complex.I) := by
  let d := M / 16
  let H := flowHalvedInterval a b
  let A (w : ℂ) := w - (T : ℂ) + (δ : ℂ) * Complex.I
  let B := Q ∘ A
  have hd : 0 < d := by dsimp [d]; positivity
  have hTd : d < T := by dsimp [d]; linarith [hret.2.1]
  have hT : 0 < T := hd.trans hTd
  have hsub := half_subset hret.1.2.1
  have hvbound (v : ℝ) (hv : v ∈ H) : |v| ≤ M / 2 := by
    have hv' := hsub hv
    exact abs_le.mpr ⟨(hret.1.1.trans hv'.1).le, (hv'.2.trans hret.1.2.2.1).le⟩
  have hvshift (v : ℝ) (hv : v ∈ H) : |v + δ| ≤ M / 2 :=
    abs_le.mpr (by simpa [RtFlowDataSpec.flowTransversalHeights, neg_div] using
      (hret.2.2 v (hsub hv)).2.2.2.2.1)
  have hleft (w : ℂ) (hw : |w.re| ≤ d) (hv : w.im ∈ H) :
      w ∈ flowClosedSquare M := ⟨hw.trans (by dsimp [d]; linarith), by linarith [hvbound _ hv]⟩
  have hright (w : ℂ) (hw : |w.re - T| ≤ d) (hv : w.im ∈ H) :
      A w ∈ flowClosedSquare M := by
    rw [show A w = flowPoint (w.re - T) (w.im + δ) from point_shift w T δ]
    exact ⟨by rw [point_re]; exact hw.trans (by dsimp [d]; linarith),
      by rw [point_im]; linarith [hvshift _ hv]⟩
  have hAd (w : ℂ) : HasDerivAt A 1 w := ((hasDerivAt_id w).sub_const _).add_const _
  have hBd (w : ℂ) (hw : |w.re - T| ≤ d) (hv : w.im ∈ H) :
      B w ∈ D.omega ∧ HasDerivAt B (flowCoordinateField D η (B w)) w :=
    ⟨(hQd _ (hright w hw hv)).1, by
      simpa [B] using (hQd _ (hright w hw hv)).2.comp w (hAd w)⟩
  have hPm (w : ℂ) (ht : w.re ∈ Icc 0 T) (hv : w.im ∈ H) : P w ∈ D.omega := by
    rw [hP]
    exact (hret.2.2 w.im (hsub hv)).2.1 ht
  have hP0 (v : ℝ) (hv : v ∈ H) : P (flowPoint 0 v) = Q (flowPoint 0 v) := by
    rw [hP, hQ]
    simpa [returnMap, point_re, point_im, Function.comp_def, RtFlowDataSpec.flowTransversal] using
      (hret.2.2 v (hsub hv)).1
  have hPT (v : ℝ) (hv : v ∈ H) : P (flowPoint T v) = B (flowPoint T v) := by
    rw [hP]
    simp only [B, hQ]
    simpa [returnMap, point_re, point_im, A, point_shift, Function.comp_def,
      RtFlowDataSpec.flowTransversal] using (hret.2.2 v (hsub hv)).2.2.2.2.2
  have hm : D.omega ⊆ D.compactification := by
    intro z hz
    exact Or.inl (Or.inl hz)
  have hPpath (v : ℝ) (hv : v ∈ H) (u : ℝ) (hu : u ∈ Icc 0 T) :
      P (flowPoint u v) ∈ D.compactification ∧
      HasDerivAt (fun t => P (flowPoint t v))
        (flowCoordinateField D η (P (flowPoint u v))) u := by
    refine ⟨hm (hPm _ (by simpa only [point_re]) (by simpa only [point_im])), ?_⟩
    simpa only [one_smul, Function.comp_def] using
      (hPd (flowPoint u v) (by exact ⟨by simpa only [point_re], by simpa only [point_im] using hsub hv⟩)).scomp
        u (point_deriv u v)
  have hPQ (w : ℂ) (ht : w.re ∈ Icc 0 d) (hv : w.im ∈ H) : P w = Q w := by
    have he := unique_forward hF
      (fun u (hu : u ∈ Icc 0 d) => hPpath w.im hv u ⟨hu.1, hu.2.trans hTd.le⟩)
      (fun u (hu : u ∈ Icc 0 d) => by
        have hh := hQd _ (hleft (flowPoint u w.im)
          (by simpa [point_re, abs_of_nonneg hu.1] using hu.2) (by simpa only [point_im]))
        refine ⟨hm hh.1, ?_⟩
        simpa only [one_smul, Function.comp_def] using (hh.2.scomp u (point_deriv u w.im)))
      (hP0 w.im hv)
    simpa only [point_eta] using he ht
  have hPB (w : ℂ) (ht : w.re ∈ Icc (T - d) T) (hv : w.im ∈ H) : P w = B w := by
    have he := unique_backward hF
      (fun u (hu : u ∈ Icc (T - d) T) => hPpath w.im hv u
        ⟨(sub_nonneg.mpr hTd.le).trans hu.1, hu.2⟩)
      (fun u (hu : u ∈ Icc (T - d) T) => by
        have hh := hBd (flowPoint u w.im)
          (by rw [point_re]; exact abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
          (by simpa only [point_im])
        refine ⟨hm hh.1, ?_⟩
        simpa only [one_smul, Function.comp_def] using (hh.2.scomp u (point_deriv u w.im)))
      (hPT w.im hv)
    simpa only [point_eta] using he ht
  let G (w : ℂ) := if w.re < 0 then Q w else if T ≤ w.re then B w else P w
  have hp (w : ℂ) (ht : w.re ∈ Icc 0 T) (hv : w.im ∈ H) : G w = P w := by
    by_cases h : T ≤ w.re
    · have he : w.re = T := le_antisymm ht.2 h
      have hh : w.re ∈ Icc (T - d) T := ⟨by rw [he]; linarith, ht.2⟩
      simp [G, not_lt.mpr ht.1, h, hPB w hh hv]
    · simp [G, not_lt.mpr ht.1, h]
  have hl (w : ℂ) (ht : |w.re| < d) (hv : w.im ∈ H) : G w = Q w := by
    by_cases h : w.re < 0
    · simp [G, h]
    · have hw : w.re ∈ Icc 0 d := ⟨le_of_not_gt h, (abs_lt.mp ht).2.le⟩
      rw [hp w ⟨hw.1, hw.2.trans hTd.le⟩ hv, hPQ w hw hv]
  have hr (w : ℂ) (ht : |w.re - T| < d) (hv : w.im ∈ H) : G w = B w := by
    have hh := abs_lt.mp ht
    have hw : 0 ≤ w.re := by linarith
    by_cases h : T ≤ w.re
    · simp [G, not_lt.mpr hw, h]
    · rw [hp w ⟨hw, (le_of_not_ge h)⟩ hv]
      exact hPB w ⟨by linarith, le_of_not_ge h⟩ hv
  refine ⟨G, ?_, fun w hw => hp w hw.1 hw.2, ?_, ?_, hl, hr⟩
  · intro w hw
    by_cases h₀ : w.re ≤ 0
    · have ht : |w.re| < d := abs_lt.mpr ⟨hw.1.1, by linarith⟩
      have hEq : G =ᶠ[𝓝 w] Q :=
        Filter.eventually_of_mem
          ((box_open (-d) d _ _).mem_nhds
            (show w ∈ timeStrip (Ioo (-d) d) H from ⟨abs_lt.mp ht, hw.2⟩))
          (fun z hz => hl z (abs_lt.mpr hz.1) hz.2)
      exact ⟨hEq.eq_of_nhds ▸ (hQd _ (hleft _ ht.le hw.2)).1,
        hEq.eq_of_nhds ▸ (hQd _ (hleft _ ht.le hw.2)).2.congr_of_eventuallyEq hEq⟩
    by_cases h₁ : T ≤ w.re
    · have ht : |w.re - T| < d := abs_lt.mpr ⟨by linarith, by linarith [show w.re < T + d from hw.1.2]⟩
      have hEq : G =ᶠ[𝓝 w] B :=
        Filter.eventually_of_mem
          ((box_open (T - d) (T + d) _ _).mem_nhds
            (show w ∈ timeStrip (Ioo (T - d) (T + d)) H from
              ⟨⟨by linarith [(abs_lt.mp ht).1], by linarith [(abs_lt.mp ht).2]⟩, hw.2⟩))
          (fun z hz => hr z (abs_lt.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩) hz.2)
      exact ⟨hEq.eq_of_nhds ▸ (hBd _ ht.le hw.2).1,
        hEq.eq_of_nhds ▸ (hBd _ ht.le hw.2).2.congr_of_eventuallyEq hEq⟩
    · have ht : w.re ∈ Ioo 0 T := ⟨lt_of_not_ge h₀, lt_of_not_ge h₁⟩
      have hEq : G =ᶠ[𝓝 w] P :=
        Filter.eventually_of_mem
          ((box_open 0 T _ _).mem_nhds (show w ∈ timeStrip (Ioo 0 T) H from ⟨ht, hw.2⟩))
          fun z hz => hp z (Ioo_subset_Icc_self hz.1) hz.2
      have hcc := Ioo_subset_Icc_self ht
      exact ⟨hEq.eq_of_nhds ▸ hPm w hcc hw.2,
        hEq.eq_of_nhds ▸ (hPd w ⟨hcc, hsub hw.2⟩).congr_of_eventuallyEq hEq⟩
  · intro x hx y hy he
    rw [hp x (Ico_subset_Icc_self hx.2) hx.1.2, hp y (Ico_subset_Icc_self hy.2) hy.1.2] at he
    exact hPi ⟨hx.2, hsub hx.1.2⟩ ⟨hy.2, hsub hy.1.2⟩ he
  · have hout (w : ℂ) (hw : w ∈ flowRectangle M a b T \ {w | w.re ∈ Ico 0 T}) :
        ∃ z ∈ flowClosedSquare M, G w = Q z ∧
          (w.re < 0 ∧ z = w ∨ T ≤ w.re ∧ z = A w) := by
      by_cases ht : w.re < 0
      · have hh : |w.re| < d := abs_lt.mpr ⟨hw.1.1.1, ht.trans hd⟩
        exact ⟨w, hleft w hh.le hw.1.2, hl w hh hw.1.2, Or.inl ⟨ht, rfl⟩⟩
      · have ht' : T ≤ w.re := le_of_not_gt fun h => hw.2 ⟨le_of_not_gt ht, h⟩
        have hh : |w.re - T| < d := abs_lt.mpr ⟨by linarith, by linarith [show w.re < T + d from hw.1.1.2]⟩
        exact ⟨A w, hright w hh.le hw.1.2, hr w hh hw.1.2, Or.inr ⟨ht', rfl⟩⟩
    intro x hx y hy he
    obtain ⟨z, hz, ez, hz'⟩ := hout x hx
    obtain ⟨w, hw, ew, hw'⟩ := hout y hy
    have hzw := hQi hz hw (ez.symm.trans (he.trans ew))
    rcases hz' with ⟨hx', rfl⟩ | ⟨hx', rfl⟩ <;>
      rcases hw' with ⟨hy', rfl⟩ | ⟨hy', rfl⟩
    · exact hzw
    · have := congrArg Complex.re hzw
      simp only [A, point_shift, point_re] at this
      linarith
    · have := congrArg Complex.re hzw
      simp only [A, point_shift, point_re] at this
      linarith
    · dsimp [A] at hzw; linear_combination hzw

private theorem chart_difference {upper : Bool} {U : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsPreconnected U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (he : EqOn (RtEndChartSpec.chart upper ∘ f) (RtEndChartSpec.chart upper ∘ g) U) :
    ∃ j : ℤ, ∀ z ∈ U, f z = g z + (j : ℂ) := by
  have hfib := (stripExponential upper 0 none).2.2.2.2
  have hm : MapsTo (fun z => f z - g z) U (range ((↑) : ℤ → ℂ)) := by
    intro z hz
    obtain ⟨j, hj⟩ := (hfib (g z) (f z)).mp (he hz).symm
    exact ⟨j, by change (j : ℂ) = f z - g z; rw [hj]; ring⟩
  obtain ⟨j, hj⟩ := hm hz₀
  refine ⟨j, fun z hz => ?_⟩
  have hdiff : f z - g z = (j : ℂ) := (hU.constant_of_mapsTo
    Complex.isometry_intCast.isEmbedding.isInducing.isDiscrete_range
    (hf.sub hg) hm hz hz₀).trans hj.symm
  linear_combination hdiff

private theorem chart_translation (upper : Bool) (z : ℂ) (j : ℤ) :
    RtEndChartSpec.chart upper (z + (j : ℂ)) = RtEndChartSpec.chart upper z :=
  ((stripExponential upper 0 none).2.2.2.2 z _ |>.mpr ⟨j, rfl⟩).symm

/-- Normalize the lift at one point on the left. Connectedness makes the
difference of two lifts constant on each end rectangle. -/
private theorem chart_lift_rectangle {C : RtCylDataSpec.CylinderData} {η M a b T δ : ℝ}
    (hM : 0 < M) (hab : a < b) (hT : M / 2 ≤ T)
    {upper : Bool} {a' : ℝ} {b' : Option ℝ}
    (hstrip : (FlowDomain.cylinder C).omegaLift = RtEndChartSpec.strip upper a' b')
    (hs : (FlowDomain.cylinder C).exponentialFactor = RtEndChartSpec.scale upper)
    (hper : RtEndChartSpec.UnitPeriodicOn (RtEndChartSpec.strip upper a' b')
      (flowField η (FlowDomain.cylinder C).Δ))
    {U : Set ℂ} {Φ₀ G : ℂ → ℂ}
    (hUm : MapsTo Φ₀ U (FlowDomain.cylinder C).omegaLift)
    (hUc : ContinuousOn Φ₀ U)
    (hG : ∀ w ∈ flowRectangle M a b T,
      G w ∈ (FlowDomain.cylinder C).omega ∧
      HasDerivAt G (flowCoordinateField (.cylinder C) η (G w)) w)
    (hl : ∀ w, |w.re| < M / 16 → w.im ∈ flowHalvedInterval a b →
      G w = (FlowDomain.cylinder C).project (Φ₀ w))
    (hr : ∀ w, |w.re - T| < M / 16 → w.im ∈ flowHalvedInterval a b →
      G w = (FlowDomain.cylinder C).project (Φ₀ (w - (T : ℂ) + (δ : ℂ) * Complex.I)))
    (hUl : ∀ w, |w.re| < M / 16 → w.im ∈ flowHalvedInterval a b → w ∈ U)
    (hUr : ∀ w, |w.re - T| < M / 16 → w.im ∈ flowHalvedInterval a b →
      w - (T : ℂ) + (δ : ℂ) * Complex.I ∈ U) :
    ∃ (J : ℤ) (Φ : ℂ → ℂ),
      MapsTo Φ (flowRectangle M a b T) (FlowDomain.cylinder C).omegaLift ∧
      (∀ w ∈ flowRectangle M a b T, HasDerivAt Φ (flowField η C.Δ (Φ w)) w) ∧
      EqOn ((FlowDomain.cylinder C).project ∘ Φ) G (flowRectangle M a b T) ∧
      (∀ w, |w.re| < M / 16 → w.im ∈ flowHalvedInterval a b → Φ w = Φ₀ w) ∧
      ∀ w, |w.re - T| < M / 16 → w.im ∈ flowHalvedInterval a b →
        Φ w = Φ₀ (w - (T : ℂ) + (δ : ℂ) * Complex.I) + (J : ℂ) := by
  let D := FlowDomain.cylinder C
  let d := M / 16
  let H := flowHalvedInterval a b
  let R := flowRectangle M a b T
  let L := timeStrip (Ioo (-d) d) H
  let B := timeStrip (Ioo (T - d) (T + d)) H
  let A (w : ℂ) := w - (T : ℂ) + (δ : ℂ) * Complex.I
  let q := RtEndChartSpec.chart upper
  let v := (a + b) / 2
  have hv : v ∈ H := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
  have hd : 0 < d := by dsimp [d]; positivity
  have ht : 0 < T := by linarith
  have hL : L ⊆ R := fun z hz => ⟨⟨hz.1.1, by
    change z.re < T + d
    linarith [show z.re < d from hz.1.2]⟩, hz.2⟩
  have hB : B ⊆ R := fun z hz => ⟨⟨by
    change -d < z.re
    linarith [show T - d < z.re from hz.1.1], hz.1.2⟩, hz.2⟩
  have hl₀ : flowPoint 0 v ∈ L := ⟨by simp [point_re, hd], by simpa only [point_im]⟩
  have hr₀ : flowPoint T v ∈ B := ⟨by
    simp [point_re, hd], by simpa only [point_im]⟩
  have hq : D.project = q := by
    funext z
    change Complex.exp (D.exponentialFactor * z) = _
    rw [hs]
    rfl
  obtain ⟨hqmap, _, _, hqder, _⟩ := stripExponential upper a' b'
  have hGmap : MapsTo G R (RtEndChartSpec.chartDomain a' b') := by
    intro z hz
    obtain ⟨w, hw, he⟩ := (hG z hz).1
    rw [← he, hq]
    exact hqmap (hstrip ▸ hw)
  have hGd : DifferentiableOn ℂ G R :=
    fun z hz => (hG z hz).2.differentiableAt.differentiableWithinAt
  obtain ⟨Φ, hΦd, hΦm, hΦe, hΦ₀, _⟩ :=
    flatHolomorphicLift upper a' b' R G (box_open _ _ _ _) (box_convex _ _ _ _)
      hGd hGmap _ (hL hl₀) (Φ₀ (flowPoint 0 v))
      (hstrip ▸ hUm (hUl _ (abs_lt.mpr hl₀.1) hl₀.2))
      (by change q _ = _; rw [← hq, hl _ (abs_lt.mpr hl₀.1) hl₀.2])
  have hΦl : ∀ w, |w.re| < d → w.im ∈ H → Φ w = Φ₀ w := by
    obtain ⟨j, hj⟩ := chart_difference (box_convex (-d) d _ _).isPreconnected hl₀
      (hΦd.continuousOn.mono hL)
      (hUc.mono fun z hz => hUl z (abs_lt.mpr hz.1) hz.2)
      (fun z hz => (hΦe (hL hz)).trans (by change G z = q _; rw [← hq]; exact hl z (abs_lt.mpr hz.1) hz.2))
    have hzero : (j : ℂ) = 0 := by linear_combination (hj _ hl₀).symm + hΦ₀
    intro z hz hv
    rw [hj z ⟨abs_lt.mp hz, hv⟩, hzero, add_zero]
  obtain ⟨J, hJ⟩ := chart_difference (box_convex (T - d) (T + d) _ _).isPreconnected hr₀
    (hΦd.continuousOn.mono hB)
    (hUc.comp (by fun_prop) (fun z hz =>
      hUr z (abs_lt.mpr ⟨by dsimp [d] at *; linarith [show T - M / 16 < z.re from hz.1.1],
        by dsimp [d] at *; linarith [show z.re < T + M / 16 from hz.1.2]⟩) hz.2))
    (fun z hz => (hΦe (hB hz)).trans (by
      change G z = q _
      rw [← hq]
      exact hr z (abs_lt.mpr ⟨by dsimp [d] at *; linarith [show T - M / 16 < z.re from hz.1.1],
        by dsimp [d] at *; linarith [show z.re < T + M / 16 from hz.1.2]⟩) hz.2))
  refine ⟨J, Φ, fun z hz => hstrip.symm ▸ hΦm hz, ?_, hq.symm ▸ hΦe, hΦl, ?_⟩
  · intro z hz
    have hn := (hqder (Φ z)).2
    have hdz := (hΦd z hz).differentiableAt ((box_open _ _ _ _).mem_nhds hz)
    have hc := ((hqder (Φ z)).1.hasDerivAt.comp z hdz.hasDerivAt).congr_of_eventuallyEq
      (Filter.eventually_of_mem ((box_open _ _ _ _).mem_nhds hz) fun w hw => (hΦe hw).symm)
    have he := hc.unique (hG z hz).2
    have hval : G z = RtEndChartSpec.chart upper (Φ z) := (hΦe hz).symm
    rw [hval, cylinder_coordinate hs hper _ (hΦm hz)] at he
    exact (mul_left_cancel₀ hn he) ▸ hdz.hasDerivAt
  · intro z hz hv
    change |z.re - T| < d at hz
    exact hJ z ⟨⟨by linarith [(abs_lt.mp hz).1], by linarith [(abs_lt.mp hz).2]⟩, hv⟩


section Winding
open unitInterval

/-- Close the projected return arc by the intervening part of the transversal.
When the two heights agree, use the return arc alone. -/
private theorem return_shift_bound {upper : Bool} {T v δ : ℝ} {J : ℤ}
    {A B : ℝ → ℂ}
    (hT : 0 < T)
    (hA : ContinuousOn A (Icc 0 T))
    (hB : ContinuousOn B (Icc (min v (v + δ)) (max v (v + δ))))
    (hD : DifferentiableOn ℝ (RtEndChartSpec.chart upper ∘ A) (Ioo 0 T))
    (hi : InjOn (RtEndChartSpec.chart upper ∘ A) (Ico 0 T))
    (hj : InjOn (RtEndChartSpec.chart upper ∘ B)
      (Icc (min v (v + δ)) (max v (v + δ))))
    (hdis : ∀ t ∈ Ioo 0 T, ∀ y ∈ Icc (min v (v + δ)) (max v (v + δ)),
      RtEndChartSpec.chart upper (A t) ≠ RtEndChartSpec.chart upper (B y))
    (h₀ : A 0 = B v) (h₁ : A T = B (v + δ) + (J : ℂ)) : |J| ≤ 1 := by
  let q := RtEndChartSpec.chart upper
  let k := RtEndChartSpec.scale upper
  let e : ℝ := if δ = 0 then 1 else 1 / 2
  let τ (s : ℝ) := s * (T / e)
  let y (s : ℝ) := v + (1 - s) * (δ / (1 - e))
  let L (s : ℝ) := if s ≤ e then A (τ s) else B (y s) + (J : ℂ)
  have he : 0 < e ∧ e ≤ 1 := by dsimp [e]; split <;> norm_num
  have hTe : 0 < T / e := div_pos hT he.1
  have hτ₀ : τ 0 = 0 := zero_mul _
  have hτ₁ : τ e = T := by dsimp [τ]; field_simp [he.1.ne']
  have hτ (s : ℝ) (hs : s ∈ Icc 0 e) : τ s ∈ Icc 0 T :=
    ⟨mul_nonneg hs.1 hTe.le, hτ₁ ▸ mul_le_mul_of_nonneg_right hs.2 hTe.le⟩
  have hτi : Function.Injective τ := fun _ _ h => mul_right_cancel₀ hTe.ne' h
  have hτlt (s : ℝ) (hs : s ∈ Ico 0 e) : τ s ∈ Ico 0 T :=
    ⟨mul_nonneg hs.1 hTe.le, hτ₁ ▸ mul_lt_mul_of_pos_right hs.2 hTe⟩
  have hy₁ : y 1 = v := by simp [y]
  have hne (s : ℝ) (hs : e < s) (hs' : s ≤ 1) : δ ≠ 0 := by
    intro h
    have : e = 1 := by simp [e, h]
    linarith
  have hy₀ (h : δ ≠ 0) : y e = v + δ := by
    norm_num [y, e, h]
    ring
  have hy (s : ℝ) (hs : s ∈ Icc e 1) :
      y s ∈ Icc (min v (v + δ)) (max v (v + δ)) := by
    by_cases hh : δ = 0
    · simp [y, hh]
    · have he' : 0 < 1 - e := by norm_num [e, hh]
      have hα : (1 - s) / (1 - e) ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hs.2) he'.le, (div_le_one he').mpr (by linarith [hs.1])⟩
      let α := (1 - s) / (1 - e)
      have hEq : y s = v + α * δ := by dsimp [y, α]; ring
      rw [hEq]
      rcases le_total 0 δ with hδ | hδ
      · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        exact ⟨by nlinarith [hα.1, hα.2], by nlinarith [hα.1, hα.2]⟩
      · rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        exact ⟨by nlinarith [hα.1, hα.2], by nlinarith [hα.1, hα.2]⟩
  have hyi (h : δ ≠ 0) : Function.Injective y := by
    have hq' : δ / (1 - e) ≠ 0 := div_ne_zero h (by norm_num [e, h])
    intro s t ht
    have hh : 1 - s = 1 - t := mul_right_cancel₀ hq' (add_left_cancel ht)
    linarith
  have hLc : Continuous (fun s : I => L s) := by
    apply continuous_if_le continuous_subtype_val continuous_const
    · apply hA.comp (by dsimp [τ]; fun_prop)
      exact fun s hs => hτ s ⟨s.2.1, hs⟩
    · apply ContinuousOn.add_const
      apply hB.comp (by dsimp [y]; fun_prop)
      exact fun s hs => hy s ⟨hs, s.2.2⟩
    · intro s hs
      change (s : ℝ) = e at hs
      by_cases hh : δ = 0
      · rw [hs, hτ₁, h₁]
        simp [y, hh]
      · rw [hs, hτ₁, h₁, hy₀ hh]
  have hL₀ : L 0 = B v := by simp [L, he.1.le, hτ₀, h₀]
  have hL₁ : L 1 = B v + (J : ℂ) := by
    by_cases hh : δ = 0
    · have : e = 1 := by norm_num [e, hh]
      have : τ 1 = T := by simpa only [‹e = 1›] using hτ₁
      simp [L, ‹e = 1›, this, h₁, hh]
    · have hn : ¬ 1 ≤ e := by norm_num [e, hh]
      simp [L, hn, hy₁]
  have hqcont : Continuous q := by
    exact Complex.continuous_exp.comp (continuous_const.mul continuous_id)
  let γ : WindingSpec.Loop ℂ :=
    ⟨⟨fun s => q (L s), hqcont.comp hLc⟩, by
      change q (L 1) = q (L 0)
      rw [hL₁, hL₀]
      exact chart_translation upper _ _⟩
  have hJordan : SimpleIndexSpec.IsJordanLoop γ := by
    have core : ∀ (s t : I), (s : ℝ) ≤ t → q (L s) = q (L t) →
        s = t ∨ (s = 0 ∧ t = 1) := by
      intro s t hst hp
      change RtEndChartSpec.chart upper (L s) = RtEndChartSpec.chart upper (L t) at hp
      by_cases ht : (t : ℝ) ≤ e
      · have hs := hst.trans ht
        simp only [L, ite_eq_left hs, ite_eq_left ht] at hp
        by_cases hte : (t : ℝ) = e
        · by_cases hse : (s : ℝ) = e
          · exact Or.inl (Subtype.ext (hse.trans hte.symm))
          have hs' := lt_of_le_of_ne hs hse
          rw [hte, hτ₁, h₁, chart_translation upper] at hp
          by_cases hs₀ : (s : ℝ) = 0
          · rw [hs₀, hτ₀, h₀] at hp
            have heq := hj (show v ∈ Icc (min v (v + δ)) (max v (v + δ)) from
                ⟨min_le_left _ _, le_max_left _ _⟩)
              (show v + δ ∈ Icc (min v (v + δ)) (max v (v + δ)) from
                ⟨min_le_right _ _, le_max_right _ _⟩) hp
            have hδ : δ = 0 := by linarith
            exact Or.inr ⟨Subtype.ext hs₀, Subtype.ext (hte.trans (by simp [e, hδ]))⟩
          · have hs'' : τ s ∈ Ioo 0 T :=
              ⟨mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs₀)) hTe, (hτlt s ⟨s.2.1, hs'⟩).2⟩
            have hm : v + δ ∈ Icc (min v (v + δ)) (max v (v + δ)) :=
              ⟨min_le_right _ _, le_max_right _ _⟩
            exact (hdis _ hs'' _ hm hp).elim
        · have ht' := lt_of_le_of_ne ht hte
          exact Or.inl (Subtype.ext (hτi (hi (hτlt s ⟨s.2.1, hst.trans_lt ht'⟩)
            (hτlt t ⟨t.2.1, ht'⟩) hp)))
      · have ht' := lt_of_not_ge ht
        have hd := hne t ht' t.2.2
        by_cases hs : (s : ℝ) ≤ e
        · simp only [L, ite_eq_left hs, ite_eq_right ht, chart_translation] at hp
          by_cases hse : (s : ℝ) = e
          · rw [hse, hτ₁, h₁, chart_translation upper] at hp
            have heq := hj (hy e ⟨le_rfl, he.2⟩) (hy t ⟨ht'.le, t.2.2⟩)
              (by rw [hy₀ hd]; exact hp)
            exact (ht'.ne' (hyi hd heq).symm).elim
          by_cases hs₀ : (s : ℝ) = 0
          · rw [hs₀, hτ₀, h₀] at hp
            have heq := hj (hy t ⟨ht'.le, t.2.2⟩) (hy 1 ⟨he.2, le_rfl⟩)
              (by rw [hy₁]; exact hp.symm)
            exact Or.inr ⟨Subtype.ext hs₀, Subtype.ext (hyi hd heq)⟩
          · have hs' := lt_of_le_of_ne hs hse
            exact (hdis _ ⟨mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs₀)) hTe,
              (hτlt s ⟨s.2.1, hs'⟩).2⟩ _ (hy t ⟨ht'.le, t.2.2⟩) hp).elim
        · simp only [L, ite_eq_right hs, ite_eq_right ht, chart_translation] at hp
          exact Or.inl (Subtype.ext (hyi hd
            (hj (hy s ⟨(lt_of_not_ge hs).le, s.2.2⟩) (hy t ⟨ht'.le, t.2.2⟩) hp)))
    intro s t hh
    rcases le_total (s : ℝ) (t : ℝ) with h | h
    · exact (core s t h hh).elim Or.inl (fun h' => Or.inr (Or.inl h'))
    · exact (core t s h hh.symm).elim (fun h' => Or.inl h'.symm)
        (fun h' => Or.inr (Or.inr ⟨h'.2, h'.1⟩))
  have hreg : SimpleIndexSpec.HasRegularPoint γ := by
    let f (s : ℝ) := q (A (τ s))
    have hf (s : ℝ) (hs : s ∈ Ioo 0 e) : DifferentiableAt ℝ f s := by
      have ht : τ s ∈ Ioo 0 T :=
        ⟨mul_pos hs.1 hTe, (hτlt s ⟨hs.1.le, hs.2⟩).2⟩
      exact (hD _ ht).differentiableAt (isOpen_Ioo.mem_nhds ht) |>.comp s (by dsimp [τ]; fun_prop)
    have hn : ∃ s ∈ Ioo (0 : ℝ) e, deriv f s ≠ 0 := by
      by_contra! h
      have hx : e / 3 ∈ Ioo 0 e := ⟨by linarith [he.1], by linarith [he.1]⟩
      have hy' : e / 2 ∈ Ioo 0 e := ⟨by linarith [he.1], by linarith [he.1]⟩
      have heq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo 0 e).isPreconnected
        (fun s hs => (hf s hs).differentiableWithinAt) h hx hy'
      have h' := hτi (hi (hτlt _ ⟨hx.1.le, hx.2⟩) (hτlt _ ⟨hy'.1.le, hy'.2⟩) heq)
      linarith [he.1]
    obtain ⟨s, hs, hn⟩ := hn
    refine ⟨s, ⟨hs.1, hs.2.trans_le he.2⟩, q ∘ L, deriv f s, hn, ?_, fun _ => rfl⟩
    exact (hf s hs).hasDerivAt.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hs.2) fun t ht => by
        change q (L t) = f t
        have hL : L t = A (τ t) := by simp [L, le_of_lt (show t < e from ht)]
        rw [hL])
  have hav : WindingSpec.Avoids γ 0 := fun s => Complex.exp_ne_zero _
  let Lc : C(I, ℂ) := ⟨fun s => k * L s, continuous_const.mul hLc⟩
  have hw := windingNumber_lift γ 0 hav Lc (fun s => by simp [Lc, γ, q, k, RtEndChartSpec.chart])
  obtain ⟨j, hj, hwind⟩ := simpleLoopWinding γ hJordan hreg
  have hb : |WindingSpec.windingNumber γ 0 hav| ≤ 1 := by
    rcases hwind 0 hav with h | h
    · simp [h]
    · rcases hj with rfl | rfl <;> simp [h]
  change k * L 1 - k * L 0 = _ at hw
  rw [hL₁, hL₀] at hw
  have hk : k = WindingSpec.period ∨ k = -WindingSpec.period := by
    cases upper <;> simp [k, RtEndChartSpec.scale, WindingSpec.period, mul_comm]
  have hp : WindingSpec.period ≠ 0 := by
    unfold WindingSpec.period
    exact mul_ne_zero (by exact_mod_cast mul_ne_zero two_ne_zero Real.pi_ne_zero) Complex.I_ne_zero
  rcases hk with hk | hk
  · have hmul : (J : ℂ) * WindingSpec.period =
        (WindingSpec.windingNumber γ 0 hav : ℂ) * WindingSpec.period := by
      rw [hk] at hw
      linear_combination hw
    have heq : J = WindingSpec.windingNumber γ 0 hav := by exact_mod_cast mul_right_cancel₀ hp hmul
    simpa [heq] using hb
  · have hmul : (- (J : ℂ)) * WindingSpec.period =
        (WindingSpec.windingNumber γ 0 hav : ℂ) * WindingSpec.period := by
      rw [hk] at hw
      linear_combination hw
    have heq : -J = WindingSpec.windingNumber γ 0 hav := by exact_mod_cast mul_right_cancel₀ hp hmul
    simpa [← heq] using hb


end Winding

private theorem extend_return_rectangle {D : FlowDomain} {η M a b T δ : ℝ}
    {σ : ℂ} {p inv : ℂ → ℂ} {U : Set ℂ} {F : Field}
    (hdata : match D with
      | .disk .. => True
      | .cylinder C =>
        C.heights.lower ≠ ⊤ ∧ C.heights.upper ≠ ⊥ ∧
        (∃ s : CylinderEnd, ∃ y : ℝ, C.heights.endpoint s = (y : EReal)) ∧
        C.truncatedHeights.lower < ((0 : ℝ) : EReal) ∧
        ((0 : ℝ) : EReal) < C.truncatedHeights.upper ∧
        (∃ m : ℝ, CylinderCaps C m) ∧ CylinderLiftOnStrip C)
    (hinit : FlowInitialSquare D η M σ p U inv)
    (hF : CompleteExtension D.compactification (flowCoordinateField D η) F)
    (hret : FlowFirstReturn D η M a b T δ (flowInitialChart σ inv) (flow F))
    (hPi : InjOn (returnMap F (D.project ∘ flowTransversal (flowInitialChart σ inv)))
      (timeStrip (Ico 0 T) (Ioo a b)))
    (hPd : ∀ w ∈ timeStrip (Icc 0 T) (Ioo a b),
      HasDerivAt (returnMap F (D.project ∘ flowTransversal (flowInitialChart σ inv)))
        (flowCoordinateField D η (returnMap F (D.project ∘
          flowTransversal (flowInitialChart σ inv)) w)) w) :
    ∃ (J : ℤ) (Φ : ℂ → ℂ),
      FlowExtendedRectangle D η M a b T δ J (flowInitialChart σ inv) Φ (flow F) := by
  let Φ₀ := flowInitialChart σ inv
  let P := returnMap F (D.project ∘ flowTransversal Φ₀)
  let Q := D.project ∘ Φ₀
  let R := flowRectangle M a b T
  let H := flowHalvedInterval a b
  obtain ⟨hM, _, _, _, _, _, hU, hSU, _, _, _, hmap, hinj, hder⟩ := hinit
  have hT : 0 < T := by linarith [hret.2.1]
  have hab := hret.1.2.1
  have hsub := half_subset hab
  have hV (v : ℝ) (hv : v ∈ H) : |v| ≤ M / 2 := by
    have h := hsub hv
    exact abs_le.mpr ⟨(hret.1.1.trans h.1).le, (h.2.trans hret.1.2.2.1).le⟩
  have hVδ (v : ℝ) (hv : v ∈ H) : |v + δ| ≤ M / 2 :=
    abs_le.mpr (by simpa [RtFlowDataSpec.flowTransversalHeights, neg_div] using
      (hret.2.2 v (hsub hv)).2.2.2.2.1)
  have hUl (w : ℂ) (hw : |w.re| < M / 16) (hv : w.im ∈ H) : w ∈ U :=
    hSU ⟨by linarith, by linarith [hV _ hv]⟩
  have hUr (w : ℂ) (hw : |w.re - T| < M / 16) (hv : w.im ∈ H) :
      w - (T : ℂ) + (δ : ℂ) * Complex.I ∈ U := by
    rw [point_shift]
    apply hSU
    exact ⟨by rw [point_re]; linarith, by rw [point_im]; linarith [hVδ _ hv]⟩
  have hQc : ContinuousOn Φ₀ U := fun w hw => (hder w hw).1.continuousAt.continuousWithinAt
  have hRo : IsOpen R := box_open _ _ _ _
  have hQd : ∀ w ∈ flowClosedSquare M,
      Q w ∈ D.omega ∧ HasDerivAt Q (flowCoordinateField D η (Q w)) w := by
    intro w hw
    refine ⟨⟨Φ₀ w, hmap (hSU hw), rfl⟩, ?_⟩
    cases D with
    | disk W Δ => exact (hder w (hSU hw)).1
    | cylinder C =>
      obtain ⟨hlo, hhi, hfin, _, _, ⟨m, hc⟩, hp⟩ := hdata
      obtain ⟨upper, a', b', hstrip, hs⟩ := cylinderFlowStrip C hfin
      have hper := cylinder_periodic_field (η := η) hstrip (cylinder_strip_subset hlo hhi hc) hp
      have hq : (FlowDomain.cylinder C).project = RtEndChartSpec.chart upper := by
        funext z
        change Complex.exp ((FlowDomain.cylinder C).exponentialFactor * z) = _
        rw [hs]
        rfl
      change HasDerivAt ((FlowDomain.cylinder C).project ∘ Φ₀)
        (flowCoordinateField (.cylinder C) η ((FlowDomain.cylinder C).project (Φ₀ w))) w
      rw [hq, cylinder_coordinate hs hper _ (hstrip ▸ hmap (hSU hw))]
      exact ((stripExponential upper a' b').2.2.2.1 (Φ₀ w)).1.hasDerivAt.comp w (hder w (hSU hw)).1
  obtain ⟨G, hG, hGP, hGi, hGe, hGl, hGr⟩ :=
    projected_rectangle (Q := Q) (P := P) hM rfl rfl hF hret hPi hPd (hinj.mono hSU) hQd
  have hR (t v : ℝ) (ht : t ∈ Icc 0 T) (hv : v ∈ H) : flowPoint t v ∈ R := by
    have hm : 0 < M / 16 := by positivity
    exact ⟨by rw [show (flowPoint t v).re = t from point_re t v];
              exact ⟨by linarith [ht.1], by linarith [ht.2]⟩, by simpa only [point_im]⟩
  have package (J : ℤ) (Φ : ℂ → ℂ) (hm : MapsTo Φ R D.omegaLift)
      (hd : ∀ w ∈ R, HasDerivAt Φ (flowField η D.Δ (Φ w)) w)
      (hp : EqOn (D.project ∘ Φ) G R)
      (he : FlowRectangleEdges D M a b T δ J Φ₀ Φ) :
      FlowExtendedRectangle D η M a b T δ J Φ₀ Φ (flow F) := by
    refine ⟨⟨hRo, fun w hw => (hd w hw).differentiableAt⟩, hm, hd, ?_, ?_, ?_, he⟩
    · intro t ht v hv
      exact (hp (hR t v ht hv)).trans (by
        have h := hGP (show flowPoint t v ∈ timeStrip (Icc 0 T) H from
          ⟨by simpa only [point_re], by simpa only [point_im]⟩)
        simpa only [P, returnMap, Function.comp_def, point_re, point_im] using h)
    · intro x hx y hy hxy
      exact hGi hx hy ((hp hx.1).symm.trans (hxy.trans (hp hy.1)))
    · intro x hx y hy hxy
      exact hGe hx hy ((hp hx.1).symm.trans (hxy.trans (hp hy.1)))
  cases D with
  | disk W Δ =>
    refine ⟨0, G, package 0 G (fun z hz => ?_) (fun z hz => (hG z hz).2)
      (fun _ _ => rfl) ⟨rfl, hGl, ?_⟩⟩
    · obtain ⟨w, hw, he⟩ := (hG z hz).1
      exact he ▸ hw
    · simpa [Q, RtFlowDataSpec.FlowDomain.project] using hGr
  | cylinder C =>
    obtain ⟨hlo, hhi, hfin, _, _, ⟨m, hc⟩, hp⟩ := hdata
    obtain ⟨upper, a', b', hstrip, hs⟩ := cylinderFlowStrip C hfin
    have hper := cylinder_periodic_field (η := η) hstrip (cylinder_strip_subset hlo hhi hc) hp
    obtain ⟨J, Φ, hΦm, hΦd, hΦp, hΦl, hΦr⟩ :=
      chart_lift_rectangle hM hab hret.2.1 hstrip hs hper hmap hQc hG hGl hGr hUl hUr
    refine ⟨J, Φ, package J Φ hΦm hΦd hΦp ⟨?_, hΦl, hΦr⟩⟩
    let v := (a + b) / 2
    have hv : v ∈ H := ⟨by dsimp [v]; linarith, by dsimp [v]; linarith⟩
    let S := Icc (min v (v + δ)) (max v (v + δ))
    have hS : S ⊆ flowTransversalHeights M := by
      intro y hy
      exact ⟨by rw [neg_div]; exact (le_min ((abs_le.mp (hV v hv)).1) ((abs_le.mp (hVδ v hv)).1)).trans hy.1,
        hy.2.trans (max_le ((abs_le.mp (hV v hv)).2) ((abs_le.mp (hVδ v hv)).2))⟩
    have hSU' (y : ℝ) (hy : y ∈ S) : flowPoint 0 y ∈ U := by
      apply hSU
      change |(flowPoint 0 y).re| ≤ M ∧ |(flowPoint 0 y).im| ≤ M
      rw [point_re, point_im, abs_zero]
      have hy' := hS hy
      exact ⟨hM.le, abs_le.mpr ⟨by linarith [hy'.1], by linarith [hy'.2]⟩⟩
    have hq : (FlowDomain.cylinder C).project = RtEndChartSpec.chart upper := by
      funext z
      change Complex.exp ((FlowDomain.cylinder C).exponentialFactor * z) = _
      rw [hs]
      rfl
    let A (t : ℝ) := Φ (flowPoint t v)
    let B (y : ℝ) := Φ₀ (flowPoint 0 y)
    have hP' (t : ℝ) (ht : t ∈ Icc 0 T) :
        RtEndChartSpec.chart upper (A t) = P (flowPoint t v) := by
      rw [← hq]
      exact (hΦp (hR t v ht hv)).trans
        (hGP ⟨by simpa only [point_re], by simpa only [point_im]⟩)
    refine return_shift_bound (upper := upper) (A := A) (B := B) (v := v) (δ := δ) hT
      (fun t ht => ((hΦd _ (hR t v ht hv)).continuousAt.comp (f := fun u => flowPoint u v)
        (point_deriv t v).continuousAt).continuousWithinAt)
      (hQc.comp (by
        change ContinuousOn (RtFlowDataSpec.flowPoint 0) _
        unfold RtFlowDataSpec.flowPoint
        fun_prop) hSU') ?_ ?_ ?_ ?_ ?_ ?_
    · intro t ht
      have h := ((stripExponential upper a' b').2.2.2.1 (A t)).1.hasDerivAt.comp
        (flowPoint t v) (hΦd _ (hR t v (Ioo_subset_Icc_self ht) hv))
      exact (h.scomp t (point_deriv t v)).differentiableAt.differentiableWithinAt
    · intro s hs t ht he
      change RtEndChartSpec.chart upper (A s) = RtEndChartSpec.chart upper (A t) at he
      rw [hP' s (Ico_subset_Icc_self hs), hP' t (Ico_subset_Icc_self ht)] at he
      have heq := hPi ⟨by simpa only [point_re], by simpa only [point_im] using hsub hv⟩
        ⟨by simpa only [point_re], by simpa only [point_im] using hsub hv⟩ he
      simpa only [point_re] using congrArg Complex.re heq
    · intro x hx y hy he
      have he' : Q (flowPoint 0 x) = Q (flowPoint 0 y) := by
        change RtEndChartSpec.chart upper (B x) = RtEndChartSpec.chart upper (B y) at he
        simpa only [Q, Function.comp_def, hq] using he
      have heq := hinj (hSU' x hx) (hSU' y hy) he'
      simpa only [point_im] using congrArg Complex.im heq
    · intro t ht y hy he
      rw [hP' t (Ioo_subset_Icc_self ht), ← hq] at he
      apply (hret.2.2 v (hsub hv)).2.2.2.1 t ht
      exact ⟨y, hS hy, by
        simpa [P, returnMap, point_re, point_im, RtFlowDataSpec.flowTransversal, B] using he.symm⟩
    · exact hΦl _ (by simpa [point_re] using (show 0 < M / 16 by positivity)) (by simpa only [point_im])
    · simpa [A, B, point_shift, point_re, point_im] using
        hΦr (flowPoint T v) (by simpa [point_re] using (show 0 < M / 16 by positivity))
          (by simpa only [point_im] using hv)

universe u

theorem rtRectangle_conditional
    (interval : FlowIntervalSpec.flowInterval_type.{u}) :
    RtRectangleSpec.rtRectangle_type.{u} := by
  intro ι l hl D η M σ p inv U hM hinit hperiod hdata
  obtain ⟨a, b, hab, F, T, δ, hδ, h⟩ :=
    interval l D η M σ p inv U hM hinit hperiod hdata
  refine ⟨a, b, hab, F, T, δ, hδ, ?_⟩
  refine (h.and_eventually (hinit.and hdata)).mono ?_
  rintro i ⟨⟨hF, hb, hret, hPi, hPd⟩, hi, hd⟩
  exact ⟨hF, hb, hret, extend_return_rectangle hd hi.1 hF hret hPi hPd⟩

end YeChenII

universe v8_closure_332c25122af945f7_u0
theorem _root_.«YeChenII».«rtRectangle» : _root_.«YeChenII».«RtRectangleSpec».«rtRectangle_type».{v8_closure_332c25122af945f7_u0} :=
  @_root_.«YeChenII».«rtRectangle_conditional».{v8_closure_332c25122af945f7_u0} (@_root_.«YeChenII».«flowInterval».{v8_closure_332c25122af945f7_u0})
