import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C01_PRODUCT_CAUCHY
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.BoundedSeparate
import Mathlib.Analysis.Complex.Schwarz

noncomputable section
open Complex Real Filter Metric MeasureTheory
open scoped Topology
namespace FourVolumes.AN05

theorem borelOfSeparateContinuous : Expected.borelOfSeparateContinuous := by
  intro n U f ho hc
  classical
  have aux (s : Finset (Fin n)) (g : Cn n → Cn n) (hg : Continuous g)
      (hfix : ∀ j ∉ s, ∀ x, g x j = g 0 j) :
      Measurable (fun x => U.indicator f (g x)) := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      have h (x) : g x = g 0 := funext fun j => hfix j (by simp) x
      simp_rw [h]
      exact measurable_const
    | @insert j s hj ih =>
      have hm : StronglyMeasurable (fun x => g x j) :=
        ((continuous_apply j).comp hg).stronglyMeasurable
      let t := hm.approx
      let F (k : ℕ) (x : Cn n) := (g ⁻¹' U).indicator
        (fun y => U.indicator f (Function.update (g y) j (t k y))) x
      refine measurable_of_tendsto_metrizable (f := F) (fun k => ?_) ?_
      · have H : Measurable (fun p : ↥(t k).range × Cn n =>
            U.indicator f (Function.update (g p.2) j (p.1 : ℂ))) := by
          apply measurable_from_prod_countable_right
          intro v
          refine ih (fun x => Function.update (g x) j v.val) (hg.update j continuous_const) ?_
          intro i hi x
          by_cases e : i = j
          · simp [e]
          · simp [e, hfix i (by simp [e, hi]) x]
        have ht : Measurable (fun x => (⟨t k x, SimpleFunc.mem_range_self _ _⟩ :
            ↥(t k).range)) := (t k).measurable.subtype_mk
        exact (H.comp (ht.prodMk measurable_id)).indicator (ho.measurableSet.preimage hg.measurable)
      · rw [tendsto_pi_nhds]
        intro x
        by_cases hx : g x ∈ U
        · have ht : Tendsto (fun k => t k x) atTop (𝓝 (g x j)) := hm.tendsto_approx x
          have hlim := (hc _ hx j).tendsto.comp ht
          simp only [Function.comp_def, Function.update_eq_self] at hlim
          rw [Set.indicator_of_mem hx]
          refine hlim.congr' ?_
          have hu : Continuous (fun w : ℂ => Function.update (g x) j w) :=
            continuous_const.update j continuous_id
          have he := (hu.continuousAt.tendsto.comp ht).eventually
            (ho.mem_nhds (show Function.update (g x) j (g x j) ∈ U by simpa))
          filter_upwards [he] with k hk
          exact (Set.indicator_of_mem (show x ∈ g ⁻¹' U from hx) _).trans
            (Set.indicator_of_mem hk _) |>.symm
        · simp [F, hx, Set.indicator_of_notMem]
  have H := aux Finset.univ id continuous_id (by simp)
  rw [show U.domRestrict f = (fun x => U.indicator f (id x)) ∘ (Subtype.val : U → Cn n) from
    funext fun x => (Set.indicator_of_mem x.property f).symm]
  exact H.comp measurable_subtype_coe

theorem borelOfSeparate : Expected.borelOfSeparate := by
  intro n U f hs
  exact borelOfSeparateContinuous hs.1 fun a ha j => (hs.2 a ha j).continuousAt

lemma continuousOnOfBoundedSeparate {n : ℕ} {U : Set (Cn n)} {f : Cn n → ℂ}
    (hb : ∀ x ∈ U, ∃ M : ℝ, ∀ᶠ y in 𝓝 x, ‖f y‖ ≤ M)
    (hs : SeparatelyHolomorphicOn f U) : ContinuousOn f U := by
  intro a ha
  obtain ⟨M, hM⟩ := hb a ha
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp ((hs.1.eventually_mem ha).and hM)
  have step (j : Fin n) (x : Cn n) (hx : dist x a < r) :
      dist (f x) (f (Function.update x j (a j))) ≤
        (M + M) / r * dist (x j) (a j) := by
    let g := fun w : ℂ => f (Function.update x j w)
    have h (w) (hw : w ∈ ball (a j) r) :
        Function.update x j w ∈ U ∧ ‖g w‖ ≤ M := by
      apply hball
      refine (dist_pi_lt_iff hr).mpr fun i => ?_
      by_cases e : i = j
      · simpa [e] using (mem_ball.mp hw)
      · simpa [e] using (dist_pi_lt_iff hr).mp hx i
    have hd : DifferentiableOn ℂ g (ball (a j) r) := by
      intro w hw
      have d := hs.2 _ (h w hw).1 j
      simp only [Function.update_self, Function.update_idem] at d
      exact d.differentiableWithinAt
    have hm : Set.MapsTo g (ball (a j) r) (closedBall (g (a j)) (M + M)) := by
      intro w hw
      exact (dist_le_norm_add_norm _ _).trans (add_le_add (h w hw).2
        (h _ (mem_ball_self hr)).2)
    simpa [g] using dist_le_div_mul_dist_of_mapsTo_ball hd hm
      (show x j ∈ ball (a j) r from (dist_pi_lt_iff hr).mp hx j)
  have aux (s : Finset (Fin n)) (g : Cn n → Cn n) (hg : Continuous g) (ga : g a = a)
      (fix : ∀ i ∉ s, ∀ x, g x i = a i) :
      Tendsto (fun x => dist (f (g x)) (f a)) (𝓝 a) (𝓝 0) := by
    induction s using Finset.induction_on generalizing g with
    | empty =>
      have e (x) : g x = a := funext fun i => fix i (by simp) x
      simp [e]
    | @insert j s hj ih =>
      let u := fun x => Function.update (g x) j (a j)
      have hu : Tendsto (fun x => dist (f (u x)) (f a)) (𝓝 a) (𝓝 0) := by
        apply ih u (hg.update j continuous_const) (by simp [u, ga])
        intro i hi x
        by_cases e : i = j
        · simp [u, e]
        · simp [u, e, fix i (by simp [e, hi]) x]
      have ht : Tendsto (fun x => g x j) (𝓝 a) (𝓝 (a j)) := by
        simpa [Function.comp_def, ga] using ((continuous_apply j).comp hg).tendsto a
      have hd := ((tendsto_iff_dist_tendsto_zero.mp ht).const_mul ((M + M) / r)).add hu
      rw [mul_zero, zero_add] at hd
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
        (Eventually.of_forall fun _ => dist_nonneg) ?_
      filter_upwards [(hg.tendsto a).eventually (ball_mem_nhds (g a) hr)] with x hx
      rw [ga] at hx
      exact (dist_triangle _ (f (u x)) _).trans (add_le_add_left (step j _ hx) _)
  exact (show ContinuousAt f a from tendsto_iff_dist_tendsto_zero.mpr
    (aux Finset.univ id continuous_id rfl (by simp))).continuousWithinAt

theorem boundedProductCauchy : Expected.boundedProductCauchy := by
  intro n a r U f hU hb hs
  have hc := continuousOnOfBoundedSeparate hb hs
  refine ⟨fun z hz => productCauchyKernel hU hc hs hz, ?_⟩
  obtain ⟨M, hm, H⟩ := (productCauchy hU hc hs).2
  dsimp only
  rw [hm.csSup_eq]
  exact H

theorem holomorphicOfBoundedSeparate : Expected.holomorphicOfBoundedSeparate := by
  intro n U f hb hs
  exact holomorphicOfSeparate (continuousOnOfBoundedSeparate hb hs) hs

end FourVolumes.AN05
