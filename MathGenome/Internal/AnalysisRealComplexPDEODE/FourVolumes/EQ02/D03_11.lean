import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.D03_11
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.D03_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.ConstrainedPaths

open Set MeasureTheory Filter
noncomputable section
namespace FourVolumes.EQ02.D03_11
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {F : E → Set E} {x y : ℝ → E} {a b d s t : ℝ}

theorem mem_reachable_iff (ht : 0 ≤ t) (ξ η : E) :
    η ∈ InclusionReachable K F t ht ξ ↔
      ∃ x, InclusionPath K F (Icc 0 t) x ∧ x 0 = ξ ∧ x t = η := by
  constructor
  · rintro ⟨p, ⟨x,hx,h0,he⟩,rfl⟩
    exact ⟨x,hx,h0.2,(he ⟨t,ht,le_rfl⟩).symm⟩
  rintro ⟨x,hx,h0,rfl⟩
  have hc : ContinuousOn x (Icc 0 t) := by
    simpa [uIcc_of_le ht] using (hx.2.2.2.1 0 t (by rw [uIcc_of_le ht])).continuousOn
  exact ⟨⟨_, continuousOn_iff_continuous_domRestrict.mp hc⟩,
    ⟨x,hx,⟨⟨le_rfl,ht⟩,h0⟩,fun _ => rfl⟩,rfl⟩

variable [FiniteDimensional ℝ E]

theorem translatePath (hab : a ≤ b) (d : ℝ) {I : Set ℝ}
    (hx : InclusionPath K F I x) (hm : MapsTo (fun r => r + d) (Icc a b) I) :
    InclusionPath K F (Icc a b) (fun r => x (r+d)) := by
  refine ⟨inferInstance, nonempty_Icc.mpr hab, fun _ hr => hx.2.2.1 (hm hr), ?_, ?_⟩
  · have h := hx.2.2.2.1 (a+d) (b+d) (by
      rw [uIcc_of_le (add_le_add_left hab d)]
      exact hx.1.out (hm (left_mem_Icc.mpr hab)) (hm (right_mem_Icc.mpr hab)))
    obtain ⟨v,_,hp⟩ := ACVector.ac_recovery h
    rw [uIcc_of_le (add_le_add_left hab d)] at hp
    have hv : PrimitiveOn (Icc a b) (fun r => x (r+d)) (fun r => v (r+d)) := by
      intro r hr q hq
      have H := hp (r+d) ⟨by linarith [hr.1],by linarith [hr.2]⟩
        (q+d) ⟨by linarith [hq.1],by linarith [hq.2]⟩
      exact ⟨(IntervalIntegrable.comp_add_right_iff (f := v) (a := r) (b := q) (c := d) (by finiteness)).mpr H.1,
        by rw [intervalIntegral.integral_comp_add_right]; exact H.2⟩
    exact (ACVector.primitive_local hv Subset.rfl).2
  rw [ae_restrict_iff' measurableSet_Icc]
  have h := (measurePreserving_add_right (volume : Measure ℝ) d).quasiMeasurePreserving.ae
    ((ae_restrict_iff' hx.1.measurableSet).mp hx.2.2.2.2)
  filter_upwards [h] with r hr
  intro hmem
  obtain ⟨v,hv,hd⟩ := hr (hm hmem)
  exact ⟨v,hv,HasDerivAt.comp_add_const r d hd⟩

omit [FiniteDimensional ℝ E] in
private theorem transfer {z : ℝ → E} (hx : InclusionPath K F (Icc a b) x)
    (he : EqOn z x (Icc a b)) :
    ∀ᵐ r ∂volume.restrict (Icc a b), ∃ v ∈ F (z r), HasDerivAt z v r := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,
    ae_restrict_of_ae_restrict_of_subset Ioo_subset_Icc_self hx.2.2.2.2] with r hr hd
  obtain ⟨v,hv,h⟩ := hd
  refine ⟨v, by rwa [he (Ioo_subset_Icc_self hr)], h.congr_of_eventuallyEq ?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds hr] with q hq using he (Ioo_subset_Icc_self hq)

theorem concatenate (hs : 0 ≤ s) (hst : s ≤ t)
    (hx : InclusionPath K F (Icc 0 s) x) (hy : InclusionPath K F (Icc s t) y)
    (he : x s = y s) :
    ∃ z, InclusionPath K F (Icc 0 t) z ∧ z 0 = x 0 ∧ z t = y t := by
  obtain ⟨v,_,hp⟩ := ACVector.ac_recovery (hx.2.2.2.1 0 s (by rw [uIcc_of_le hs]))
  obtain ⟨w,_,hq⟩ := ACVector.ac_recovery (hy.2.2.2.1 s t (by rw [uIcc_of_le hst]))
  rw [uIcc_of_le hs] at hp
  rw [uIcc_of_le hst] at hq
  have meet : Icc 0 s ∩ Icc s t = {s} := by
    rw [Icc_inter_Icc, sup_eq_right.mpr hs, inf_eq_left.mpr hst, Icc_self]
  obtain ⟨z,_,ex,ey,_,_,_,hac⟩ := ACVector.primitive_concat hx.1 hy.1 meet hp hq he
  refine ⟨z, ⟨inferInstance, nonempty_Icc.mpr (hs.trans hst), ?_, ?_, ?_⟩,
    ex (left_mem_Icc.mpr hs), ey (right_mem_Icc.mpr hst)⟩
  · intro r hr
    rcases le_total r s with h|h
    · have h' : r ∈ Icc 0 s := ⟨hr.1,h⟩
      rw [ex h']
      exact hx.2.2.1 h'
    have h' : r ∈ Icc s t := ⟨h,hr.2⟩
    rw [ey h']
    exact hy.2.2.1 h'
  · rwa [Icc_union_Icc_eq_Icc hs hst] at hac
  · rw [← Icc_union_Icc_eq_Icc hs hst, ae_restrict_union_iff]
    exact ⟨transfer hx ex, transfer hy ey⟩

theorem composition : Specs.FourVolumes.EQ02.D03_11.composition.{u} := by
  intro E _ _ _ K F ξ s t hs ht
  have hst : s ≤ t+s := by linarith
  ext η
  rw [mem_reachable_iff, mem_iUnion]
  simp only [mem_iUnion, mem_reachable_iff]
  constructor
  · rintro ⟨x,hx,h0,hend⟩
    have sub : Icc 0 s ⊆ Icc 0 (t+s) := Icc_subset_Icc le_rfl hst
    have first : InclusionPath K F (Icc 0 s) x :=
      ⟨inferInstance, nonempty_Icc.mpr hs, fun _ hr => hx.2.2.1 (sub hr),
        fun _ _ h => hx.2.2.2.1 _ _ (h.trans sub),
        ae_restrict_of_ae_restrict_of_subset sub hx.2.2.2.2⟩
    have last := translatePath ht s hx (by
      intro r hr
      exact ⟨add_nonneg hr.1 hs, add_le_add_left hr.2 s⟩)
    exact ⟨x s, ⟨x,first,h0,rfl⟩, fun r => x (r+s), last, by simp, hend⟩
  · rintro ⟨ζ,⟨x,hx,h0,hxs⟩,y,hy,hy0,hyt⟩
    have last := translatePath hst (-s) hy (by
      intro r hr
      change r + -s ∈ Icc 0 t
      exact ⟨by linarith [hr.1],by linarith [hr.2]⟩)
    obtain ⟨z,hz,hz0,hzt⟩ := concatenate hs hst hx last (by simp [hxs,hy0])
    exact ⟨z,hz,hz0.trans h0,hzt.trans (by simpa using hyt)⟩

theorem reachableSets : Specs.FourVolumes.EQ02.D03_11.reachableSets.{u} := by
  refine ⟨composition, D03_10.wholePaths, ?_, ConstrainedPaths.constrainedPaths⟩
  intro E _ _ _ F c hk hv hu hc hg ξ
  obtain ⟨x,hx,he⟩ := (D03_10.wholePaths hk hv hu hc hg).1 {0} (fun _ => ξ)
    (mem_singleton _) (singleton_subset_iff.mpr (mem_Ici.mpr le_rfl))
    (Inclusions.inclusionPath_singleton _ _ (mem_univ ξ))
  exact ⟨x,hx,he (mem_singleton _)⟩

end FourVolumes.EQ02.D03_11
