import MathGenome.Internal.NotesSupplements057.NotesR057.D16.U1038.Normal
import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D16.U1038.Existence

/-! R057-D16-1038. Construction of the outward normal. -/
noncomputable section
open Set TopologicalSpace MeasureTheory Filter Topology
open ExpandedFA.Distributions ExpandedFA.Sobolev.C1Extension

namespace NotesR057.D16.U1038
variable {d : ℕ}

private theorem positiveRow (L : Domain d →L[ℝ] ℝ) (h : L ≠ 0) :
    0 < ∑ k : Fin d, (L (coordinateVector k)) ^ 2 := by
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  by_contra! hn
  apply h
  apply ContinuousLinearMap.ext
  intro v
  have hv : v = ∑ k, v k • coordinateVector k := by
    funext j
    simp [Finset.sum_apply, coordinateVector, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  exact Finset.sum_eq_zero fun k hk => by
    have hz : L (coordinateVector k) = 0 := by
      by_contra he
      exact (hn k hk).not_gt (sq_pos_of_ne_zero he)
    rw [map_smul, hz, smul_zero]

private theorem patch (Ω : Opens (Domain d)) (h : IsC1Domain Ω)
    (x : frontier (Ω : Set (Domain d))) :
    ∃ (U : Opens (Domain d)) (r : Domain d → ℝ),
      x.val ∈ U ∧ ContDiffOn ℝ 1 r U ∧
      (∀ y ∈ U, y ∈ Ω ↔ r y < 0) ∧
      ∀ y ∈ U, 0 < ∑ k : Fin d, (fderiv ℝ r y (coordinateVector k)) ^ 2 := by
  obtain ⟨i, e, hx, _, he, hi, hs⟩ := h x x.property
  let p : Domain d →L[ℝ] ℝ := -(ContinuousLinearMap.proj i)
  let r := p ∘ e
  have hr : ContDiffOn ℝ 1 r e.source := p.contDiff.comp_contDiffOn he
  refine ⟨⟨e.source, e.open_source⟩, r, hx, hr, fun y hy => ?_, fun y hy => ?_⟩
  · change y ∈ Ω ↔ -(e y i) < 0
    rw [hs y hy, neg_lt_zero]
  · have ht := e.map_source hy
    have hd := (hr.contDiffAt (e.open_source.mem_nhds hy)).differentiableAt one_ne_zero
    have hin := (hi.contDiffAt (e.open_target.mem_nhds ht)).differentiableAt one_ne_zero
    have hd' : HasFDerivAt r (fderiv ℝ r y) (e.symm (e y)) := by
      rw [e.left_inv hy]
      exact hd.hasFDerivAt
    have heq : ⇑p =ᶠ[𝓝 (e y)] r ∘ e.symm := by
      filter_upwards [e.open_target.mem_nhds ht] with z hz
      simp only [r, Function.comp_apply, e.right_inv hz]
    have key := ((hd'.comp (e y) hin.hasFDerivAt).congr_of_eventuallyEq heq).unique
      p.hasFDerivAt
    apply positiveRow
    intro hz
    have bad := DFunLike.congr_fun key (coordinateVector i)
    simp [hz, p, coordinateVector] at bad

private theorem selectRows {ι : Type} (U : ι → Opens (Domain d))
    (r : ι → Domain d → ℝ) (hr : ∀ a, ContDiffOn ℝ 1 (r a) (U a))
    (s : Finset ι) :
    ∃ g : Fin d → Domain d → ℝ, (∀ j, Measurable (g j)) ∧
      ∀ x ∈ ⋃ a ∈ s, (U a : Set (Domain d)), ∃ a, x ∈ U a ∧
        ∀ j, g j x = fderiv ℝ (r a) x (coordinateVector j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, fun _ => measurable_const, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨g, hg, hsel⟩ := ih
    let V : Set (Domain d) := U a
    let f := fun j x => fderiv ℝ (r a) x (coordinateVector j)
    let b := fun j => V.piecewise (f j) (fun _ => 0)
    have hm : MeasurableSet V := (U a).isOpen.measurableSet
    have hb (j) : Measurable (b j) := by
      have hc := (hr a).continuousOn_fderiv_of_isOpen (U a).isOpen le_rfl
      exact (hc.clm_apply continuousOn_const).measurable_piecewise continuousOn_const hm
    refine ⟨fun j => V.piecewise (b j) (g j),
      fun j => (hb j).piecewise hm (hg j), ?_⟩
    intro x hx
    by_cases hv : x ∈ V
    · exact ⟨a, hv, fun j => by simp [hv, b, f]⟩
    · rw [Finset.set_biUnion_insert] at hx
      obtain ⟨i, hi, he⟩ := hsel x (hx.resolve_left hv)
      exact ⟨i, hi, fun j => by simp [hv, he]⟩

private theorem componentBound (v : Fin d → ℝ) (j : Fin d) :
    |v j / Real.sqrt (∑ k, v k ^ 2)| ≤ 1 := by
  have h : v j ^ 2 ≤ ∑ k, v k ^ 2 :=
    Finset.single_le_sum (f := fun k => v k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have h' := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq_eq_abs] at h'
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  rcases (Real.sqrt_nonneg (∑ k, v k ^ 2)).eq_or_lt with he | hp
  · rw [← he, div_zero]
    exact zero_le_one
  · exact (div_le_one hp).mpr h'

/-- R057-D16-1038. Every bounded C¹ domain admits a geometric unit normal. -/
theorem exists_c1OutwardNormal (Ω : Opens (Domain d))
    (hb : Bornology.IsBounded (Ω : Set (Domain d))) (h : IsC1Domain Ω) :
    ∃ ν, IsC1OutwardNormal Ω ν := by
  classical
  choose U r hu hr hs hp using patch Ω h
  have hc : IsCompact (frontier (Ω : Set (Domain d))) :=
    hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  obtain ⟨s, hcov⟩ := hc.elim_finite_subcover (fun a => (U a : Set (Domain d)))
    (fun a => (U a).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hu _⟩)
  obtain ⟨g, hg, hsel⟩ := selectRows U r hr s
  refine ⟨fun j x => g j x / Real.sqrt (∑ k, g k x ^ 2), ?_, ?_, ?_⟩
  · intro j
    apply Measurable.aestronglyMeasurable
    exact (hg j).div (Measurable.sqrt (Finset.measurable_sum _ fun k _ => (hg k).pow_const 2))
  · exact fun j => Eventually.of_forall fun x => componentBound (fun k => g k x) j
  · intro x hx
    obtain ⟨a, ha, he⟩ := hsel x (hcov hx)
    refine ⟨U a, r a, ha, hr a, ?_, hs a, hp a x ha, fun j => by simp only [he]⟩
    apply le_antisymm
    · by_contra! hpos
      have hn := ((hr a).continuousOn.continuousAt ((U a).isOpen.mem_nhds ha)).eventually
        (lt_mem_nhds hpos)
      obtain ⟨y, ⟨hy, hy'⟩, hyΩ⟩ := mem_closure_iff_nhds.mp hx.1 _
        (inter_mem ((U a).isOpen.mem_nhds ha) hn)
      exact (hs a y hy |>.mp hyΩ).not_ge (le_of_lt hy')
    · exact le_of_not_gt fun hneg => hx.2 (interior_maximal Subset.rfl Ω.isOpen
        ((hs a x ha).mpr hneg))

end NotesR057.D16.U1038
