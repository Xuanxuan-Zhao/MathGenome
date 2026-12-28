import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.Cuts
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Order.Disjointed

open Set Metric Function
open scoped ContDiff

namespace FourVolumeAnalysis.AN04

private theorem cut_at {K : Set ℂ} (hK : IsCompact K) (hc : IsConnected Kᶜ)
    {r : ℝ} (hr : 0 < r) (a : ℂ) (ha : a ∉ K) :
    ∃ (b : ℂ) (E : Set ℂ), IsCompact E ∧ IsConnected E ∧ E ⊆ closedBall a r ∧
      Disjoint E K ∧ a ∈ E ∧ b ∈ E ∧ ‖b - a‖ = r := by
  obtain ⟨y, hy⟩ := nonempty_compl.mpr (hK.union (isCompact_closedBall a r)).ne_univ
  obtain ⟨p, hp⟩ := (hK.isClosed.isOpen_compl.isConnected_iff_isPathConnected.mp hc).joinedIn
    a ha y (fun h => hy (Or.inl h))
  let d := fun t : unitInterval => dist (p t) a
  have hd : Continuous d := p.continuous.dist continuous_const
  have h0 : d 0 ≤ r := by simpa [d] using hr.le
  have h1 : r ≤ d 1 := by
    simp only [d, p.target]
    exact le_of_not_ge (fun h => hy (Or.inr h))
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc zero_le_one hd.continuousOn
    (show r ∈ Icc (d 0) (d 1) from ⟨h0, h1⟩)
  obtain ⟨t, ht⟩ := (isClosed_eq hd (continuous_const (y := r))).isCompact.exists_isLeast
    ⟨u, hu⟩
  have he : d t = r := ht.1
  have ht0 : 0 ≤ t := t.property.1
  refine ⟨p t, p '' Icc 0 t, isCompact_Icc.image p.continuous,
    (isConnected_Icc ht0).image p p.continuous.continuousOn, ?_, ?_,
    ⟨0, left_mem_Icc.mpr ht0, p.source⟩, ⟨t, right_mem_Icc.mpr ht0, rfl⟩, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    change d s ≤ r
    by_contra! h
    obtain ⟨v, hv, hev⟩ := intermediate_value_Icc hs.1 hd.continuousOn
      (show r ∈ Icc (d 0) (d s) from ⟨h0, h.le⟩)
    have hts : t ≤ s := (ht.2 (show d v = r from hev)).trans hv.2
    exact h.ne (by rw [le_antisymm hs.2 hts, he])
  · rw [Set.disjoint_left]
    rintro _ ⟨s, _, rfl⟩
    exact hp s
  · rw [← dist_eq_norm]
    exact he

private theorem dbar_zero {Φ : ℂ → ℂ} {z : ℂ} (h : DifferentiableAt ℂ Φ z) :
    dbar Φ z = 0 := by
  rw [dbar, h.fderiv_restrictScalars ℝ]
  change (fderiv ℂ Φ z 1 + Complex.I * fderiv ℂ Φ z Complex.I) / 2 = 0
  rw [show fderiv ℂ Φ z Complex.I = Complex.I * fderiv ℂ Φ z 1 by
    simp]
  simp [← mul_assoc]

theorem exists_cuts : Expected.cuts := by
  classical
  intro K hK hc δ hδ Φ _ hΦ hhol
  let S := tsupport (dbar Φ)
  have hS : IsCompact S := by
    apply (hΦ.fderiv ℝ).of_isClosed_subset (isClosed_tsupport _)
    exact tsupport_comp_subset
      (g := fun L : ℂ →L[ℝ] ℂ => (L 1 + Complex.I * L Complex.I) / 2)
      (by simp) (fderiv ℝ Φ)
  have hdist : S ⊆ {z | infDist z Kᶜ ≤ δ} := by
    apply closure_minimal _ (isClosed_le (continuous_infDist_pt _) continuous_const)
    intro z hz
    change infDist z Kᶜ ≤ δ
    apply le_of_not_gt
    intro h
    exact hz (dbar_zero (hhol.differentiableAt
      ((isOpen_lt continuous_const (continuous_infDist_pt Kᶜ)).mem_nhds h)))
  let U := fun a : ↥(Kᶜ) => ball (a : ℂ) (2 * δ)
  have hcover : S ⊆ ⋃ a, U a := by
    intro z hz
    have hlt : infDist z Kᶜ < 2 * δ :=
      lt_of_le_of_lt (hdist hz) (by rw [two_mul]; exact lt_add_of_pos_right δ hδ)
    obtain ⟨a, ha, hza⟩ := (infDist_lt_iff hc.nonempty).mp hlt
    exact mem_iUnion.mpr ⟨⟨a, ha⟩, hza⟩
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover U (fun _ => isOpen_ball) hcover
  let a := fun j : Fin s.card => (s.equivFin.symm j).val.val
  have ha : ∀ j, a j ∉ K := fun j => (s.equivFin.symm j).val.property
  choose b E hE using fun j => cut_at hK hc (mul_pos two_pos hδ) (a j) (ha j)
  let V := fun j => S ∩ ball (a j) (2 * δ)
  have hV : ∀ j, MeasurableSet (V j) :=
    fun _ => hS.isClosed.measurableSet.inter measurableSet_ball
  refine ⟨s.card, disjointed V, a, b, E, ?_, disjoint_disjointed V, ?_⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_
    intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.mp (hs hz)
    obtain ⟨hxs, hzx⟩ := mem_iUnion.mp hx
    refine mem_iUnion.mpr ⟨s.equivFin ⟨x, hxs⟩, hz, ?_⟩
    simpa only [a, Equiv.symm_apply_apply] using hzx
  · intro j
    refine ⟨?_, (disjointed_subset V j).trans inter_subset_right, ha j, hE j⟩
    rw [disjointed_eq_inter_compl]
    exact (hV j).inter (MeasurableSet.iInter fun i =>
      MeasurableSet.iInter fun _ => (hV i).compl)

end FourVolumeAnalysis.AN04
