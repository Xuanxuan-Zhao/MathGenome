import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D04_02
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ProxEnergy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.ProxRate
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.WeakConvex

open Filter Topology
namespace FourVolumeAnalysis.AN17
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem reflexiveHilbert : VariationalNotes.Existence.Specs.IsReflexive H := by
  intro L
  let R := InnerProductSpace.toDual ℝ H
  let A := L.comp R.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨R.symm A, ContinuousLinearMap.ext fun f => ?_⟩
  change f (R.symm A) = L f
  have h := InnerProductSpace.toDual_symm_apply (x := R.symm f) (y := A)
  change inner ℝ (R.symm A) (R.symm f) = L (R (R.symm f)) at h
  rw [R.apply_symm_apply] at h
  rw [← h, real_inner_comm]
  exact (InnerProductSpace.toDual_symm_apply (x := R.symm A) (y := f)).symm

private theorem distanceDifference (s t z : H) (a : ℕ → H)
    (ha : Tendsto (fun n => toWeakSpace ℝ H (a n)) atTop (𝓝 (toWeakSpace ℝ H z))) :
    Tendsto (fun n => ‖a n - s‖ ^ 2 - ‖a n - t‖ ^ 2) atTop
      (𝓝 (‖z - s‖ ^ 2 - ‖z - t‖ ^ 2)) := by
  have expand (y : H) : ‖y - s‖ ^ 2 - ‖y - t‖ ^ 2 =
      ‖s‖ ^ 2 - ‖t‖ ^ 2 + 2 * (InnerProductSpace.toDual ℝ H t y -
        InnerProductSpace.toDual ℝ H s y) := by
    rw [norm_sub_sq_real, norm_sub_sq_real, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, real_inner_comm t y, real_inner_comm s y]
    ring
  simp only [expand]
  have ev := (weakTendsto_iff a z).mp ha
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul
    ((ev (InnerProductSpace.toDual ℝ H t)).sub (ev (InnerProductSpace.toDual ℝ H s))))

omit [CompleteSpace H] in
private theorem limit_minimizes (f : H → WithTop ℝ) (hc : IsConvex f)
    (hl : IsLowerSemicontinuous f) (a : ℕ → H) (z m : H)
    (ha : Tendsto (fun n => toWeakSpace ℝ H (a n)) atTop (𝓝 (toWeakSpace ℝ H z)))
    (he : Tendsto (fun n => f (a n)) atTop (𝓝 (f m))) : f z ≤ f m := by
  by_contra! h
  obtain ⟨b, hb, hz⟩ := exists_between h
  obtain ⟨r, rfl⟩ := WithTop.ne_top_iff_exists.mp (hz.trans_le le_top).ne
  have hw := VariationalNotes.ConvexAnalysis.convex_normLowerSemicontinuous_isWeaklyLowerSemicontinuous
    f hc hl r
  have hi : ∀ᶠ n in atTop, (r : WithTop ℝ) < f (a n) :=
    ha.eventually (hw.eventually_mem (show toWeakSpace ℝ H z ∈ _ from hz))
  obtain ⟨n, hn, hn'⟩ := (hi.and (he.eventually (gt_mem_nhds hb))).exists
  exact hn.asymm hn'

theorem fixed_step_proximal_convergence : Specs.fixed_step_proximal_convergence.{u} := by
  intro H _ _ _ f hp hc hl hm h hh x hx
  obtain ⟨m, hm⟩ := hm
  have energy := proximal_energy f hp hc hl h hh x hx
  obtain ⟨_, _, bd, _, _, _, dec, lim⟩ := energy m hm
  have minimal (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (z : H)
      (hz : Tendsto (fun n => toWeakSpace ℝ H (x (k n))) atTop (𝓝 (toWeakSpace ℝ H z))) :
      ∀ y, f z ≤ f y :=
    fun y => (limit_minimizes f hc hl (x ∘ k) z m hz (lim.comp hk)).trans (hm y)
  obtain ⟨k, hk, s, hs⟩ := weakSubsequence reflexiveHilbert x bd
  have ms := minimal k hk.tendsto_atTop s hs
  refine ⟨s, ms, (weakTendsto_iff x s).mp ?_, dec, ?_, ?_⟩
  · apply tendsto_of_subseq_tendsto
    intro i hi
    have bi : Bornology.IsBounded (Set.range (x ∘ i)) :=
      bd.subset (Set.range_comp_subset_range _ _)
    obtain ⟨j, hj, t, ht⟩ := weakSubsequence reflexiveHilbert (x ∘ i) bi
    have hij := hi.comp hj.tendsto_atTop
    have mt := minimal (i ∘ j) hij t ht
    obtain ⟨a, ha⟩ := (energy s ms).2.2.2.1
    obtain ⟨b, hb⟩ := (energy t mt).2.2.2.1
    have hd := (ha.pow 2).sub (hb.pow 2)
    have es := tendsto_nhds_unique (hd.comp hk.tendsto_atTop)
      (distanceDifference s t s (x ∘ k) hs)
    have et := tendsto_nhds_unique (hd.comp hij)
      (distanceDifference s t t (x ∘ (i ∘ j)) ht)
    have eq : s = t := by
      rw [norm_sub_rev t s] at et
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at es et
      exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith : ‖s - t‖ = 0))
    exact ⟨j, eq.symm ▸ ht⟩
  · rwa [le_antisymm (ms m) (hm s)]
  · intro μ hμ hconv
    obtain ⟨unique, rate⟩ := proximal_rate f hp hc hl μ hμ hconv h hh s ms
    exact ⟨unique, rate x hx⟩

end FourVolumeAnalysis.AN17
