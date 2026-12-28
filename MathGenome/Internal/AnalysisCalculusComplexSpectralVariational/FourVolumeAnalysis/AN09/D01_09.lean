import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.D01_09
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.OrderedDiscrete
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open scoped InnerProductSpace ENat
namespace FourVolumeAnalysis.AN09
open MinMaxSpec RayleighSpec
open private projMono from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.OrderedDiscrete
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Operator ℂ H H} {E : ProjectionValuedMeasure ℝ H}

omit [CompleteSpace H] in
private theorem valuesBounded {L : Submodule ℂ H} [FiniteDimensional ℂ L]
    (hL : L ≤ A.domain) : BddAbove (values A L) := by
  let T : L →L[ℂ] H := (A.toFun.comp (Submodule.inclusion hL)).toContinuousLinearMap
  refine ⟨‖T‖, ?_⟩
  rintro _ ⟨x, hx, hn, rfl⟩
  have hT : ‖A x‖ ≤ ‖T‖ * ‖(x : H)‖ := T.le_opNorm ⟨x, hx⟩
  apply (div_le_iff₀ (pow_pos (norm_pos_iff.mpr hn) 2)).mpr
  calc
    _ ≤ ‖(x : H)‖ * ‖A x‖ := re_inner_le_norm (𝕜 := ℂ) _ _
    _ ≤ ‖(x : H)‖ * (‖T‖ * ‖(x : H)‖) := mul_le_mul_of_nonneg_left hT (norm_nonneg _)
    _ = _ := by ring

omit [CompleteSpace H] in
private theorem valuesNonempty {L : Submodule ℂ H} [FiniteDimensional ℂ L]
    (hL : L ≤ A.domain) (hp : 0 < Module.finrank ℂ L) : (values A L).Nonempty := by
  obtain ⟨x,hx⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  exact ⟨_, ⟨x, hL x.property⟩, x.property, fun h => hx (Subtype.ext h), rfl⟩

omit [CompleteSpace H] in
private theorem trialLower {j : ℕ} {t : ℝ}
    (hlt : sSup (trialDimensions A t) < j) :
    t ∈ lowerBounds (trialSuprema A j) := by
  rintro _ ⟨L, hfin, hL, hdim, rfl⟩
  by_contra! h
  apply hlt.not_ge
  refine le_sSup (s := trialDimensions A t) ⟨L, hfin, hL, ?_, ?_⟩
  · intro x hx hn
    exact (le_csSup (valuesBounded hL) ⟨x, hx, hn, rfl⟩).trans_lt h
  · rw [← Module.finrank_eq_rank, hdim]
    simp

private theorem trialUpper {j : ℕ} {t : ℝ} (hj : 1 ≤ j)
    (hge : (j : ℕ∞) ≤ (Module.rank ℂ (E (Set.Iic t)).range).toENat)
    (hd : ∀ c : ℝ, lowerRange E c ≤ A.domain)
    (hq : ∀ c : ℝ, ∀ x : A.domain, (x : H) ∈ lowerRange E c →
      (x : H) ≠ 0 → quotient A x < c) :
    ∃ r ∈ trialSuprema A j, r ≤ t := by
  obtain ⟨f, hf⟩ := Module.le_rank_iff_exists_linearMap.mp (Cardinal.natCast_le_toENat.mp hge)
  let g := (E (Set.Iic t)).range.subtype.comp f
  have hg : Function.Injective g := Subtype.val_injective.comp hf
  have hdim : Module.finrank ℂ g.range = j := by
    rw [LinearMap.finrank_range_of_inj hg]
    simp
  have hs (c : ℝ) (hc : t < c) : g.range ≤ lowerRange E c := by
    apply le_trans _ (projMono (E := E) measurableSet_Iio measurableSet_Iic
      (Set.Iic_subset_Iio.mpr hc))
    rintro _ ⟨y,rfl⟩
    exact (f y).property
  have hL := (hs (t+1) (lt_add_one t)).trans (hd _)
  refine ⟨_, ⟨g.range, inferInstance, hL, hdim, rfl⟩,
    csSup_le (valuesNonempty hL (hdim.symm ▸ hj)) ?_⟩
  rintro _ ⟨x,hx,hn,rfl⟩
  by_contra! h
  exact (lt_irrefl _) (hq _ x (hs _ h hx) hn)

theorem minMaxBelowEssential : MinMaxSpec.minMax.{u} := by
  intro H _ _ _ A ha m hm
  have hc := (rayleighCount A ha m hm).2
  obtain ⟨_, disc, E, he, order⟩ := orderedDiscrete A ha m hm
  refine ⟨fun F hf c => ((hc F hf).2 c).2.2.2, E, he, ?_⟩
  intro j hj hel
  obtain ⟨t, ht, ha', hlo, hhi⟩ := order j hj hel
  refine ⟨t, ht, ha', disc t ht ha', hlo, hhi, ?_⟩
  have counts := (hc E he).2
  rw [(counts t).2.2.2] at hlo
  have hl := trialLower hlo
  obtain ⟨r, hr, hrt⟩ := trialUpper hj hhi (fun c => (counts c).1)
    (fun c => (counts c).2.1)
  exact le_antisymm (le_csInf ⟨r, hr⟩ hl) ((csInf_le ⟨t, hl⟩ hr).trans hrt)

end FourVolumeAnalysis.AN09
