import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN09.OrderedDiscrete
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.D01_05
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.RayleighCount
import Batteries.Tactic.OpenPrivate

noncomputable section
open ExpandedFA.Unbounded ExpandedFA.SpectralMeasure
open ExpandedFA.Unbounded.UnboundedNormalSpectralTheorem
open SpectralRepresentation Metric
open scoped InnerProductSpace ENat
namespace FourVolumeAnalysis.AN09
open GraphFredholm.Spec OrderedSpec
open private coord coord_inj ker_image proj_sub from MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN09.WeylIntervals
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : Operator ℂ H H} {E : ProjectionValuedMeasure ℝ H}

private theorem compactPoints (disc : ∀ t : ℝ, (t : ℂ) ∈ operatorSpectrum A →
    (t : EReal) < threshold A → discreteAt A t)
    (b c : ℝ) (hc : (c : EReal) < threshold A) :
    (Set.Icc b c ∩ (Complex.ofReal ⁻¹' operatorSpectrum A)).Finite := by
  let S := Set.Icc b c ∩ (Complex.ofReal ⁻¹' operatorSpectrum A)
  have hk : IsCompact S := isCompact_Icc.inter_right
    ((isClosed_operatorSpectrum A).preimage Complex.continuous_ofReal)
  have hd : IsDiscrete S := by
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro t ht
    obtain ⟨r,hr,hu⟩ := (disc t ht.2 ((EReal.coe_le_coe ht.1.2).trans_lt hc)).1
    refine ⟨Complex.ofReal ⁻¹' ball (t : ℂ) r, isOpen_ball.preimage Complex.continuous_ofReal,
      Set.eq_singleton_iff_unique_mem.mpr ⟨⟨mem_ball_self hr, ht⟩, ?_⟩⟩
    exact fun y hy => Complex.ofReal_injective (hu _ hy.2.2 (mem_ball.mp hy.1))
  let := isCompact_iff_compactSpace.mp hk
  let := isDiscrete_iff_discreteTopology.mp hd
  exact Set.finite_coe_iff.mp finite_of_compact_of_discrete

private theorem projMono {B D : Set ℝ} (hB : MeasurableSet B)
    (hD : MeasurableSet D) (hs : D ⊆ B) : (E D).range ≤ (E B).range := by
  rintro _ ⟨x,rfl⟩
  refine ⟨E D x, ?_⟩
  change (E B * E D) x = _
  rw [E.inter _ _ hB hD, Set.inter_eq_right.mpr hs]
  rfl

private theorem finiteRank (h0 : E ∅ = 0)
    (hsing : ∀ t : ℝ, discreteAt A t →
      Module.rank ℂ (E {t}).range = (multiplicity A t : Cardinal.{u}))
    (s : Finset ℝ) (hs : ∀ t ∈ s, discreteAt A t) :
    (↑(∑ t ∈ s, multiplicity A t) : Cardinal.{u}) ≤ Module.rank ℂ (E (s : Set ℝ)).range := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih =>
    have hm := s.measurableSet
    have hn := measurableSet_singleton t
    have hd : Disjoint (E {t}).range (E (s : Set ℝ)).range := by
      apply Submodule.disjoint_def.mpr
      rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
      change E (s : Set ℝ) y = E {t} x at hy
      change E {t} x = 0
      have he : ({t} : Set ℝ) ∩ ↑s = ∅ := by simp [ht]
      calc
        _ = (E {t} * E {t}) x := by rw [E.inter _ _ hn hn, Set.inter_self]
        _ = (E {t} * E (s : Set ℝ)) y := congrArg (E {t}) hy.symm
        _ = 0 := by rw [E.inter _ _ hn hm, he, h0]; rfl
    have hr := Submodule.rank_sup_add_rank_inf_eq (E {t}).range (E (s : Set ℝ)).range
    rw [hd.eq_bot] at hr
    simp at hr
    rw [Finset.sum_insert ht, Nat.cast_add, ← hsing t (hs t (by simp)), Finset.coe_insert]
    refine (add_le_add le_rfl (ih fun a ha => hs a (Finset.mem_insert_of_mem ha))).trans ?_
    rw [← hr]
    exact Submodule.rank_mono (sup_le
      (projMono (hm.insert t) hn (Set.singleton_subset_iff.mpr (Set.mem_insert _ _)))
      (projMono (hm.insert t) hm (Set.subset_insert _ _)))

private theorem selectPoint (m : ℝ)
    (disc : ∀ t : ℝ, (t : ℂ) ∈ operatorSpectrum A → (t : EReal) < threshold A → discreteAt A t)
    (h0 : E ∅ = 0)
    (hsing : ∀ t : ℝ, discreteAt A t →
      Module.rank ℂ (E {t}).range = (multiplicity A t : Cardinal.{u}))
    (hsupp : E (Set.Ici m ∩ (Complex.ofReal ⁻¹' operatorSpectrum A)) = 1)
    (j : ℕ) (hj : 1 ≤ j) (hel : eligible A j) :
    ∃ t : ℝ, (t : ℂ) ∈ operatorSpectrum A ∧ (t : EReal) < threshold A ∧
      (Module.rank ℂ (RayleighSpec.lowerRange E t)).toENat < j ∧
      (j : ℕ∞) ≤ (Module.rank ℂ (E (Set.Iic t)).range).toENat := by
  classical
  obtain ⟨s,hs,hj'⟩ := hel
  have hn : s.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hj'
    omega
  let c := s.max' hn
  obtain ⟨hc,ha⟩ := hs c (s.max'_mem hn)
  have hbig : (j : Cardinal.{u}) ≤ Module.rank ℂ (E (Set.Iic c)).range := by
    refine (Nat.cast_le.mpr hj').trans ((finiteRank h0 hsing s
      (fun t ht => disc t (hs t ht).1 (hs t ht).2)).trans ?_)
    exact Submodule.rank_mono (projMono measurableSet_Iic s.measurableSet
      (fun x hx => s.le_max' x hx))
  let S := Complex.ofReal ⁻¹' operatorSpectrum A
  let B := Set.Icc (min m c) c ∩ S
  have hf : B.Finite := compactPoints disc _ _ ha
  let D := {x ∈ B | (j : Cardinal.{u}) ≤ Module.rank ℂ (E (Set.Iic x)).range}
  have hd : D.Finite := hf.subset (fun _ h => h.1)
  obtain ⟨t, ht, hmin⟩ := D.exists_min_image id hd
    (show D.Nonempty from ⟨c, ⟨⟨min_le_right _ _, le_rfl⟩,hc⟩, hbig⟩)
  refine ⟨t, ht.1.2, (EReal.coe_le_coe ht.1.1.2).trans_lt ha, ?_,
    Cardinal.natCast_le_toENat.mpr ht.2⟩
  let L := Set.Iio t ∩ (Set.Ici m ∩ S)
  have hsub : L ⊆ B := fun x hx =>
    ⟨⟨(min_le_left _ _).trans hx.2.1, le_trans (le_of_lt hx.1) ht.1.1.2⟩,hx.2.2⟩
  have hl := hf.subset hsub
  have he : E (Set.Iio t) = E L := by
    have hm : MeasurableSet S := ((isClosed_operatorSpectrum A).preimage
      Complex.continuous_ofReal).measurableSet
    unfold L
    rw [← E.inter _ _ measurableSet_Iio (measurableSet_Ici.inter hm), hsupp, mul_one]
  unfold RayleighSpec.lowerRange
  rw [he, Cardinal.toENat_lt_natCast]
  rcases L.eq_empty_or_nonempty with hem | hne
  · rw [hem, h0, LinearMap.range_eq_bot.mpr (by rfl)]
    simpa using (show (0 : Cardinal.{u}) < j by exact_mod_cast (show 0 < j from hj))
  obtain ⟨x,hx,hmax⟩ := L.exists_max_image id hl hne
  by_contra! h
  have hb := h.trans (Submodule.rank_mono (projMono (E := E) measurableSet_Iic hl.measurableSet
    (show L ⊆ Set.Iic x from fun y hy => hmax y hy)))
  exact (not_le_of_gt (show x < t from hx.1)) (hmin x ⟨hsub hx,hb⟩)

theorem orderedDiscrete : OrderedSpec.ordered.{u} := by
  intro H _ _ _ A ha m hm
  have disc (t : ℝ) (ht : (t : ℂ) ∈ operatorSpectrum A)
      (hlt : (t : EReal) < threshold A) : discreteAt A t := by
    by_contra hn
    have he : (t : ℂ) ∈ essentialSpectrumValue A := by
      rw [(selfAdjointWeylCriterion A ha).2]
      exact ⟨ht,hn⟩
    exact hlt.not_ge (sInf_le ⟨t,he,rfl⟩)
  obtain ⟨hn,_⟩ := weylIntervals A ha
  let P := NormalSpectralSpec.measureValue A hn
  obtain ⟨hi,_,_,_,hs⟩ := normalSpectralRepresentation A hn
  obtain ⟨_,E,hE,he,_⟩ := hs ha
  have hr : Resolves A P := (resolves_iff_coordinate A P).mpr hi
  have hp := support_of_resolves A P (isClosed_operatorSpectrum A) hr
  have hz := ((rayleighCount A ha m hm).2 E he).1
  refine ⟨compactPoints disc,disc,E,he,selectPoint m disc ?_ ?_ ?_⟩
  · exact null_subset measurableSet_Iio MeasurableSet.empty (Set.empty_subset _) hz
  · intro t ht
    have hpre : Complex.ofReal ⁻¹' ({(t : ℂ)} : Set ℂ) = {t} := by
      ext x
      simp
    have hker := ker_image hr (t : ℂ)
    have heq : E {t} = P {(t : ℂ)} := by
      rw [← hpre]
      exact hE _ (measurableSet_singleton _)
    rw [heq, ← hker, rank_map_eq (f := (coord A).toLinearMap) (coord_inj A)]
    change Module.rank ℂ (shiftValue A (t : ℂ)).ker = _
    have := ht.2.2
    exact (Module.finrank_eq_rank ℂ _).symm
  · obtain ⟨C,_⟩ := hr
    have compl (D : Set ℂ) (hd : MeasurableSet D) (hzero : P D = 0) :
        E (Complex.ofReal ⁻¹' Dᶜ) = 1 := by
      rw [hE _ hd.compl]
      change P Dᶜ = 1
      rw [show Dᶜ = Set.univ \ D by ext; simp]
      rw [proj_sub C MeasurableSet.univ hd (Set.subset_univ _),
        P.univ, hzero, sub_zero]
    have hS := compl _ hp.1.isOpen_compl.measurableSet hp.2.1
    rw [compl_compl] at hS
    have hpre : Complex.ofReal ⁻¹' (Complex.re ⁻¹' Set.Iio m) = Set.Iio m := by
      ext t
      simp
    have hD : MeasurableSet (Complex.re ⁻¹' Set.Iio m) := measurableSet_Iio.preimage Complex.measurable_re
    have hM := compl (Complex.re ⁻¹' Set.Iio m) hD (by
      change NormalSpectralSpec.measureValue A hn _ = 0
      rw [← hE _ hD, hpre, hz])
    rw [Set.preimage_compl, hpre, Set.compl_Iio] at hM
    rw [← E.inter _ _ measurableSet_Ici (hp.1.measurableSet.preimage Complex.measurable_ofReal),
      hM, hS, one_mul]

end FourVolumeAnalysis.AN09
