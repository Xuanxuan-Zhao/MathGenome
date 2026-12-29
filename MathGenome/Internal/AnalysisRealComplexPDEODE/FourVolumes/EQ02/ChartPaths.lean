import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.ChartPaths
open Set Filter
open scoped Manifold Topology ContDiff
namespace FourVolumes.EQ02.ChartPaths
universe u w
set_option backward.isDefEq.respectTransparency false
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {M : Type w} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] {v : (x : M) → TangentSpace 𝓘(ℝ, E) x}

theorem transition (a b x : M) (ha : x ∈ (chartAt E a).source)
    (hb : x ∈ (chartAt E b).source) :
    tangentCoordChange 𝓘(ℝ, E) x b x (v x) =
      fderiv ℝ (chartAt E b ∘ (chartAt E a).symm) (chartAt E a x)
        (tangentCoordChange 𝓘(ℝ, E) x a x (v x)) := by
  rw [← extChartAt_source 𝓘(ℝ,E)] at ha hb
  rw [← tangentCoordChange_comp (x := a) ⟨⟨mem_extChartAt_source .., ha⟩, hb⟩,
    tangentCoordChange_def (x := a)]
  simp only [mfld_simps, fderivWithin_univ]

theorem chart_iff (a : M) {J : Set ℝ} {γ : ℝ → M} (hm : MapsTo γ J (chartAt E a).source) :
    IsMIntegralCurveOn γ v J ↔ ∀ t ∈ J, HasDerivWithinAt (chartAt E a ∘ γ)
      (tangentCoordChange 𝓘(ℝ, E) (γ t) a (γ t) (v (γ t))) J t := by
  constructor
  · intro h t ht
    rw [hasDerivWithinAt_iff_hasFDerivWithinAt, ← hasMFDerivWithinAt_iff_hasFDerivWithinAt]
    apply (HasMFDerivWithinAt.comp t (hasMFDerivWithinAt_extChartAt (I := 𝓘(ℝ,E)) (hm ht))
      (h _ ht) (Set.subset_preimage_image _ _)).congr_mfderiv
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply, map_smul,
      mfderiv_chartAt_eq_tangentCoordChange (hm ht)]
    rfl
  intro h t ht
  have hd := h t ht
  have hi : ∀ y ∈ J, (chartAt E a).symm ((chartAt E a) (γ y)) = γ y :=
    fun _ hy => (chartAt E a).left_inv (hm hy)
  have hinv : ContinuousAt (chartAt E a).symm ((chartAt E a ∘ γ) t) :=
    (chartAt E a).continuousAt_symm ((chartAt E a).map_source (hm ht))
  refine ⟨(hinv
    |>.comp_continuousWithinAt hd.continuousWithinAt).congr
      (fun y hy => (hi y hy).symm) (hi t ht).symm, ?_⟩
  have hs : γ t ∈ (extChartAt 𝓘(ℝ,E) a).source := by rw [extChartAt_source]; exact hm ht
  have hc := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ,E)) (x := a)
    (y := γ t) (z := γ t) ⟨hs, mem_extChartAt_source ..⟩
  have H := (hc.hasFDerivAt (by simp [mfld_simps])).comp_hasDerivWithinAt t hd
  rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source .., hs⟩, mem_extChartAt_source ..⟩,
    tangentCoordChange_self (mem_extChartAt_source ..)] at H
  apply HasDerivWithinAt.hasFDerivWithinAt
  simp only [mfld_simps]
  exact H.congr (fun y hy => congrArg (chartAt E (γ t)) (hi y hy).symm)
    (congrArg (chartAt E (γ t)) (hi t ht).symm)

variable (hv : CMDiff ∞ (fun x ↦ (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) M)))

include hv in
theorem local_exists (s : ℝ) (x : M) :
    ∃ γ : ℝ → M, γ s = x ∧ IsMIntegralCurveAt γ v s := by
  let := FiniteDimensional.complete ℝ E
  exact exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless s
    (hv.of_le (by simp : 1 ≤ (∞ : ℕ∞ω))).contMDiffAt

private lemma transfer {I : Set ℝ} {γ η : ℝ → M}
    (hg : IsMIntegralCurveOn γ v I) (he : EqOn η γ I) :
    IsMIntegralCurveOn η v I := by
  intro t ht
  have h := (hg t ht).congr_mono (f₁ := η) (fun _ h => he h) (he ht) (Subset.refl I)
  change HasMFDerivWithinAt _ _ η I t ((1 : ℝ →L[ℝ] ℝ).smulRight
    (show E from v (η t)))
  rw [he ht]
  exact h

private lemma glue {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    {γ η : ℝ → M} (hg : IsMIntegralCurveOn γ v (Icc a b))
    (hh : IsMIntegralCurveOn η v (Icc b c)) (he : γ b = η b) :
    ∃ ρ, IsMIntegralCurveOn ρ v (Icc a c) ∧ EqOn ρ γ (Icc a b) ∧ EqOn ρ η (Icc b c) := by
  let ρ := fun t => if t ≤ b then γ t else η t
  have h₁ : EqOn ρ γ (Icc a b) := fun _ ht => ite_eq_left ht.2
  have h₂ : EqOn ρ η (Icc b c) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h
    · exact (ite_eq_left le_rfl).trans he
    · exact ite_eq_right (not_le.mpr h)
  have hl := transfer hg h₁
  have hr := transfer hh h₂
  refine ⟨ρ, ?_, h₁, h₂⟩
  intro t ht
  rcases lt_trichotomy t b with h | rfl | h
  · apply (hl t ⟨ht.1, h.le⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)]
      with y hy hy' using ⟨hy.1, le_of_lt hy'⟩
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hl t ⟨hab, le_rfl⟩).union (hr t ⟨le_rfl, hbc⟩)
  · apply (hr t ⟨h.le, ht.2⟩).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h)]
      with y hy hy' using ⟨le_of_lt hy', hy.2⟩

include hv

private lemma extend_segment {a b : ℝ} (hab : a ≤ b) {γ : ℝ → M}
    (hg : IsMIntegralCurveOn γ v (Icc a b)) :
    ∃ l r ρ, l < a ∧ b < r ∧ IsMIntegralCurveOn ρ v (Ioo l r) ∧ EqOn ρ γ (Icc a b) := by
  obtain ⟨α, ha, ha'⟩ := local_exists hv a (γ a)
  obtain ⟨β, hb, hb'⟩ := local_exists hv b (γ b)
  obtain ⟨A, hA, hα⟩ := isMIntegralCurveAt_iff.mp ha'
  obtain ⟨B, hB, hβ⟩ := isMIntegralCurveAt_iff.mp hb'
  obtain ⟨l, u, ⟨hla, hau⟩, hl⟩ := mem_nhds_iff_exists_Ioo_subset.mp hA
  obtain ⟨d, r, ⟨hdb, hbr⟩, hr⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  obtain ⟨p, hlp, hpa⟩ := exists_between hla
  obtain ⟨q, hbq, hqr⟩ := exists_between hbr
  obtain ⟨δ, hd, _, hed⟩ := glue hpa.le hab
    (hα.mono ((Icc_subset_Ioo hlp hau).trans hl)) hg ha
  obtain ⟨ρ, hρ, heρ, _⟩ := glue (hpa.le.trans hab) hbq.le hd
    (hβ.mono ((Icc_subset_Ioo hdb hqr).trans hr)) ((hed (right_mem_Icc.mpr hab)).trans hb.symm)
  exact ⟨p, q, ρ, hpa, hbq, hρ.mono Ioo_subset_Icc_self,
    (heρ.mono (Icc_subset_Icc_left hpa.le)).trans hed⟩

private lemma cover_segment {s t : ℝ} {I : Set ℝ} {γ : ℝ → M}
    (hi : OrdConnected I) (hg : IsMIntegralCurveOn γ v I) (hs : s ∈ I) (ht : t ∈ I) :
    ∃ l r ρ, s ∈ Ioo l r ∧ t ∈ Ioo l r ∧ IsMIntegralCurveOn ρ v (Ioo l r) ∧
      ρ s = γ s ∧ ρ t = γ t := by
  obtain ⟨l, r, ρ, hl, hr, hρ, he⟩ := extend_segment hv (min_le_max : min s t ≤ max s t)
    (hg.mono ((ordConnected_iff_uIcc_subset_left hs).mp hi ht))
  have hsub := Icc_subset_Ioo hl hr
  exact ⟨l, r, ρ, hsub left_mem_uIcc, hsub right_mem_uIcc, hρ,
    he left_mem_uIcc, he right_mem_uIcc⟩

theorem agreement {I J : Set ℝ} {γ η : ℝ → M} {s : ℝ}
    (hi : OrdConnected I) (hj : OrdConnected J)
    (hg : IsMIntegralCurveOn γ v I) (hh : IsMIntegralCurveOn η v J)
    (hs : s ∈ I ∩ J) (he : γ s = η s) : EqOn γ η (I ∩ J) := by
  intro t ht
  obtain ⟨a, b, α, has, hat, hα, hαs, hαt⟩ := cover_segment hv hi hg hs.1 ht.1
  obtain ⟨c, d, β, hbs, hbt, hβ, hβs, hβt⟩ := cover_segment hv hj hh hs.2 ht.2
  have H : EqOn α β (Ioo a b ∩ Ioo c d) := by
    have h1 := hα.mono (inter_subset_left (t := Ioo c d))
    have h2 := hβ.mono (inter_subset_right (s := Ioo a b))
    have hm : s ∈ Ioo a b ∩ Ioo c d := ⟨has, hbs⟩
    rw [Ioo_inter_Ioo] at h1 h2 hm ⊢
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless hm
      (hv.of_le (by simp)) h1 h2 (hαs.trans (he.trans hβs.symm))
  exact hαt.symm.trans ((H ⟨hat, hbt⟩).trans hβt)

theorem maximal (s : ℝ) (x : M) :
    ∃ (I : Set ℝ) (γ : ℝ → M), IsOpen I ∧ OrdConnected I ∧ s ∈ I ∧ γ s = x ∧
      IsMIntegralCurveOn γ v I ∧
      ∀ (J : Set ℝ) (η : ℝ → M), OrdConnected J → s ∈ J → η s = x →
        IsMIntegralCurveOn η v J → J ⊆ I ∧ EqOn γ η J := by
  classical
  let I := {t : ℝ | ∃ (l r : ℝ) (ρ : ℝ → M), s ∈ Ioo l r ∧ t ∈ Ioo l r ∧
    ρ s = x ∧ IsMIntegralCurveOn ρ v (Ioo l r)}
  have hs : s ∈ I := by
    obtain ⟨γ, he, hγ⟩ := local_exists hv s x
    obtain ⟨A, ha, h⟩ := isMIntegralCurveAt_iff.mp hγ
    obtain ⟨l, r, hm, hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp ha
    exact ⟨l, r, γ, hm, hm, he, h.mono hu⟩
  have ho : IsOpen I := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨l, r, ρ, h, ht, he, hg⟩
    exact mem_of_superset (isOpen_Ioo.mem_nhds ht) fun y hy => ⟨l, r, ρ, h, hy, he, hg⟩
  have hi : OrdConnected I := by
    apply (ordConnected_iff_uIcc_subset_left hs).mpr
    rintro t ⟨l, r, ρ, h, ht, he, hg⟩ y hy
    exact ⟨l, r, ρ, h, (ordConnected_iff_uIcc_subset_left h).mp ordConnected_Ioo ht hy, he, hg⟩
  have select : ∀ t : ℝ, ∃ y : M, ∀ (J : Set ℝ) (η : ℝ → M), OrdConnected J →
      s ∈ J → η s = x → IsMIntegralCurveOn η v J → t ∈ J → y = η t := by
    intro t
    by_cases ht : t ∈ I
    · obtain ⟨l, r, ρ, h, ht', he, hg⟩ := ht
      exact ⟨ρ t, fun J η hj hjs hη hη' hjt =>
        agreement hv ordConnected_Ioo hj hg hη' ⟨h, hjs⟩ (he.trans hη.symm) ⟨ht', hjt⟩⟩
    refine ⟨x, ?_⟩
    intro J η hj hjs hη hη' hjt
    obtain ⟨l, r, ρ, h, ht', hg, he, _⟩ := cover_segment hv hj hη' hjs hjt
    exact (ht ⟨l, r, ρ, h, ht', he.trans hη, hg⟩).elim
  choose γ hγ using select
  refine ⟨I, γ, ho, hi, hs, ?_, ?_, ?_⟩
  · obtain ⟨l, r, ρ, h, _, he, hg⟩ := hs
    exact (hγ s _ ρ ordConnected_Ioo h he hg h).trans he
  · apply IsMIntegralCurveAt.isMIntegralCurveOn
    rintro t ⟨l, r, ρ, h, ht, he, hg⟩
    exact (transfer hg (η := γ) (fun {y} hy => hγ y _ ρ ordConnected_Ioo h he hg hy)
      ).isMIntegralCurveAt (isOpen_Ioo.mem_nhds ht)
  · intro J η hj hjs hη hη'
    refine ⟨?_, fun {t} ht => hγ t J η hj hjs hη hη' ht⟩
    intro t ht
    obtain ⟨l, r, ρ, h, ht', hg, he, _⟩ := cover_segment hv hj hη' hjs ht
    exact ⟨l, r, ρ, h, ht', he.trans hη, hg⟩

end FourVolumes.EQ02.ChartPaths
