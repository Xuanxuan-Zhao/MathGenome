import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.CompactSupport
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN01.CompactMeasures

open Set MeasureTheory

namespace FourVolumes.AN01

theorem compactStieltjes :
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BV F a b → RightContinuousOn F a b →
    IsCompactStieltjes F a b (dF F a b) ∧
    (∀ ν, IsCompactStieltjes F a b ν → ν = dF F a b) ∧
    (∃! μ : SignedMeasure (Icc a b), IsCompactStieltjes F a b (μ.map Subtype.val)) ∧
    (∀ x ∈ Ioc a b, dF F a b {x} = jump F x) ∧
    (∀ u v : ℝ, a ≤ u → u < v → v ≤ b →
      (dF F a b).totalVariation (Ioc u v) = variation F u v) := by
  intro F a b hab hF hc
  have hz := dF_totalVariation_compl_Ioc F a b hab hF hc
  have hs : SupportedOnIcc (dF F a b) a b :=
    measure_mono_null (compl_subset_compl.mpr Ioc_subset_Icc_self) hz
  have ha : dF F a b {a} = 0 := by
    rw [totalVariation_eq_variation] at hz
    exact (VectorMeasure.variation_apply_eq_zero measurableSet_Ioc.compl).mp hz
      {a} (by simp) (measurableSet_singleton a)
  have hd : IsCompactStieltjes F a b (dF F a b) :=
    ⟨hs, ha, dF_Ioc F a b hab hF hc⟩
  have hu : ∀ ν, IsCompactStieltjes F a b ν → ν = dF F a b := by
    intro ν hν
    apply compactMeasure_unique a b hab ν _ hν.1 hs (hν.2.1.trans ha.symm)
    intro u v hau huv hvb
    exact (hν.2.2 u v hau huv hvb).trans (hd.2.2 u v hau huv hvb).symm
  refine ⟨hd, hu, ?_, dF_singleton F a b hab hF hc,
    fun u v hau huv hvb => dF_totalVariation_Ioc F a b hab hF hc u v hau huv.le hvb⟩
  obtain ⟨μ, he, huniq⟩ := compactMeasure_bijection a b hab _ hs
  exact ⟨μ, by simpa only [he] using hd, fun ν hν => huniq ν (hu _ hν)⟩

theorem compactStieltjes_converse :
  ∀ (a b : ℝ), a < b → ∀ μ : SignedMeasure (Icc a b),
    μ.map Subtype.val {a} = 0 → ∀ c : ℝ,
    let F := fun x : ℝ => c + μ.map Subtype.val (Ioc a x)
    BV F a b ∧ RightContinuousOn F a b ∧ F a = c ∧
      dF F a b = μ.map Subtype.val := by
  intro a b hab μ ha c F
  let ν : SignedMeasure ℝ := μ.map Subtype.val
  let H := fun x : ℝ => ν (Iic x)
  obtain ⟨hH, hinv⟩ := cumulative_stieltjes_inverse ν
  have hi (u v : ℝ) (huv : u < v) : ν (Ioc u v) = H v - H u := by
    have h := stieltjesMeasure_Ioc H hH u v huv
    rw [show stieltjesMeasure H = ν from hinv] at h
    exact h
  have hFa : F a = c := by simp [F]
  -- Subtracting the cumulative value at a also handles the endpoint itself.
  have he (x : ℝ) (hx : a ≤ x) : F x = H x - (H a - c) := by
    rcases hx.eq_or_lt with rfl | hx
    · rw [hFa]; abel
    · change c + ν (Ioc a x) = _
      rw [hi a x hx]
      abel
  have hF : BV F a b := by
    change D11.Ch12.variation F a b < ⊤
    rw [D11.Ch12.variation_eq_eVariationOn,
      eVariationOn.eq_of_eqOn (show EqOn F (fun x => H x - (H a - c)) (Icc a b)
        from fun x hx => he x hx.1),
      D11.Ch12.NormalizedStieltjes.variation_sub_const,
      ← D11.Ch12.variation_eq_eVariationOn]
    apply lt_of_le_of_lt _ (show D11.Ch12.globalVariation H < ⊤ from hH.1)
    exact le_iSup_of_le a (le_iSup_of_le b le_rfl)
  have hc : RightContinuousOn F a b := by
    intro x hx
    have h : ContinuousWithinAt H (Ioc x b) x :=
      (hH.2.1 x).mono (fun _ hy => hy.1.le)
    exact (h.sub continuousWithinAt_const).congr
      (fun y hy => he y (hx.1.trans hy.1.le)) (he x hx.1)
  refine ⟨hF, hc, hFa, Eq.symm ((compactStieltjes F a b hab hF hc).2.1 ν
    ⟨(compactMeasure_extension a b μ).1, ha, ?_⟩)⟩
  intro u v hau huv _
  rw [hi u v huv, he v (hau.trans huv.le), he u hau, sub_sub_sub_cancel_right]

theorem dF_add_const :
  ∀ (F : ℝ → ℝ) (a b : ℝ), a < b → BV F a b → RightContinuousOn F a b →
    ∀ c : ℝ, dF (fun x => F x + c) a b = dF F a b := by
  intro F a b _ _ _ c
  have he : compactNormalization (fun x => F x + c) a b = compactNormalization F a b := by
    funext x
    exact add_sub_add_right_eq_sub _ _ _
  unfold dF
  rw [he]

end FourVolumes.AN01
