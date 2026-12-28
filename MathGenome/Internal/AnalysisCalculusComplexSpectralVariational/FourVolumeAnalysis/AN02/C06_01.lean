import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.C06_01

open Filter Set Topology

namespace FourVolumeAnalysis.AN02

theorem compact_extrema :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ},
    IsCompact S → S.Nonempty → ContinuousOn f S →
    ∃ a ∈ S, ∃ b ∈ S, ∀ x ∈ S, f a ≤ f x ∧ f x ≤ f b := by
  intro E _ _ S f hS hn hf
  obtain ⟨a, ha, hmin⟩ := hS.exists_isMinOn hn hf
  obtain ⟨b, hb, hmax⟩ := hS.exists_isMaxOn hn hf
  exact ⟨a, ha, b, hb, fun _ hx => ⟨hmin hx, hmax hx⟩⟩

theorem interior_extremum_derivative :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {a : E} {A : E →L[ℝ] ℝ},
    IsOpen S → a ∈ S → HasFDerivAt f A a → IsLocalExtrOn f S a → A = 0 := by
  intro E _ _ S f a A hS ha hf he
  exact (he.isLocalExtr (hS.mem_nhds ha)).hasFDerivAt_eq_zero hf

theorem feasible_curve_stationary :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {a : E} {A : E →L[ℝ] ℝ}
    {γ : ℝ → E} {v : E}, HasFDerivAt f A a → IsLocalExtrOn f S a →
    γ 0 = a → HasDerivAt γ v 0 → (∀ᶠ t in 𝓝 0, γ t ∈ S) → A v = 0 := by
  intro E _ _ S f a A γ v hf he h0 hd hs
  subst a
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hd.continuousAt.tendsto, hs⟩
  have he' : IsLocalExtr (f ∘ γ) 0 := by
    rcases he with hm | hm
    · exact Or.inl (ht.eventually hm)
    · exact Or.inr (ht.eventually hm)
  exact he'.hasDerivAt_eq_zero (hf.comp_hasDerivAt 0 hd)

private theorem right_unit_tangent : (1 : ℝ) ∈ posTangentConeAt (Ici 0) 0 := by
  rw [one_mem_posTangentConeAt_iff_frequently]
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi 0 := self_mem_nhdsWithin
  exact (h.mono fun t ht => show t ∈ Ici (0 : ℝ) from Ioi_subset_Ici_self ht).frequently

theorem feasible_right_curve_min :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {a : E} {A : E →L[ℝ] ℝ}
    {γ : ℝ → E} {v : E}, HasFDerivAt f A a → IsLocalMinOn f S a →
    γ 0 = a → HasDerivWithinAt γ v (Ici 0) 0 →
    (∀ᶠ t in 𝓝[Ici 0] 0, γ t ∈ S) → 0 ≤ A v := by
  intro E _ _ S f a A γ v hf hm h0 hd hs
  subst a
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hd.continuousWithinAt.tendsto, hs⟩
  have hm' : IsLocalMinOn (f ∘ γ) (Ici 0) 0 := ht.eventually hm
  have hcomp := hf.comp_hasDerivWithinAt 0 hd
  simpa using hm'.hasFDerivWithinAt_nonneg hcomp.hasFDerivWithinAt right_unit_tangent

theorem feasible_right_curve_max :
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {a : E} {A : E →L[ℝ] ℝ}
    {γ : ℝ → E} {v : E}, HasFDerivAt f A a → IsLocalMaxOn f S a →
    γ 0 = a → HasDerivWithinAt γ v (Ici 0) 0 →
    (∀ᶠ t in 𝓝[Ici 0] 0, γ t ∈ S) → A v ≤ 0 := by
  intro E _ _ S f a A γ v hf hm h0 hd hs
  subst a
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hd.continuousWithinAt.tendsto, hs⟩
  have hm' : IsLocalMaxOn (f ∘ γ) (Ici 0) 0 := ht.eventually hm
  have hcomp := hf.comp_hasDerivWithinAt 0 hd
  simpa using hm'.hasFDerivWithinAt_nonpos hcomp.hasFDerivWithinAt right_unit_tangent

end FourVolumeAnalysis.AN02
