import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.UniformLimits

open Filter SingleVariableAnalysis
open scoped Topology
namespace FourVolumes.AN01
universe u

noncomputable def uniformError {E : Type u} (g f : E → ℝ) : ENNReal :=
  ⨆ x, ENNReal.ofReal |g x - f x|

theorem uniform_iff_sup :
  ∀ {E : Type u} (F : ℕ → E → ℝ) (f : E → ℝ),
    RealUniformConverges F f ↔
      Tendsto (fun n => ⨆ x : E, ENNReal.ofReal |F n x - f x|) atTop (𝓝 0) := by
  intro E F f
  rw [ENNReal.tendsto_nhds_zero]
  constructor
  · intro h δ hδ
    by_cases ht : δ = ⊤
    · exact Eventually.of_forall fun _ => ht ▸ le_top
    obtain ⟨N, hN⟩ := h δ.toReal (ENNReal.toReal_pos hδ.ne' ht)
    exact eventually_atTop.2 ⟨N, fun n hn => iSup_le fun x =>
      (ENNReal.ofReal_le_iff_le_toReal ht).2 (hN n hn x).le⟩
  · intro h ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (h _ (ENNReal.ofReal_pos.2 (half_pos hε)))
    refine ⟨N, fun n hn x => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
    exact (ENNReal.ofReal_le_ofReal_iff (half_pos hε).le).1
      (le_trans (le_iSup (fun y => ENNReal.ofReal |F n y - f y|) x) (hN n hn))

theorem sup_empty :
  ∀ {E : Type u} [IsEmpty E] (g f : E → ℝ),
    (⨆ x : E, ENNReal.ofReal |g x - f x|) = 0 := by
  intro E _ g f
  simp

theorem uniform_series_iff :
  ∀ {E : Type u} (u : ℕ → E → ℝ) (f : E → ℝ),
    RealFunctionSeriesUniformHasSum u f ↔
      RealUniformConverges (fun N x => ∑ k ∈ Finset.range (N + 1), u k x) f := by
  intro E u f
  exact Iff.rfl

theorem locally_uniform_iff :
  ∀ {U : Set ℝ}, IsOpen U → Set.OrdConnected U →
    ∀ (F : ℕ → U → ℝ) (f : U → ℝ), RealLocallyUniformConverges F f ↔
      ∀ (a b : ℝ) (h : Set.Icc a b ⊆ U),
        RealUniformConverges (fun n (x : Set.Icc a b) => F n ⟨x, h x.property⟩)
          (fun x => f ⟨x, h x.property⟩) := by
  intro U _ hU F f
  constructor
  · intro h a b hab
    let i : Set.Icc a b → U := fun x => ⟨x, hab x.property⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    intro ε hε
    obtain ⟨N, hN⟩ := h (Set.range i) (isCompact_range hi) ε hε
    exact ⟨N, fun n hn x => hN n hn ⟨i x, x, rfl⟩⟩
  · intro h K hK ε hε
    rcases K.eq_empty_or_nonempty with he | hne
    · subst K
      exact ⟨0, fun _ _ x => False.elim (Set.notMem_empty _ x.property)⟩
    have hc := hK.image (continuous_subtype_val (p := fun x => x ∈ U))
    obtain ⟨a, ha, hmin⟩ := hc.exists_isLeast (hne.image _)
    obtain ⟨b, hb, hmax⟩ := hc.exists_isGreatest (hne.image _)
    have sub : Subtype.val '' K ⊆ U := by
      rintro _ ⟨x, _, rfl⟩
      exact x.property
    obtain ⟨N, hN⟩ := h a b (hU.out (sub ha) (sub hb)) ε hε
    refine ⟨N, fun n hn x => hN n hn ⟨x.val.val, ?_, ?_⟩⟩
    · exact hmin ⟨x.val, x.property, rfl⟩
    · exact hmax ⟨x.val, x.property, rfl⟩

theorem uniform_cauchy_iff :
  ∀ {E : Type u} (F : ℕ → E → ℝ),
    (∃ f : E → ℝ, RealUniformConverges F f) ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x, |F n x - F m x| < ε := by
  intro E F
  exact real_uniform_cauchy_criterion F

end FourVolumes.AN01
