import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.Samehistory
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.LevelGeometry

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.IndTwo
open Set Function Filter

namespace YeChenII

private theorem twoLevelRadius_le_max {d : ℕ} (f : Rat d) (H : Fin 2 → Set S)
    (i : Fin 2) (j : ℕ) (z : S) :
    HiTwoDefsSpec.twoLevelRadius f H i j z ≤ HiTwoDefsSpec.maxLevelRadius f H j z := by
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem samehistory_conditional :
    IndTwoSpec.ind_two_type → SamehistorySpec.samehistory_type := by
  intro hind d f xStar H σ hH hσ
  obtain ⟨⟨C, hC, compare⟩, _, ⟨a, l, h, ha, hl, hh, disk⟩⟩ := hind f xStar H σ hH hσ
  refine ⟨a, C, ha, hC, ?_⟩
  intro z j i hsep k u hk M x hlanding
  obtain ⟨hmem, _, _, hlandsep⟩ := disk z j i hsep k u hk _ hlanding
  have hs : HiTwoDefsSpec.IsLevelSeparated f H σ i (j + M) x := by
    change σ ≤ DiskSpec.sphericalDistToSet ((f.val^[j + M]) x) (H i)
    rw [iterate_add_apply]
    exact hlandsep
  have hsource : (f.val^[j + M]) x ∉ H i := by
    rw [iterate_add_apply]
    exact hmem
  have hJ : MapsTo f.val (DynSpec.juliaSet f) (DynSpec.juliaSet f) := by
    intro y hy
    change y ∈ f.val ⁻¹' DynSpec.juliaSet f
    rwa [juliaSet_preimage f]
  refine ⟨?_, fun t _ hx => hJ.iterate (M - t) hx, (compare x (j + M) i hs).1, ?_⟩
  · intro t ht
    change (f.val^[j + t]) ((f.val^[M - t]) x) ∉ H i
    rw [← iterate_add_apply, Nat.add_assoc, Nat.add_sub_of_le ht]
    exact hsource
  · intro t c
    exact twoLevelRadius_le_max f H i (j + t) c

private theorem radius_nonneg (U : Set S) (z : S) :
    0 ≤ CoverdefsSpec.coveringRadius U z := by
  unfold CoverdefsSpec.coveringRadius
  split
  · exact D12Complex.SphericalDerivative.sphericalDeriv_nonneg _ _
  · exact le_rfl

private theorem twoLevel_thick {d : ℕ} (f : Rat d) (xStar : S) (H : Fin 2 → Set S)
    (hH : HiTwoDefsSpec.IsTwoLevelSystem f xStar H) :
    CoverdefsSpec.IsUniformlyThick
      (range fun p : Fin 2 × ℕ => HiTwoDefsSpec.twoLevelDomain f H p.1 p.2) := by
  have thick (i : Fin 2) := levelDomain_thick f (H i) (hH.2 i).1
  obtain ⟨⟨s₀, hs₀, trip₀⟩, l₀, h₀, hl₀, hh₀, cmp₀⟩ := thick 0
  obtain ⟨⟨s₁, hs₁, trip₁⟩, l₁, h₁, hl₁, hh₁, cmp₁⟩ := thick 1
  refine ⟨⟨min s₀ s₁, lt_min hs₀ hs₁, ?_⟩,
    min l₀ l₁, max h₀ h₁, lt_min hl₀ hl₁,
    hh₀.trans_le (le_max_left _ _), ?_⟩
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    have triple (s t : ℝ) (hst : s ≤ t) (U : Set S)
        (ht : ∃ a ∈ Uᶜ, ∃ b ∈ Uᶜ, ∃ c ∈ Uᶜ, t ≤ sphericalDist a b ∧
          t ≤ sphericalDist a c ∧ t ≤ sphericalDist b c) :
        ∃ a ∈ Uᶜ, ∃ b ∈ Uᶜ, ∃ c ∈ Uᶜ, s ≤ sphericalDist a b ∧
          s ≤ sphericalDist a c ∧ s ≤ sphericalDist b c := by
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := ht
      exact ⟨a, ha, b, hb, c, hc, hst.trans hab, hst.trans hac, hst.trans hbc⟩
    fin_cases i
    · exact triple _ _ (min_le_left _ _) _ (trip₀ _ (mem_range_self j))
    · exact triple _ _ (min_le_right _ _) _ (trip₁ _ (mem_range_self j))
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    have compare (l h : ℝ) (hl : min l₀ l₁ ≤ l) (hh : h ≤ max h₀ h₁) (U : Set S)
        (hU : IsOpen U ∧ ∀ z ∈ U,
          l * CoverdefsSpec.coveringRadius U z ≤ CoverdefsSpec.boundaryDistance U z ∧
          CoverdefsSpec.boundaryDistance U z ≤ h * CoverdefsSpec.coveringRadius U z) :
        IsOpen U ∧ ∀ z ∈ U,
          min l₀ l₁ * CoverdefsSpec.coveringRadius U z ≤ CoverdefsSpec.boundaryDistance U z ∧
          CoverdefsSpec.boundaryDistance U z ≤ max h₀ h₁ * CoverdefsSpec.coveringRadius U z := by
      refine ⟨hU.1, fun z hz => ?_⟩
      obtain ⟨hlo, hhi⟩ := hU.2 z hz
      exact ⟨(mul_le_mul_of_nonneg_right hl (radius_nonneg U z)).trans hlo,
        hhi.trans (mul_le_mul_of_nonneg_right hh (radius_nonneg U z))⟩
    fin_cases i
    · exact compare _ _ (min_le_left _ _) (le_max_left _ _) _ (cmp₀ _ (mem_range_self j))
    · exact compare _ _ (min_le_right _ _) (le_max_right _ _) _ (cmp₁ _ (mem_range_self j))

theorem samehistory_uniform_conditional : SamehistorySpec.samehistory_uniform_type := by
  intro d f xStar H hH
  have hthick := twoLevel_thick f xStar H hH
  have hsystem (i : Fin 2) (j : ℕ) :
      HistorySpec.IsHistorySystem f (HistorySpec.historyLevel f (H i) j) := by
    refine ⟨antitone_nat_of_succ_le (fun l => ?_), fun l => ?_, ?_⟩
    · exact (levelDomain_relations f (H i) (hH.2 i).1 (j + l)).2.2
    · ext z
      change (f.val^[j + l]) z ∉ H i ↔ (f.val^[j + 0]) ((f.val^[l]) z) ∉ H i
      rw [iterate_add_apply, Nat.add_zero]
    have hsub : range (HistorySpec.historyLevel f (H i) j) ⊆
        range (fun p : Fin 2 × ℕ => HiTwoDefsSpec.twoLevelDomain f H p.1 p.2) := by
      rintro U ⟨l, rfl⟩
      exact ⟨(i, j + l), rfl⟩
    obtain ⟨⟨s, hs, ht⟩, l, r, hl, hr, hcmp⟩ := hthick
    exact ⟨⟨s, hs, fun U hU => ht U (hsub hU)⟩, l, r, hl, hr, fun U hU => hcmp U (hsub hU)⟩
  have htail (ε : ℝ) (hε : 0 < ε) : ∃ N : ℕ, ∀ (i : Fin 2) (j : ℕ), N ≤ j →
      ∀ z ∈ DynSpec.juliaSet f, |HiTwoDefsSpec.twoLevelRadius f H i j z| < ε := by
    have decay (i : Fin 2) := (levelRadius_decay f (H i) (hH.2 i).1).2 ε hε
    obtain ⟨N₀, h₀⟩ := decay 0
    obtain ⟨N₁, h₁⟩ := decay 1
    refine ⟨max N₀ N₁, fun i j hj z hz => ?_⟩
    have hnonneg : 0 ≤ HiTwoDefsSpec.twoLevelRadius f H i j z := radius_nonneg _ _
    rw [abs_of_nonneg hnonneg]
    fin_cases i
    · exact h₀ j ((le_max_left _ _).trans hj) z hz
    · exact h₁ j ((le_max_right _ _).trans hj) z hz
  refine ⟨hthick, hsystem, htail, ?_⟩
  intro u j hj ε hε
  obtain ⟨N, hN⟩ := htail ε hε
  filter_upwards [tendsto_atTop.1 hj N] with n hn i l z hz
  exact hN i (j n + l) (hn.trans (Nat.le_add_right _ _)) z hz

end YeChenII

theorem _root_.«YeChenII».«samehistory» : _root_.«YeChenII».«SamehistorySpec».«samehistory_type» :=
  @_root_.«YeChenII».«samehistory_conditional» (@_root_.«YeChenII».«ind_two»)
theorem _root_.«YeChenII».«samehistory_uniform» : _root_.«YeChenII».«SamehistorySpec».«samehistory_uniform_type» :=
  @_root_.«YeChenII».«samehistory_uniform_conditional»
