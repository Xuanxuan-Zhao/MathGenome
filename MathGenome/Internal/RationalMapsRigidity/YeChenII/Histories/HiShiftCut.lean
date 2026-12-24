import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiShiftCut
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.History
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Radius
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Uniform

namespace YeChenII

private theorem historyLevel_isHyperbolic {d : ℕ} {f : RatdefsSpec.Rat d}
    {U : ℕ → Set DiskSpec.S} (hU : IsHistorySystem f U) (i : ℕ) :
    CoverdefsSpec.IsHyperbolic (U i) := by
  have hmem : U i ∈ Set.range U := Set.mem_range_self i
  obtain ⟨hsep, l, h, _, _, hopen⟩ := hU.2.2
  obtain ⟨σ, hσ, htriple⟩ := hsep
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := htriple (U i) hmem
  have distinct {p q : DiskSpec.S} (hpq : σ ≤ DiskSpec.sphericalDist p q) : p ≠ q := by
    intro heq
    subst q
    simp only [DiskSpec.sphericalDist, D12Complex.Chordal.chordal_self, Real.arcsin_zero] at hpq
    exact (not_le_of_gt hσ) hpq
  exact isHyperbolic_of_omitsThree (U i) (hopen (U i) hmem).1
    ⟨a, ha, b, hb, c, hc, distinct hab, distinct hac, distinct hbc⟩

theorem historyCutoffBounds : HiShiftCutSpec.historyCutoffBounds_type := by
  intro d f U hU m s hbound c i hi
  obtain ⟨k, hk, hki⟩ := ENat.le_natCast_iff.mp hi
  exact (coveringRadius_mono (M := .sphere) (historyLevel_isHyperbolic hU i)
    (historyLevel_isHyperbolic hU k) (hU.1 hki) c.val).trans (hbound c k hk)

theorem shiftHistoryCutoffBounds : HiShiftCutSpec.shiftHistoryCutoffBounds_type := by
  intro d f U hU m s hbound j c
  refine ⟨shiftHistoryCutoffs_nat m c j, shiftHistoryCutoffs_top m c j, ?_⟩
  intro i hi
  by_cases htop : m c = ⊤
  · rw [shiftHistoryCutoffs_top m c j htop] at hi
    exact (not_le_of_gt (ENat.natCast_lt_top i) hi).elim
  · let k := (m c).toNat
    have hk : m c = (k : ℕ∞) := (ENat.natCast_toNat htop).symm
    obtain ⟨hshift, hmax⟩ := shiftHistoryCutoffs_nat m c j k hk
    rw [hshift, ENat.natCast_le_natCast] at hi
    have hlate : k ≤ j + i := by
      calc
        k ≤ max j k := le_max_right _ _
        _ = j + (k - j) := hmax.symm
        _ ≤ j + i := Nat.add_le_add_left hi j
    exact historyCutoffBounds hU m s hbound c (j + i)
      (ENat.le_natCast_iff.mpr ⟨k, hk, hlate⟩)

end YeChenII
