import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiRescaled

namespace YeChenII.HiPunctureSpec

open Set DiskSpec HiRescaledSpec LimitSpec RatdefsSpec

/-- The positive-scale omitted-value alternative, equation (tr:punctured). -/
def rescaledFiberPuncture_type : Prop :=
  ∀ {d : ℕ} {f : Rat d} {u : FreeUltrafilter} {h : RescaledHistory f u}
    (α : ℝ), IsPositiveRescaledHistory h → ‖h.F 0‖ < α → α < h.α₀ →
    ∀ a ∈ disk 0 α, a ∉ h.F '' h.positiveComponent α →
      ∃ M Mi Φ Φi : ℂ → ℂ,
        D12Complex.BiholomorphicPair (disk 0 α) unitDisk M Mi ∧ M a = 0 ∧
        D12Complex.BiholomorphicPair (h.positiveComponent α)
          {w : ℂ | 0 < w.re} Φ Φi ∧
        EqOn (M ∘ h.F) (fun z => Complex.exp (-Φ z)) (h.positiveComponent α)

end YeChenII.HiPunctureSpec
