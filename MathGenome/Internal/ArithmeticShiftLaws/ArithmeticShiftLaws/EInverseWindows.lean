import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.EInverseWindows
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.InverseWindows

open Filter

namespace ArithmeticShiftLaws.EInverseWindows

/-- Diagonal selection with strictly increasing indices and cutoff values. -/
theorem select : EInverseWindowsSpec.selectStatement := by
  intro s N v B L c hs hpos hN hv hc hB hsize hlim
  obtain ⟨ρ, hρ, hcut⟩ := strictMono_subseq_of_tendsto_atTop hN
  have hρlim := hρ.tendsto_atTop
  have hlim' : ∀ m, 0 < m → c / 2 ≤ L m ∧
      Tendsto (fun j => AArrayDataSpec.windowAverage s m (B m) (N (ρ j)) (v (ρ j)))
        atTop (nhds (L m)) := by
    intro m hm
    obtain ⟨hlower, hwindow⟩ := hlim m hm
    exact ⟨hlower, hwindow.comp hρlim⟩
  obtain ⟨σ, X, a, b, r₀, hσ, ha, hb, hr₀, hdiag, hdyadic⟩ :=
    ComplexShiftLimits.Companion.InverseWindows.select s (N ∘ ρ) (v ∘ ρ) B L c
      hs (fun j => hpos (ρ j)) (hN.comp hρlim) (fun j => hv (ρ j)) hc hB hsize hlim'
  exact ⟨ρ ∘ σ, X, a, b, r₀, hρ.comp hσ, hcut.comp hσ, ha, hb, hr₀, hdiag, hdyadic⟩

end ArithmeticShiftLaws.EInverseWindows
