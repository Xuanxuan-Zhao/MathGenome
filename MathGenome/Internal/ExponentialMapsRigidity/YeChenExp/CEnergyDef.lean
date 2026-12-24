import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CEnergyDef
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeightDef

noncomputable section

open scoped ENNReal

namespace YeChenExp

abbrev EnergyInterval : Specs.YeChenExp.CEnergyDef.EnergyInterval_type :=
  Specs.YeChenExp.CEnergyDef.EnergyInterval

abbrev intervalEnergy : Specs.YeChenExp.CEnergyDef.intervalEnergy_type :=
  Specs.YeChenExp.CEnergyDef.intervalEnergy

abbrev intervalMaxHeight : Specs.YeChenExp.CEnergyDef.intervalMaxHeight_type :=
  Specs.YeChenExp.CEnergyDef.intervalMaxHeight

abbrev intervalLagCount : Specs.YeChenExp.CEnergyDef.intervalLagCount_type :=
  Specs.YeChenExp.CEnergyDef.intervalLagCount

abbrev ShortIntervalMultiplicityBound :
    Specs.YeChenExp.CEnergyDef.ShortIntervalMultiplicityBound_type :=
  Specs.YeChenExp.CEnergyDef.ShortIntervalMultiplicityBound

abbrev centralLogRadiusDrop : Specs.YeChenExp.CEnergyDef.centralLogRadiusDrop_type :=
  Specs.YeChenExp.CEnergyDef.centralLogRadiusDrop

abbrev intervalSigma : Specs.YeChenExp.CEnergyDef.intervalSigma_type :=
  Specs.YeChenExp.CEnergyDef.intervalSigma

theorem energyInterval_height_lt_top
    (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi : ℕ) (rStar : ℝ)
    (h : EnergyInterval c Γ x q m lo hi rStar)
    (t : ℕ) (ht : t ∈ Finset.Icc lo hi) : lagHeight c Γ x q m t < ⊤ := by
  obtain ⟨_, hadm, _, _, hhi, hrStar, hmarks⟩ := h
  have htq := (Finset.mem_Icc.mp ht).2.trans hhi
  have hmark : lagPoint c x q t ≠ 0 := by
    intro hzero
    have hle := hmarks t ht
    change rStar ≤ ‖lagPoint c x q t‖ at hle
    simp [hzero, hrStar.not_ge] at hle
  exact lt_top_iff_ne_top.mpr fun htop =>
    hmark ((lagHeight_eq_top_iff c Γ x q m t hadm htq).mp htop)

theorem intervalMaxHeight_spec
    (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m lo hi : ℕ) (hlohi : lo ≤ hi) :
    (∃ t ∈ Finset.Icc lo hi, intervalMaxHeight c Γ x q m lo hi =
      (lagHeight c Γ x q m t).toReal) ∧
    ∀ t ∈ Finset.Icc lo hi, (lagHeight c Γ x q m t).toReal ≤
      intervalMaxHeight c Γ x q m lo hi := by
  have hnonempty : (Finset.Icc lo hi).Nonempty := Finset.nonempty_Icc.mpr hlohi
  unfold intervalMaxHeight Specs.YeChenExp.CEnergyDef.intervalMaxHeight
  rw [dite_eq_left hnonempty]
  exact ⟨Finset.exists_mem_eq_sup' _ _, fun _ ht =>
    Finset.le_sup' (fun t => (lagHeight c Γ x q m t).toReal) ht⟩

end YeChenExp
