import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.MovingRealization
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MovingPower
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.LiftRealization

namespace ComplexShiftLimits.MovingRealization

theorem realization : MovingRealizationSpec.realizationStatement := by
  classical
  intro r χ w d β ρ hadm S hS P v
  obtain ⟨hw, hρ, _⟩ := hadm
  let B : ℕ := P.sup (fun p => p.val)
  let old (n : ℕ) : Circle :=
    if h : ∃ p : P, p.val.val = n then v h.choose ^ (r : ℕ) else 1
  obtain ⟨F, N, hF, hN, hNS, hlimit⟩ :=
    MovingPower.realization χ w hw d β ρ hρ S hS B old
  have hroot (p : P) : v p ^ (r : ℕ) = F p.val.val := by
    have hp : p.val.val ≤ B := Finset.le_sup p.property
    have h : ∃ q : P, q.val.val = p.val.val := ⟨p, rfl⟩
    have hchoose : h.choose = p := Subtype.ext (Subtype.ext h.choose_spec)
    simpa only [old, dite_eq_left h, hchoose] using (hF p.val.val p.val.property hp).symm
  obtain ⟨f, hf, hlift⟩ := prescribedPrimeLift r F P v hroot
  exact ⟨f, N, hf, hN, hNS, hlift.2 N _ hlimit⟩

end ComplexShiftLimits.MovingRealization
