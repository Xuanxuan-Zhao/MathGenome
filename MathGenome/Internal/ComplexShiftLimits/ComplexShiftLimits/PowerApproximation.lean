import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PowerApproximation
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ApproximationAlgebra
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.MomentInverse
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.PowerLift

open Filter
open scoped BigOperators

namespace ComplexShiftLimits

universe u

/-- A positive power index gives a fixed primitive twist approximation along
a subsequence of the very cutoffs defining the observed law. -/
theorem powerApproximation : PowerApproximationSpec.powerApproximationStatement.{u} := by
  classical
  intro f N X hlim hr
  obtain ⟨B, c, _, hB, _, hsum⟩ := PowerLift.finiteGcdWitness X hr
  let v : B → ShiftSpec.Phase := fun b => f ^ (b : ℤ)
  have hper (b : B) :
      ∃ C : ℝ, ∀ j : ℕ, ∃ (χ : ResidueSpec.ModelCharacter) (t : ℝ),
        (χ.character.conductor : ℝ) ≤ C ∧
        ShiftSpec.delta (N j : ℕ) (v b) (ResidueSpec.characterStar χ * ShiftSpec.twist t) ≤ C ∧
        |t| ≤ ((N j : ℕ) : ℝ) ^ C := by
    obtain ⟨hb, H, a, h, hh, ha, hm⟩ := hB b.property
    obtain ⟨C, _, hC⟩ := momentInverse f N X hlim H a hm
    refine ⟨C, fun j => ?_⟩
    obtain ⟨χ, t, hχ, ht, _, hd⟩ := hC j h hh (ha ▸ hb)
    exact ⟨χ, t, hχ, by simpa only [v, ha, Companion.AnalyticDataSpec.twistPhase] using hd, ht⟩
  choose C χ t h using hper
  let D : ℝ := ∑ b : B, max 0 (C b)
  have hD (b : B) : C b ≤ D :=
    (le_max_right _ _).trans
      (Finset.single_le_sum (fun i _ => le_max_left 0 (C i)) (Finset.mem_univ b))
  have hcommon : ∀ᶠ j in atTop, ∀ b : B,
      ((χ b j).character.conductor : ℝ) ≤ D ∧
      ShiftSpec.delta (N j : ℕ) (v b)
        (ResidueSpec.characterStar (χ b j) * ShiftSpec.twist (t b j)) ≤ D ∧
      |t b j| ≤ ((N j : ℕ) : ℝ) ^ D := by
    refine Eventually.of_forall fun j b => ?_
    obtain ⟨hχ, hd, ht⟩ := h b j
    have hN : (1 : ℝ) ≤ ((N j : ℕ) : ℝ) := Nat.one_le_cast.mpr (N j).pos
    exact ⟨hχ.trans (hD b), hd.trans (hD b),
      ht.trans (Real.rpow_le_rpow_of_exponent_le hN (hD b))⟩
  obtain ⟨σ, ξ, hσ, _, hξ⟩ :=
    ApproximationAlgebra.simultaneousFixedCharacters N v χ t D hlim.1 hcommon
  let m : B → ℤ := fun b => c b
  let combined (j : ℕ) := ∑ b : B, (m b : ℝ) * t b (σ j)
  obtain ⟨ψ, _, E, hE⟩ := ApproximationAlgebra.fixedCharacterCombinations
    (N ∘ σ) v ξ (fun b => t b ∘ σ) m (hlim.1.comp hσ.tendsto_atTop) hξ
  have hpower : (∏ b : B, v b ^ m b) = f ^ PowerIndexSpec.powerIndex X := by
    simp only [v, m, ← zpow_mul']
    let φ := zpowersHom ShiftSpec.Phase f
    change (∏ b : B, φ (Multiplicative.ofAdd (c b * (b : ℤ)))) = _
    rw [← map_prod, ← ofAdd_sum, Finset.sum_coe_sort B (fun b => c b * b), hsum]
    exact zpow_natCast _ _
  rw [hpower] at hE
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hE
  let τ : ℕ → ℕ := fun j => σ (J + j)
  have hτ : StrictMono τ := fun _ _ hij => hσ (Nat.add_lt_add_left hij J)
  refine ⟨τ, ψ, fun j => combined (J + j), E, hτ,
    ⟨hlim.1.comp hτ.tendsto_atTop, hlim.2.comp hτ.tendsto_atTop⟩, ?_, ?_⟩
  · intro j
    exact hJ (J + j) (Nat.le_add_right J j)
  · intro T _ data L hdata
    exact hdata.comp hτ.tendsto_atTop

end ComplexShiftLimits
