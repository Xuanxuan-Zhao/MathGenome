import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZMuRows

namespace LocalUniformity.Eisenstein.MuZSpec

open RowsSpec FixedSpec
open scoped BigOperators

noncomputable section

/-- The untwisted smoothed Möbius sum over good squarefree nonzero ideals. -/
def mobiusSum {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (W : ℝ → ℂ) (v D : ℝ) : ℂ :=
  ∑ᶠ n : columnIndices S (v * D) (fun _ => True),
    (idealMobius n.val : ℂ) * fixedValue ξ n.val * W ((idealNorm n.val : ℝ) / D)

/-- The bound (z-musave) with a fixed derivative order and uniform constants
for test functions on each fixed compact support. -/
def mobiusSavingStatement : Prop :=
  ∃ j : ℕ, ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer))
    (S : Set (Ideal Integer)) (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∃ C : ℝ, 0 < C ∧ ∀ (ξ : Character M hm) (W : ℝ → ℂ), smoothSupported I W →
      ∀ (B D : ℝ), 0 ≤ B → HasCjBound j Set.univ W B → 1 ≤ D →
        ‖mobiusSum S ξ W I.upper D‖ ≤ C * D ^ ((47 : ℝ) / 48) * B

/-- The prime-row estimate in (z-musave) before absorbing the power loss. -/
def mobiusSavingWithLossStatement : Prop :=
  ∃ j : ℕ, ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer))
    (S : Set (Ideal Integer)) (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (ξ : Character M hm) (W : ℝ → ℂ), smoothSupported I W →
      ∀ (B D : ℝ), 0 ≤ B → HasCjBound j Set.univ W B → 2 ≤ D →
        let H : ℝ := D ^ ((33 : ℝ) / 32)
        ‖mobiusSum S ξ W I.upper D‖ ≤
          C * D ^ ε * (D ^ ((1 : ℝ) / 2) * H ^ ((11 : ℝ) / 24) +
            D * H ^ (-(1 : ℝ) / 12)) * B

end

end LocalUniformity.Eisenstein.MuZSpec
