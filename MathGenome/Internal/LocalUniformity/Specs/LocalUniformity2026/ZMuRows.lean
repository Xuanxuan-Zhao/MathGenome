import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Rows

namespace LocalUniformity.Eisenstein.ZMuRowsSpec

open RowsSpec FixedSpec
open scoped BigOperators

noncomputable section

/-- The Möbius row sum over good squarefree ideals, using the conjugate sextic symbol. -/
def mobiusRowSum {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (W : ℝ → ℂ)
    (v D : ℝ) (z : Integer) : ℂ :=
  ∑ᶠ n : columnIndices S (v * D) (fun _ => True),
    (idealMobius n.val : ℂ) * fixedValue ξ n.val * star (sexticSymbol n.val z) *
      W ((idealNorm n.val : ℝ) / D)

/-- The mean-square bound in (z-muavg), with the derivative order chosen
before the test and the positive loss exponent. -/
def mobiusRowsStatement : Prop :=
  ∃ j : ℕ, ∀ (I : CompactRatios) (moduli : Finset (Ideal Integer))
    (S : Set (Ideal Integer)) (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
    ValidExclusions moduli S → AdmissibleModulus moduli S M →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (ξ : Character M hm) (W : ℝ → ℂ), smoothSupported I W →
      ∀ (B D : ℝ), 0 ≤ B → HasCjBound j Set.univ W B → 2 ≤ D →
        let H : ℝ := D ^ ((33 : ℝ) / 32)
        (∑ᶠ z : rowIndices H, ‖mobiusRowSum S ξ W I.upper D z.val‖ ^ 2) ≤
          C * D ^ ε * H * D * B ^ 2

end

end LocalUniformity.Eisenstein.ZMuRowsSpec
