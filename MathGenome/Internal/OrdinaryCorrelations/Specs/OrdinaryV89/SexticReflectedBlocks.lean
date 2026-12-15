import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSingleRow
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticPowerfulRows
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZExtract

namespace OrdinaryV89.SexticReflectedBlocks.Spec

open LocalUniformity LocalUniformity.Eisenstein
open CompletedSpec ReflectSpec ZMaskSpec ZLocalReflectionSpec
open ZExtractSpec (DualIndex dualNorm dualWeight)
open scoped BigOperators
open Classical

noncomputable section

def activeStatement : Prop :=
  ∀ {moduli S} {D : ResidueData moduli S} {h₀ L} (A : Row D h₀ L)
    (I : NonzeroIdeal) (u : Integerˣ) (t d m : NonzeroIdeal),
    I.val = principal A.k.val →
    SexticPowerfulRows.Spec.RowSplit S A.f.val I A.k.val (u,t,d,m) →
    ∀ s : AllowedSubset A, ∃ U E : Finset NonzeroIdeal,
      (∀ P, P ∈ U ↔ P.val.IsPrime ∧ m.val ≤ P.val) ∧
      Disjoint U E ∧ activeIdeals s = U ∪ E ∧
      (∀ P ∈ U, exponent P (elementIdeal _ A.hw) = 1) ∧
      (∀ P ∈ E, P.val.IsPrime ∧ P.val ∉ S ∧ t.val * A.f.val.val ≤ P.val ∧
        (exponent P (elementIdeal _ A.hw)).val =
          (idealValuation P.val t + idealValuation P.val d + 4 * idealValuation P.val A.f.val) % 6) ∧
      activeProduct (activeIdeals s) = normalizedGenerator m * activeProduct E ∧
      ∀ h : Integer,
        (∏ P ∈ U, localFactor P 1 (Ideal.Quotient.mk P.val h)) =
          quadraticSymbol m h

def localBoundStatement : Prop :=
  ∀ (P : NonzeroIdeal), P.val.IsPrime → (6 : Integer) ∉ P.val →
    ∀ h : Integer,
      localFactor P 4 (Ideal.Quotient.mk P.val h) =
        (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹ *
          (-1 + if h ∈ P.val then (idealNorm P : ℂ) else 0) ∧
      localFactor P 0 (Ideal.Quotient.mk P.val h) =
        (Real.sqrt (idealNorm P : ℝ) : ℂ)⁻¹ * localSymbolPower 6 P (-2) h ∧
      ∀ j : Fin 6, ‖localFactor P j (Ideal.Quotient.mk P.val h)‖ ≤
        Real.sqrt (idealNorm P : ℝ)

/-- The conductor norm factors exactly, before absorbing the fixed period
into the bound for the dual scale. -/
def denominatorStatement : Prop :=
  ∀ (L cF : Integer), L ≠ 0 → cF ∣ L →
    ∀ (t f m : NonzeroIdeal) (E : Finset NonzeroIdeal),
      SexticPowerfulRows.Spec.Powerful t →
      (∀ P ∈ E, P.val.IsPrime ∧ t.val * f.val ≤ P.val) →
      ∀ M Y : ℝ, 1 ≤ M → InDyadicBand M (idealNorm m : ℝ) → 0 < Y →
        let qE := normSquared (embedding (activeProduct E))
        let qF := normSquared (embedding cF)
        let qL := normSquared (embedding L)
        let qc := normSquared (embedding (cF * (normalizedGenerator m * activeProduct E)))
        qE ≤ (idealNorm f : ℝ) * Real.sqrt (idealNorm t : ℝ) ∧
        qc = (idealNorm m : ℝ) * (qF * qE) ∧
        qc ^ 2 / Y ≤ 4 * qL ^ 2 * M ^ 2 * (idealNorm f : ℝ) ^ 2 * idealNorm t / Y

abbrev BlockRows {S : Set (Ideal Integer)} (f : NonzeroIdeal) (u : Integerˣ)
    (t d : NonzeroIdeal) (H M : ℝ) :=
  {p : SexticRows.Spec.rowIndexValue H × NonzeroIdeal //
    SexticPowerfulRows.Spec.RowSplit S f
      (elementIdeal p.1.val.val p.1.val.property) p.1.val.val (u,t,d,p.2) ∧
    InDyadicBand M (idealNorm p.2 : ℝ)}

/-- Common reflected coefficients on a block, with an exact sum and the row's
quadratic factor at the reconstructed frequency. -/
def blocksStatement : Prop :=
  ∀ {moduli S} (D₀ : ResidueData moduli S) (ξ : ResidueCharacter D₀)
    (ratios : CompactRatios) (hUpper ε : ℝ), 0 < ε →
    ∃ C : ℝ, 0 < C ∧
    ∀ (f : SquarefreeGoodIdeal S) (D R F H : ℝ),
      SexticRows.Spec.rangeValue ratios hUpper f D R F H →
      R < D ^ (1 / 100 : ℝ) → F < D ^ (1 / 100 : ℝ) →
      ∀ (u : Integerˣ) (t d : NonzeroIdeal) (J M : ℝ),
        1 ≤ J → 1 ≤ M → M ≤ H / J →
        t ∈ SexticPowerfulRows.Spec.powerfulBand J →
        let Rows := BlockRows (S := S) f.val.val u t d H M
        ∃ (N : ℕ) (e : Fin N → NonzeroIdeal) (κ : Fin N → ℝ)
          (a : Fin N → DualIndex S → ℂ) (s : Fin N → Rows → ℂ),
          (N : ℝ) ≤ C * D ^ ε ∧
          (∀ i, CoeffSpec.Squarefree (e i) ∧
            (∀ P, idealValuation P (e i) ≠ 0 → P ∈ S) ∧
            0 < κ i ∧ κ i ≤ C * F ^ 2 * J ∧
            ∀ z, ‖a i z‖ ≤ C * Real.sqrt (F * Real.sqrt J) * dualWeight z) ∧
          (∀ i p, ‖s i p‖ ≤ C) ∧
          ∀ (p : Rows) (B : CompactRatios) (V : Test B) (Y : PositiveScale),
            let m := p.val.2
            let h := fun i (z : DualIndex S) =>
              (z.unit : Integer) * ramifiedInteger ^ z.ramification *
                (normalizedGenerator (e i) * normalizedGenerator z.n.val.val) *
                normalizedGenerator z.b ^ 3
            let term := fun i z => a i z * quadraticSymbol m (h i z) *
              ZGammaSpec.sharp V.val (dualNorm z * Y.val / (κ i * (idealNorm m : ℝ) ^ 2))
            (∀ i, Summable (term i)) ∧
            SexticRows.Spec.tValue D₀ ξ p.val.1.val f.val V Y =
              ∑ i : Fin N, s i p * ∑' z : DualIndex S, term i z

end
end OrdinaryV89.SexticReflectedBlocks.Spec
