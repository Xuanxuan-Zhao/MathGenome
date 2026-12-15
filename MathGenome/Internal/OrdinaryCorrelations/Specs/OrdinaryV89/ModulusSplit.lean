import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.TransferData
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pieces

open Filter LocalUniformity
open scoped BigOperators

namespace OrdinaryV89.ModulusSplitSpec

open TerminalDataSpec
open SpScaleSpec
open Classical

noncomputable section

abbrev coefficient := @PiecesSpec.coefficient
abbrev characterCoefficient := @PiecesSpec.characterCoefficient

def coefficientType := type_of% @coefficient
def characterCoefficientType := type_of% @characterCoefficient

/-- Bounds for the unit-character averages, with the synthesis identity on
positive real arguments. -/
def coefficientBoundsStatement : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (Ω : Finset ℝ) (c : ZMod Q → ℝ → ℂ),
    IsPieceSpectrum Ω c →
    ∀ (d : ℕ) (χ : DirichletCharacter ℂ Q),
      (∀ τ ∈ Ω, ‖coefficient c d χ τ‖ ≤ 1) ∧
      (∀ u : ℝ, 0 < u → ‖characterCoefficient Ω c d χ u‖ ≤ 1) ∧
      (∀ u : ℝ, 0 < u → characterCoefficient Ω c d χ u =
        ∑ τ ∈ Ω, coefficient c d χ τ *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ)))

/-- Cost of deleting draw products that share a prime with the modulus. -/
def coprimeDeletionStatement : Prop :=
  ∀ {ι : Type*} (F : Filter ι) (t : TerminalParameters)
    (X Y h P : ι → ℝ) (ν : ι → ℕ → ℝ),
    TransferDataSpec.IsTerminalData F t X Y h P ν →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ i in F, ∀ (Q N : ℕ), IsModulus t (X i) Q →
        ∀ S ⊆ initialSegment N,
          ∑ n ∈ S, |W t (X i) (P i) (ν i) n - coprimeW t (X i) (P i) (ν i) Q n| ≤
            K * (N : ℝ) * L (X i) ^ (-t.aStar + ε)

/-- Cost, for the coprime weight, of deleting the large modulus parts. -/
def modulusTailStatement : Prop :=
  ∀ {ι : Type*} (F : Filter ι) (t : TerminalParameters)
    (X Y h P : ι → ℝ) (ν : ι → ℕ → ℝ),
    TransferDataSpec.IsTerminalData F t X Y h P ν →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ i in F, ∀ (Q N : ℕ), IsModulus t (X i) Q →
        ∀ S ⊆ initialSegment N,
          ∑ n ∈ S.filter (fun n => L (X i) < (modulusPart Q n : ℝ)),
            coprimeW t (X i) (P i) (ν i) Q n ≤ K * (N : ℝ) * L (X i) ^ (-(1 / 4 : ℝ) + ε)

/-- Total absolute weight error. For a long range with upper endpoint bY,
take N = floor(bY); the subset can be the union of disjoint piece samples. -/
def totalDeletionStatement : Prop := by
  classical
  exact ∀ {ι : Type*} (F : Filter ι) (t : TerminalParameters)
    (X Y h P : ι → ℝ) (ν : ι → ℕ → ℝ),
    TransferDataSpec.IsTerminalData F t X Y h P ν →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ i in F, ∀ (Q N : ℕ), IsModulus t (X i) Q →
        ∀ S ⊆ initialSegment N,
          (∑ n ∈ S, |W t (X i) (P i) (ν i) n -
            (if (modulusPart Q n : ℝ) ≤ L (X i)
              then coprimeW t (X i) (P i) (ν i) Q n else 0)|) ≤
            K * (N : ℝ) * (L (X i) ^ (-t.aStar + ε) + L (X i) ^ (-(1 / 4 : ℝ) + ε))

/-- The surviving piece sum after extracting the full modulus part and
expanding on the unit group. Characters vanish on excluded cofactors. -/
def pieceExpansionStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) (Q : ℕ) [NeZero Q] (Ω : Finset ℝ)
    (c : ZMod Q → ℝ → ℂ) (x : ℝ),
    TransferDataSpec.IsAdmissible t → 1 ≤ L X → IsCommonSpectrum t X Y Q Ω →
    IsPieceSpectrum Ω c → IsRemainder t X r a →
    let l := pieceLength t X h
    (∑ n ∈ (PiecesSpec.samples x (x + l)).filter (fun n => (modulusPart Q n : ℝ) ≤ L X),
      r n * (coprimeW t X P ν Q n : ℂ) * spectrumValue Ω c (n : ZMod Q) (n : ℝ)) =
    ∑ d ∈ (initialSegment ⌊L X⌋₊).filter (IsSupportedOnModulus Q),
      ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
        DilSpec.dilationCoefficient a d * archimedeanTwist τ d * coefficient c d χ τ *
          ∑ m ∈ PiecesSpec.samples (x / d) ((x + l) / d),
            r m * χ (m : ZMod Q) * (coprimeW t X P ν Q m : ℂ) * archimedeanTwist τ m

end

end OrdinaryV89.ModulusSplitSpec
