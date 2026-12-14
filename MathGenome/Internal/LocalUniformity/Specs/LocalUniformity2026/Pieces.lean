import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TerminalData
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas

open Filter
open scoped BigOperators

namespace LocalUniformity.PiecesSpec

open TerminalDataSpec
noncomputable section
open Classical

/-- Positive integer samples of the real interval `(x,y]`. -/
def samples (x y : ℝ) : Finset ℕ :=
  (initialSegment ⌊y⌋₊).filter fun n => x < (n : ℝ)

/-- The unit-character coefficient of a single frequency in the sampled residue (db). -/
def coefficient {Q : ℕ} [NeZero Q] (c : ZMod Q → ℝ → ℂ)
    (d : ℕ) (χ : DirichletCharacter ℂ Q) (τ : ℝ) : ℂ :=
  (∑ b : (ZMod Q)ˣ, c ((d : ZMod Q) * (b : ZMod Q)) τ * conjugate (χ b)) /
    (Q.totient : ℂ)

/-- The unit-character coefficient before separating frequencies. -/
def characterCoefficient {Q : ℕ} [NeZero Q] (Ω : Finset ℝ)
    (c : ZMod Q → ℝ → ℂ) (d : ℕ) (χ : DirichletCharacter ℂ Q) (u : ℝ) : ℂ :=
  (∑ b : (ZMod Q)ˣ, spectrumValue Ω c ((d : ZMod Q) * (b : ZMod Q)) u *
    conjugate (χ b)) / (Q.totient : ℂ)

def coefficientType := type_of% @coefficient
def characterCoefficientType := type_of% @characterCoefficient

def coefficientBoundsStatement : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (Ω : Finset ℝ) (c : ZMod Q → ℝ → ℂ),
    IsPieceSpectrum Ω c →
    ∀ (d : ℕ) (χ : DirichletCharacter ℂ Q),
      (∀ τ ∈ Ω, ‖coefficient c d χ τ‖ ≤ 1) ∧
      (∀ u : ℝ, 0 < u → ‖characterCoefficient Ω c d χ u‖ ≤ 1) ∧
      (∀ u : ℝ, 0 < u → characterCoefficient Ω c d χ u =
        ∑ τ ∈ Ω, coefficient c d χ τ *
          Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ)))

/-- Uniform long cost of deleting the noncoprime initial draw products.
A subset can be the union of all samples from a disjoint list of pieces.
Taking `N = floor(cY)` gives the bound on any fixed positive multiple range. -/
def coprimeDeletionStatement : Prop :=
  ∀ {ι : Type*} (F : Filter ι) (t : TerminalParameters)
    (X Y h P : ι → ℝ) (ν : ι → ℕ → ℝ),
    IsTerminalData F t X Y h P ν →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ i in F, ∀ (Q N : ℕ), IsModulus t (X i) Q →
        ∀ S ⊆ initialSegment N,
          ∑ n ∈ S, |W t (X i) (P i) (ν i) n - coprimeW t (X i) (P i) (ν i) Q n| ≤
            K * (N : ℝ) * SpScaleSpec.L (X i) ^ (-t.aStar + ε)

/-- Uniform long cost of the tail of the modulus part, on arbitrary subsets
of a long range of positive integers. -/
def modulusTailStatement : Prop :=
  ∀ {ι : Type*} (F : Filter ι) (t : TerminalParameters)
    (X Y h P : ι → ℝ) (ν : ι → ℕ → ℝ),
    IsTerminalData F t X Y h P ν →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ᶠ i in F, ∀ (Q N : ℕ), IsModulus t (X i) Q →
        ∀ S ⊆ initialSegment N,
          ∑ n ∈ S.filter (fun n => SpScaleSpec.L (X i) < (modulusPart Q n : ℝ)),
            coprimeW t (X i) (P i) (ν i) Q n ≤
              K * (N : ℝ) * SpScaleSpec.L (X i) ^ (-(1 / 4 : ℝ) + ε)

/-- Exact character and frequency expansion on a single piece. Since the
identity is pointwise in the piece data, it holds for every member of any list
with common modulus and spectrum. -/
def pieceExpansionStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℝ) (ν : ℕ → ℝ)
    (r a : ArithmeticSequence) (Q : ℕ) [NeZero Q] (Ω : Finset ℝ)
    (c : ZMod Q → ℝ → ℂ) (x : ℝ),
    IsAdmissible t → 1 ≤ SpScaleSpec.L X → IsCommonSpectrum t X Y Q Ω →
    IsPieceSpectrum Ω c → IsRemainder t X r a →
    let l := pieceLength t X h
    (∑ n ∈ (samples x (x + l)).filter (fun n => (modulusPart Q n : ℝ) ≤ SpScaleSpec.L X),
      r n * (coprimeW t X P ν Q n : ℂ) * spectrumValue Ω c (n : ZMod Q) (n : ℝ)) =
    ∑ d ∈ (initialSegment ⌊SpScaleSpec.L X⌋₊).filter (IsSupportedOnModulus Q),
      ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
        DilSpec.dilationCoefficient a d * archimedeanTwist τ d * coefficient c d χ τ *
          ∑ m ∈ samples (x / d) ((x + l) / d),
            r m * χ (m : ZMod Q) * (coprimeW t X P ν Q m : ℂ) * archimedeanTwist τ m

end
end LocalUniformity.PiecesSpec
