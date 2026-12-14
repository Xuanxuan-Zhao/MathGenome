import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PerronError
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pieces

open Filter MeasureTheory Set
open scoped BigOperators

namespace LocalUniformity.DisjointErrorSpec

open TerminalDataSpec PerronErrorSpec

noncomputable section
open Classical

def smallDivisors (L : ℝ) (Q : ℕ) : Finset ℕ :=
  (initialSegment ⌊L⌋₊).filter (IsSupportedOnModulus Q)

/-- Only starts of pieces are restricted to the dyadic range. -/
def DisjointPieces {m : ℕ} (Y l : ℝ) (x : Fin m → ℝ) : Prop :=
  (∀ i, x i ∈ Icc Y (2 * Y)) ∧
    Pairwise (fun i j => Disjoint (Ioc (x i) (x i + l)) (Ioc (x j) (x j + l)))

def LongHypotheses (t : TerminalParameters) (X : ℕ → ℝ)
    (r : ℕ → ArithmeticSequence) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ D : ℝ, 1 ≤ D → ∃ K : ℝ, 0 < K ∧
    ∀ᶠ j in atTop, DilSpec.LongTwistBound t.A t.C D κ K (X j) (r j)

def kernelRecombinationStatement : Prop :=
  ∀ {Q : ℕ} [NeZero Q] (Ω : Finset ℝ) (c : ZMod Q → ℝ → ℂ)
      (d : ℕ) (χ : DirichletCharacter ℂ Q) (x l v : ℝ),
    0 < d → 0 < x → 0 ≤ l →
    (∑ τ ∈ Ω, archimedeanTwist τ d * PiecesSpec.coefficient c d χ τ *
      GshortSpec.shortKernel (x / (d : ℝ)) (l / (d : ℝ)) (v + τ)) =
    ((d : ℂ)⁻¹ * archimedeanTwist (-v) d) *
      ∫ u in x..(x + l),
        Complex.exp ((v : ℂ) * Complex.I * (Real.log u : ℂ)) *
          PiecesSpec.characterCoefficient Ω c d χ u

def discreteShiftStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
      ∀ d ∈ smallDivisors (SpScaleSpec.L (X j)) Q,
      ∀ (χ : DirichletCharacter ℂ Q) (τ : ℝ),
      let l := pieceLength t (X j) (h j)
      let w := l * SpScaleSpec.L (X j) ^ (-G₀ t.C / 3)
      ∀ (m : ℕ) (x : Fin m → ℝ), DisjointPieces (Y j) l x →
      ∀ u ∈ Icc 0 w,
        (∑ i, ‖pieceSum t (X j) (P j) (ν j) (r j) χ d τ (x i + u) l -
            pieceSum t (X j) (P j) (ν j) (r j) χ d τ (x i) l‖) ≤
          K * (Y j / (d : ℝ)) * SpScaleSpec.L (X j) ^ (-G₀ t.C / 6 + ε)

def averagedErrorStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence) (κ : ℝ),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    LongHypotheses t X r κ →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q], IsModulus t (X j) Q →
      ∀ d ∈ smallDivisors (SpScaleSpec.L (X j)) Q,
      ∀ (χ : DirichletCharacter ℂ Q) (τ : ℝ), |τ| ≤ Y j ^ t.C₁ →
      let l := pieceLength t (X j) (h j)
      let w := l * SpScaleSpec.L (X j) ^ (-G₀ t.C / 3)
      let E := fun x => pieceSum t (X j) (P j) (ν j) (r j) χ d τ x l -
        retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ x l
      ∀ (m : ℕ) (x : Fin m → ℝ), DisjointPieces (Y j) l x →
        (∑ i, ∫ u in Icc 0 w, ‖E (x i + u)‖) / w ≤
          K * Y j * SpScaleSpec.L (X j) ^ (-G₀ t.C / 3)

def totalErrorStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence) (κ : ℝ),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    LongHypotheses t X r κ →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum t (X j) (Y j) Q Ω →
      let l := pieceLength t (X j) (h j)
      ∀ (m : ℕ) (x : Fin m → ℝ), DisjointPieces (Y j) l x →
        (∑ i, ∑ d ∈ smallDivisors (SpScaleSpec.L (X j)) Q,
          ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
            ‖pieceSum t (X j) (P j) (ν j) (r j) χ d τ (x i) l -
              retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ (x i) l‖) ≤
          K * Y j * SpScaleSpec.L (X j) ^ (-1 : ℝ)

def retainedBoundStatement : Prop :=
  ∀ (t : TerminalParameters) (X Y h P : ℕ → ℝ) (ν : ℕ → ℕ → ℝ)
      (r a : ℕ → ArithmeticSequence) (κ : ℝ),
    IsTerminalData atTop t X Y h P ν →
    (∀ᶠ j in atTop, IsRemainder t (X j) (r j) (a j)) →
    LongHypotheses t X r κ →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ j in atTop,
      ∀ (Q : ℕ) [NeZero Q] (Ω : Finset ℝ), IsCommonSpectrum t (X j) (Y j) Q Ω →
      ∀ (c : ZMod Q → ℝ → ℂ), IsPieceSpectrum Ω c →
      let l := pieceLength t (X j) (h j)
      ∀ x ∈ Icc (Y j) (2 * Y j),
        ‖∑ d ∈ smallDivisors (SpScaleSpec.L (X j)) Q,
          ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
            DilSpec.dilationCoefficient (a j) d * archimedeanTwist τ d *
              PiecesSpec.coefficient c d χ τ *
              retainedIntegral t (X j) (Y j) (P j) (ν j) (r j) (a j) χ d τ x l‖ ≤
          K * l * SpScaleSpec.L (X j) ^ (-κ) *
            ∑ d ∈ initialSegment ⌊SpScaleSpec.L (X j)⌋₊, (d : ℝ)⁻¹

end
end LocalUniformity.DisjointErrorSpec
