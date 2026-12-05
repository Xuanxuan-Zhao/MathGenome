import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.TimeFrequency.Tiles

/-! Fourier localization, decay, and the upper-tree (L^2) estimates of §8.4. -/

open MeasureTheory Set
open scoped FourierTransform

set_option autoImplicit false

namespace Specs.FourierAN06.TimeFrequency

/-- The Fourier support of a packet stays at least an eighth of the full
frequency length from the ends of the lower frequency child. -/
def PacketFourierSupport : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ → ∀ P : Tile,
    tsupport (𝓕 (packet φ P)) ⊆
      Icc (P.frequency.left.lower + P.frequency.length / 8)
        (P.frequency.left.upper - P.frequency.length / 8)

/-- The spatial envelope has uniform constants in the packet scale and location. -/
def PacketEnvelope : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ) (M : ℝ), 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ (P : Tile) (x : ℝ),
      ‖packet φ P x‖ ≤ C * P.length ^ (-(1 / 2 : ℝ)) *
        (1 + |x - P.time.center| / P.length) ^ (-M)

/-- The off-diagonal Gram estimate (8.4), with the longer tile first. -/
def PacketGram : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ) (M : ℝ), 0 < M → ∃ C : ℝ, 0 < C ∧
    ∀ (P R : Tile), R.length ≤ P.length →
      ‖coefficient φ (packet φ P) R‖ ≤ C * Real.sqrt (R.length / P.length) *
        (1 + |P.time.center - R.time.center| / P.length) ^ (-M)

/-- A Gram row restricted to a single frequency interval is uniformly summable. -/
def PacketGramRow : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), ∃ C : ℝ, 0 < C ∧ ∀ (T : Finset Tile) (P : Tile),
    (∑ R ∈ T.filter (fun R => R.frequency = P.frequency),
      ‖coefficient φ (packet φ P) R‖) ≤ C

/-- Uniform synthesis estimate for finite upper trees with arbitrary tops. -/
def UpperTreeSynthesis : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ → ∃ C : ℝ, 0 < C ∧
    ∀ (T : Finset Tile) (Q : Tile), IsUpperTree T Q → ∀ b : Tile → ℂ,
      (eLpNorm (fun x => ∑ P ∈ T, b P * packet φ P x) 2 volume).toReal ^ 2 ≤
        C * ∑ P ∈ T, ‖b P‖ ^ 2

/-- The adjoint coefficient bound for arbitrary square-integrable inputs. -/
def UpperTreeBessel : Prop :=
  ∀ (φ : SchwartzMap ℝ ℂ), AdmissibleProfile φ → ∃ C : ℝ, 0 < C ∧
    ∀ (T : Finset Tile) (Q : Tile), IsUpperTree T Q →
      ∀ g : ℝ → ℂ, MemLp g 2 volume →
        (∑ P ∈ T, ‖coefficient φ g P‖ ^ 2) ≤ C * (eLpNorm g 2 volume).toReal ^ 2

end Specs.FourierAN06.TimeFrequency
