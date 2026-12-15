import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCs
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open scoped BigOperators

namespace OrdinaryV89.AffineCubeNormSpec

open LocalUniformity (CubeVertex ShortInterval finiteAverage)
open LocalUniformity.CubeSpec

universe u

/-- A word functional on a space of complex-valued functions. -/
def WordSeminormLaws {A : Type u} (N : (A → ℂ) → ℝ) : Prop :=
  (∀ f, 0 ≤ N f) ∧ N 0 = 0 ∧
  (∀ (c : ℂ) f, N (c • f) = ‖c‖ * N f) ∧
  (∀ f g, N (f + g) ≤ N f + N g) ∧ Continuous N

def groupSeminormStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ}, 0 < s →
    WordSeminormLaws (groupGowers (G := G) s)

/-- The values outside the interval play no role, so these laws descend to words
on the finite type of letters of the interval. -/
def intervalSeminormStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval), 0 < s →
    WordSeminormLaws (intervalGowers s I) ∧
    ∀ f g, (∀ n ∈ I.integers, f n = g n) → intervalGowers s I f = intervalGowers s I g

def groupDefiniteStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ}, 2 ≤ s →
    ∀ f : G → ℂ, groupGowers s f = 0 ↔ f = 0

def intervalDefiniteStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval), I.integers.Nonempty → 2 ≤ s →
    ∀ f, intervalGowers s I f = 0 ↔ ∀ n ∈ I.integers, f n = 0

def intervalCornerBoundStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : CubeVertex s → ℤ → ℂ), 0 < s →
    (∀ ω ≠ ∅, ∀ n ∈ I.integers, ‖f ω n‖ ≤ 1) →
    ‖finiteAverage (intervalCubes s I) (fun c =>
      ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω))‖ ≤ intervalGowers s I (f ∅)

def intervalUnitPhaseStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : ℤ → ℂ) (c : ℂ), 0 < s → ‖c‖ = 1 →
    intervalGowers s I (fun n => c * f n) = intervalGowers s I f

/-- The parity modulation holds on every integer cube, including negative
indices and signed steps. -/
def parityCubeStatement : Prop :=
  ∀ {s : ℕ}, 2 ≤ s → ∀ (f : ℤ → ℂ) (x : ℤ) (h : Fin s → ℤ),
    cornerProduct (fun _ n => (-1 : ℂ) ^ n * f n) x h =
      cornerProduct (fun _ => f) x h

def intervalParityStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : ℤ → ℂ), 2 ≤ s →
    intervalGowers s I (fun n => (-1 : ℂ) ^ n * f n) = intervalGowers s I f

def groupFirstOrderStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] (f : G → ℂ),
    groupGowers 1 f = ‖finiteAverage Finset.univ f‖

def intervalFirstOrderStatement : Prop :=
  ∀ (I : ShortInterval) (f : ℤ → ℂ),
    intervalGowers 1 I f = ‖finiteAverage I.integers f‖

def groupFirstOrderDegenerateStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G], 1 < Fintype.card G →
    ∃ f : G → ℂ, f ≠ 0 ∧ groupGowers 1 f = 0

def intervalFirstOrderDegenerateStatement : Prop :=
  ∀ (I : ShortInterval), 1 < I.integers.card →
    ∃ f : ℤ → ℂ, (∃ n ∈ I.integers, f n ≠ 0) ∧ intervalGowers 1 I f = 0

end OrdinaryV89.AffineCubeNormSpec
