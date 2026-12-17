import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeNorm
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Box

open scoped BigOperators

namespace ComplexShiftLimits.Companion.CubeFactsSpec

open LocalUniformity (CubeVertex ShortInterval finiteAverage)
open LocalUniformity.CubeSpec (groupCubeMean intervalCubeMean intervalCubes position cornerProduct)
open LocalUniformity.BoxSpec (cyclicExtend)
open OrdinaryV89.AffineCubeNormSpec (WordSeminormLaws)
open OrdinaryV89.AffineCubeCounts (cubesAtBase pairCollisions baseCollisions)
open CubeWindowsSpec (cubesValue groupGowersValue intervalGowersValue)

universe u

def groupPowerStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : G → ℂ), 2 ≤ s →
    let z := groupCubeMean (j := s) (fun _ => f)
    z.im = 0 ∧ 0 ≤ z.re ∧ z = ((groupGowersValue s f ^ (2 ^ s : ℕ) : ℝ) : ℂ)

def intervalPowerStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : ℤ → ℂ), 2 ≤ s →
    let z := intervalCubeMean (j := s) I (fun _ => f)
    z.im = 0 ∧ 0 ≤ z.re ∧ z = ((intervalGowersValue s I f ^ (2 ^ s : ℕ) : ℝ) : ℂ)

def groupNormLawsStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ}, 2 ≤ s →
    WordSeminormLaws (groupGowersValue (G := G) s) ∧
      ∀ f : G → ℂ, groupGowersValue s f = 0 ↔ f = 0

def intervalNormLawsStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval), 2 ≤ s →
    WordSeminormLaws (intervalGowersValue s I) ∧
      (∀ f g, (∀ n ∈ I.integers, f n = g n) → intervalGowersValue s I f = intervalGowersValue s I g) ∧
      ∀ f, intervalGowersValue s I f = 0 ↔ ∀ n ∈ I.integers, f n = 0

/-- Continuity on the space of finite words, using zero extension from the letters. -/
def intervalWordContinuousStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval), 2 ≤ s →
    Continuous (fun w : (↥I.integers → ℂ) =>
      intervalGowersValue s I (fun n => if hn : n ∈ I.integers then w ⟨n, hn⟩ else 0))

def groupUnitPhaseStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : G → ℂ) (c : ℂ),
    2 ≤ s → ‖c‖ = 1 → groupGowersValue s (fun n => c * f n) = groupGowersValue s f

def intervalUnitPhaseStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : ℤ → ℂ) (c : ℂ),
    2 ≤ s → ‖c‖ = 1 → intervalGowersValue s I (fun n => c * f n) = intervalGowersValue s I f

def groupBoundsStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : G → ℂ), 2 ≤ s →
    (∀ x, ‖f x‖ ≤ 1) → 0 ≤ groupGowersValue s f ∧ groupGowersValue s f ≤ 1

def intervalBoundsStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : ℤ → ℂ), 2 ≤ s →
    (∀ n ∈ I.integers, ‖f n‖ ≤ 1) → 0 ≤ intervalGowersValue s I f ∧ intervalGowersValue s I f ≤ 1

def groupConstUnitStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (c : ℂ), 2 ≤ s →
    ‖c‖ = 1 → groupGowersValue (G := G) s (fun _ => c) = 1

/-- The interval must contain a letter for a constant unit word to have norm one. -/
def intervalConstUnitStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (c : ℂ), I.integers.Nonempty → 2 ≤ s →
    ‖c‖ = 1 → intervalGowersValue s I (fun _ => c) = 1

def groupMixedStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : CubeVertex s → G → ℂ),
    2 ≤ s → ‖groupCubeMean f‖ ≤ ∏ ω, groupGowersValue s (f ω)

def intervalMixedStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : CubeVertex s → ℤ → ℂ),
    2 ≤ s → ‖intervalCubeMean I f‖ ≤ ∏ ω, intervalGowersValue s I (f ω)

def groupCornerStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : CubeVertex s → G → ℂ),
    2 ≤ s → (∀ ω ≠ ∅, ∀ x, ‖f ω x‖ ≤ 1) →
    ‖finiteAverage Finset.univ (fun c : G × (Fin s → G) =>
      ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω))‖ ≤ groupGowersValue s (f ∅)

def intervalCornerStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : CubeVertex s → ℤ → ℂ),
    2 ≤ s → (∀ ω ≠ ∅, ∀ n ∈ I.integers, ‖f ω n‖ ≤ 1) →
    ‖finiteAverage (intervalCubes s I) (fun c =>
      ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω))‖ ≤ intervalGowersValue s I (f ∅)

/-- This transfer also gives the claimed equality for orders greater than `4(s+1)m`. -/
def blockSumTransferStatement : Prop :=
  ∀ {s m M : ℕ} [NeZero M] (f : CubeVertex s → ℤ → ℂ), 2 * m < M →
    (∑ c : ZMod M × (Fin s → ZMod M),
      cornerProduct (fun ω => cyclicExtend M (Finset.Ico 0 (m : ℤ)) (f ω)) c.1 c.2) =
    ∑ c ∈ cubesValue s m, cornerProduct f c.1 c.2

def cubeCountStatement : Prop :=
  ∀ (s m : ℕ), 0 < m →
    (m : ℝ) ^ (s + 1) / (s + 1 : ℝ) ^ (s + 1) ≤ ((cubesValue s m).card : ℝ) ∧
      (cubesValue s m).card ≤ m ^ (s + 1)

def cubesAtBaseCountStatement : Prop :=
  ∀ (s m : ℕ) (i : ℤ), (cubesAtBase s m i).card ≤ m ^ s

def pairCollisionCountStatement : Prop :=
  ∀ {s m : ℕ} {v w : CubeVertex s}, v ≠ w →
    (pairCollisions m v w).card ≤ m * (2 * m - 1) ^ (s - 1)

def baseCollisionCountStatement : Prop :=
  ∀ (s m : ℕ), (baseCollisions s m).card ≤ (2 ^ s - 1) * (m * (2 * m - 1) ^ (s - 1))

end ComplexShiftLimits.Companion.CubeFactsSpec
