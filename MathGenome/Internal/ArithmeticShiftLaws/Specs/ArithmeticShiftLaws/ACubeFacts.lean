import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ACubeData
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeNorm
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Box

open scoped BigOperators

namespace ArithmeticShiftLaws.ACubeFactsSpec

open LocalUniformity (CubeVertex ShortInterval finiteAverage)
open LocalUniformity.CubeSpec (groupCubeMean intervalCubeMean position cornerProduct)
open LocalUniformity.BoxSpec (cyclicExtend)
open OrdinaryV89.AffineCubeNormSpec (WordSeminormLaws)
open OrdinaryV89.AffineCubeCounts (cubesAtBase pairCollisions baseCollisions integerCollisions)
open ACubeDataSpec (blockGowersValue intervalCubesValue)

universe u

def groupPowerStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : G → ℂ), 2 ≤ s →
    let z := groupCubeMean (j := s) (fun _ => f)
    z.im = 0 ∧ 0 ≤ z.re ∧ z = ((ACubeDataSpec.groupGowersValue s f ^ (2 ^ s : ℕ) : ℝ) : ℂ)

def intervalPowerStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : ℤ → ℂ), 2 ≤ s →
    let z := intervalCubeMean (j := s) I (fun _ => f)
    z.im = 0 ∧ 0 ≤ z.re ∧ z = ((ACubeDataSpec.intervalGowersValue s I f ^ (2 ^ s : ℕ) : ℝ) : ℂ)

def groupNormLawsStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ}, 2 ≤ s →
    WordSeminormLaws (ACubeDataSpec.groupGowersValue (G := G) s) ∧
      ∀ f : G → ℂ, ACubeDataSpec.groupGowersValue s f = 0 ↔ f = 0

def intervalNormLawsStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval), 2 ≤ s →
    WordSeminormLaws (ACubeDataSpec.intervalGowersValue s I) ∧
      (∀ f g, (∀ n ∈ I.integers, f n = g n) → ACubeDataSpec.intervalGowersValue s I f = ACubeDataSpec.intervalGowersValue s I g) ∧
      ∀ f, ACubeDataSpec.intervalGowersValue s I f = 0 ↔ ∀ n ∈ I.integers, f n = 0

/-- Continuity on the space of finite words, using zero extension from the letters. -/
def intervalWordContinuousStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval), 2 ≤ s →
    Continuous (fun w : (↥I.integers → ℂ) =>
      ACubeDataSpec.intervalGowersValue s I (fun n => if hn : n ∈ I.integers then w ⟨n, hn⟩ else 0))

def groupUnitPhaseStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : G → ℂ) (c : ℂ),
    2 ≤ s → ‖c‖ = 1 → ACubeDataSpec.groupGowersValue s (fun n => c * f n) = ACubeDataSpec.groupGowersValue s f

def intervalUnitPhaseStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : ℤ → ℂ) (c : ℂ),
    2 ≤ s → ‖c‖ = 1 → ACubeDataSpec.intervalGowersValue s I (fun n => c * f n) = ACubeDataSpec.intervalGowersValue s I f

def groupBoundsStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : G → ℂ), 2 ≤ s →
    (∀ x, ‖f x‖ ≤ 1) → 0 ≤ ACubeDataSpec.groupGowersValue s f ∧ ACubeDataSpec.groupGowersValue s f ≤ 1

def intervalBoundsStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : ℤ → ℂ), 2 ≤ s →
    (∀ n ∈ I.integers, ‖f n‖ ≤ 1) → 0 ≤ ACubeDataSpec.intervalGowersValue s I f ∧ ACubeDataSpec.intervalGowersValue s I f ≤ 1

def groupConstUnitStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (c : ℂ), 2 ≤ s →
    ‖c‖ = 1 → ACubeDataSpec.groupGowersValue (G := G) s (fun _ => c) = 1

/-- The interval must contain a letter for a constant unit word to have norm one. -/
def intervalConstUnitStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (c : ℂ), I.integers.Nonempty → 2 ≤ s →
    ‖c‖ = 1 → ACubeDataSpec.intervalGowersValue s I (fun _ => c) = 1

def groupMixedStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : CubeVertex s → G → ℂ),
    2 ≤ s → ‖groupCubeMean f‖ ≤ ∏ ω, ACubeDataSpec.groupGowersValue s (f ω)

def intervalMixedStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : CubeVertex s → ℤ → ℂ),
    2 ≤ s → ‖intervalCubeMean I f‖ ≤ ∏ ω, ACubeDataSpec.intervalGowersValue s I (f ω)

def groupCornerStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] {s : ℕ} (f : CubeVertex s → G → ℂ),
    2 ≤ s → (∀ ω ≠ ∅, ∀ x, ‖f ω x‖ ≤ 1) →
    ‖finiteAverage Finset.univ (fun c : G × (Fin s → G) =>
      ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω))‖ ≤ ACubeDataSpec.groupGowersValue s (f ∅)

def intervalCornerStatement : Prop :=
  ∀ {s : ℕ} (I : ShortInterval) (f : CubeVertex s → ℤ → ℂ),
    2 ≤ s → (∀ ω ≠ ∅, ∀ n ∈ I.integers, ‖f ω n‖ ≤ 1) →
    ‖finiteAverage (intervalCubesValue s I) (fun c =>
      ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω))‖ ≤ ACubeDataSpec.intervalGowersValue s I (f ∅)

/-- Zero extension preserves the unnormalized cube sum at the stated modulus. -/
def blockSumTransferStatement : Prop :=
  ∀ {s m M : ℕ} [NeZero M] (f : CubeVertex s → ℤ → ℂ), 4 * (s + 1) * m < M →
    (∑ c : ZMod M × (Fin s → ZMod M),
      cornerProduct (fun ω => cyclicExtend M (Finset.Ico 0 (m : ℤ)) (f ω)) c.1 c.2) =
    ∑ c ∈ ACubeDataSpec.cubesValue s m, cornerProduct f c.1 c.2

def cubeCountStatement : Prop :=
  ∀ (s m : ℕ), 0 < m →
    (m : ℝ) ^ (s + 1) / (s + 1 : ℝ) ^ (s + 1) ≤ ((ACubeDataSpec.cubesValue s m).card : ℝ) ∧
      (ACubeDataSpec.cubesValue s m).card ≤ m ^ (s + 1)

def cubesAtBaseCountStatement : Prop :=
  ∀ (s m : ℕ) (i : ℤ), (cubesAtBase s m i).card ≤ m ^ s

def pairCollisionCountStatement : Prop :=
  ∀ {s m : ℕ} {v w : CubeVertex s}, v ≠ w →
    (pairCollisions m v w).card ≤ m * (2 * m - 1) ^ (s - 1)

def baseCollisionCountStatement : Prop :=
  ∀ (s m : ℕ), (baseCollisions s m).card ≤ (2 ^ s - 1) * (m * (2 * m - 1) ^ (s - 1))

/-- The number of cubes with any repeated vertex is bounded by a constant
depending only on the order times `m^s`. -/
def integerCollisionCountStatement : Prop :=
  ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    ((integerCollisions s m).card : ℝ) ≤ C * (m : ℝ) ^ s

def blockPowerStatement : Prop :=
  ∀ {s : ℕ} (m : ℕ) (f : ℤ → ℂ), 2 ≤ s →
    let z := finiteAverage (ACubeDataSpec.cubesValue s m)
      (fun c => cornerProduct (fun _ => f) c.1 c.2)
    z.im = 0 ∧ 0 ≤ z.re ∧ z = ((blockGowersValue s m f ^ (2 ^ s : ℕ) : ℝ) : ℂ)

def blockNormLawsStatement : Prop :=
  ∀ {s : ℕ} (m : ℕ), 2 ≤ s →
    WordSeminormLaws (blockGowersValue s m) ∧
      (∀ f g, (∀ n ∈ Finset.Ico 0 (m : ℤ), f n = g n) →
        blockGowersValue s m f = blockGowersValue s m g) ∧
      ∀ f, blockGowersValue s m f = 0 ↔ ∀ n ∈ Finset.Ico 0 (m : ℤ), f n = 0

def blockWordContinuousStatement : Prop :=
  ∀ {s : ℕ} (m : ℕ), 2 ≤ s →
    Continuous (fun w : (↥(Finset.Ico (0 : ℤ) (m : ℤ)) → ℂ) =>
      blockGowersValue s m (fun n => if hn : n ∈ Finset.Ico 0 (m : ℤ) then w ⟨n, hn⟩ else 0))

def blockUnitPhaseStatement : Prop :=
  ∀ {s : ℕ} (m : ℕ) (f : ℤ → ℂ) (c : ℂ), 2 ≤ s →
    ‖c‖ = 1 → blockGowersValue s m (fun n => c * f n) = blockGowersValue s m f

def blockConstUnitStatement : Prop :=
  ∀ {s : ℕ} (m : ℕ) (c : ℂ), 0 < m → 2 ≤ s →
    ‖c‖ = 1 → blockGowersValue s m (fun _ => c) = 1

def blockMixedStatement : Prop :=
  ∀ {s : ℕ} (m : ℕ) (f : CubeVertex s → ℤ → ℂ), 2 ≤ s →
    ‖finiteAverage (ACubeDataSpec.cubesValue s m) (fun c => cornerProduct f c.1 c.2)‖ ≤
      ∏ ω, blockGowersValue s m (f ω)

def blockCornerStatement : Prop :=
  ∀ {s : ℕ} (m : ℕ) (f : CubeVertex s → ℤ → ℂ), 2 ≤ s →
    (∀ ω ≠ ∅, ∀ n ∈ Finset.Ico 0 (m : ℤ), ‖f ω n‖ ≤ 1) →
    ‖finiteAverage (ACubeDataSpec.cubesValue s m) (fun c =>
      ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω))‖ ≤ blockGowersValue s m (f ∅)

end ArithmeticShiftLaws.ACubeFactsSpec
