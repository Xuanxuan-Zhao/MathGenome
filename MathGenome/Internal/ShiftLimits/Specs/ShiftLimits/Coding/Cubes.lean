import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeCounts
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeNorm
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineCubeTransfer

open scoped BigOperators

namespace ShiftLimits.Coding.CubeSpec

open OrdinaryV89 (blockInterval cubes blockGowers CubeTuple)
open OrdinaryV89.AffineCubeCounts (cubesAtBase pairCollisions baseCollisions integerCollisions)
open OrdinaryV89.AffineCubeNormSpec (WordSeminormLaws)
open LocalUniformity (CubeVertex finiteAverage)
open LocalUniformity.CubeSpec
open LocalUniformity.BoxSpec (cyclicExtend)

def blockLetters : Prop :=
  ∀ m : ℕ, (blockInterval m).integers = Finset.Ico 0 (m : ℤ)

def cubeMembership : Prop :=
  ∀ {s m : ℕ} {x : ℤ} {h : Fin s → ℤ},
    (x, h) ∈ cubes s m ↔ ∀ ω : CubeVertex s,
      0 ≤ x + ∑ j ∈ ω, h j ∧ x + ∑ j ∈ ω, h j < (m : ℤ)

def cubeCount : Prop :=
  ∀ {s m : ℕ}, 0 < s → 0 < m →
    m ^ (s + 1) ≤ (s + 1) ^ (s + 1) * (cubes s m).card ∧
    (cubes s m).card ≤ m ^ (s + 1)

def cubesAtBaseCount : Prop :=
  ∀ {s m : ℕ}, 0 < s → 0 < m → ∀ x : ℤ, (cubesAtBase s m x).card ≤ m ^ s

def pairCollisionCount : Prop :=
  ∀ {s m : ℕ}, 0 < s → 0 < m → ∀ {v w : CubeVertex s}, v ≠ w →
    (pairCollisions m v w).card ≤ m * (2 * m - 1) ^ (s - 1)

def baseCollisionCount : Prop :=
  ∀ {s m : ℕ}, 0 < s → 0 < m →
    (baseCollisions s m).card ≤ (2 ^ s - 1) * m * (2 * m - 1) ^ (s - 1)

def integerCollisionCount : Prop :=
  ∀ s : ℕ, 0 < s → ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    ((integerCollisions s m).card : ℝ) ≤ C * (m : ℝ) ^ s ∧
    ((integerCollisions s m).card : ℝ) / ((cubes s m).card : ℝ) ≤ C / (m : ℝ)

def cyclicCubePower : Prop :=
  ∀ {s M : ℕ} [NeZero M], 0 < s → ∀ f : ZMod M → ℂ,
    let z := groupCubeMean (j := s) (fun _ => f)
    z.im = 0 ∧ 0 ≤ z.re ∧ z = ((groupGowers s f ^ (2 ^ s : ℕ) : ℝ) : ℂ)

def blockCubePower : Prop :=
  ∀ {s m : ℕ}, 0 < s → 0 < m → ∀ f : ℤ → ℂ,
    let z := intervalCubeMean (j := s) (blockInterval m) (fun _ => f)
    z.im = 0 ∧ 0 ≤ z.re ∧ z = ((blockGowers s m f ^ (2 ^ s : ℕ) : ℝ) : ℂ)

def cyclicSeminorm : Prop :=
  ∀ {s M : ℕ} [NeZero M], 0 < s → WordSeminormLaws (groupGowers (G := ZMod M) s)

def blockSeminorm : Prop :=
  ∀ {s m : ℕ}, 0 < s → 0 < m →
    WordSeminormLaws (blockGowers s m) ∧
    ∀ f g : ℤ → ℂ, (∀ x : ℤ, 0 ≤ x → x < (m : ℤ) → f x = g x) →
      blockGowers s m f = blockGowers s m g

def cyclicDefinite : Prop :=
  ∀ {s M : ℕ} [NeZero M], 2 ≤ s → ∀ f : ZMod M → ℂ, groupGowers s f = 0 ↔ f = 0

def blockDefinite : Prop :=
  ∀ {s m : ℕ}, 2 ≤ s → 0 < m → ∀ f : ℤ → ℂ,
    blockGowers s m f = 0 ↔ ∀ x : ℤ, 0 ≤ x → x < (m : ℤ) → f x = 0

def cyclicGowersBounds : Prop :=
  ∀ {s M : ℕ} [NeZero M], 0 < s → ∀ f : ZMod M → ℂ, (∀ x, ‖f x‖ ≤ 1) →
    0 ≤ groupGowers s f ∧ groupGowers s f ≤ 1

def blockGowersBounds : Prop :=
  ∀ {s m : ℕ}, 0 < s → 0 < m → ∀ f : ℤ → ℂ,
    (∀ x : ℤ, 0 ≤ x → x < (m : ℤ) → ‖f x‖ ≤ 1) →
    0 ≤ blockGowers s m f ∧ blockGowers s m f ≤ 1

def cyclicMixedBound : Prop :=
  ∀ {s M : ℕ} [NeZero M], 0 < s → ∀ f : CubeVertex s → ZMod M → ℂ,
    ‖groupCubeMean f‖ ≤ ∏ ω, groupGowers s (f ω)

def blockMixedBound : Prop :=
  ∀ {s m : ℕ}, 0 < s → 0 < m → ∀ f : CubeVertex s → ℤ → ℂ,
    ‖intervalCubeMean (blockInterval m) f‖ ≤ ∏ ω, blockGowers s m (f ω)

def cyclicCornerBound : Prop :=
  ∀ {s M : ℕ} [NeZero M], 0 < s → ∀ f : CubeVertex s → ZMod M → ℂ,
    (∀ ω ≠ ∅, ∀ x, ‖f ω x‖ ≤ 1) →
    ‖finiteAverage Finset.univ (fun c : ZMod M × (Fin s → ZMod M) =>
      ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω))‖ ≤ groupGowers s (f ∅)

def blockCornerBound : Prop :=
  ∀ {s m : ℕ}, 0 < s → 0 < m → ∀ f : CubeVertex s → ℤ → ℂ,
    (∀ ω ≠ ∅, ∀ x : ℤ, 0 ≤ x → x < (m : ℤ) → ‖f ω x‖ ≤ 1) →
    ‖finiteAverage (cubes s m) (fun c =>
      ∏ ω : CubeVertex s, f ω (position c.1 c.2 ω))‖ ≤ blockGowers s m (f ∅)

def cubeLift : Prop :=
  ∀ {s m M : ℕ} [NeZero M], 0 < s → 0 < m → 4 * (s + 1) * m < M →
    ∀ (x : ZMod M) (h : Fin s → ZMod M),
      (∀ ω : CubeVertex s, ∃ n : ℤ, 0 ≤ n ∧ n < (m : ℤ) ∧
        (n : ZMod M) = position x h ω) →
      ∃! c : CubeTuple s, c ∈ cubes s m ∧
        (c.1 : ZMod M) = x ∧ ∀ i, (c.2 i : ZMod M) = h i

def cubeSumTransfer : Prop :=
  ∀ {s m M : ℕ} [NeZero M], 0 < s → 0 < m → 4 * (s + 1) * m < M →
    ∀ f : CubeVertex s → ℤ → ℂ,
      (∑ c : ZMod M × (Fin s → ZMod M),
        cornerProduct (fun ω => cyclicExtend M (Finset.Ico 0 (m : ℤ)) (f ω)) c.1 c.2) =
      ∑ c ∈ cubes s m, cornerProduct f c.1 c.2

end ShiftLimits.Coding.CubeSpec
