import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

namespace OrdinaryV89.AffineCubeCounts

open LocalUniformity (CubeVertex)
open LocalUniformity.CubeSpec (position)

noncomputable section

/-- Cubes on `[m]` with prescribed base `i`. -/
def cubesAtBase (s m : ℕ) (i : ℤ) : Finset (CubeTuple s) :=
  (cubes s m).filter fun c => c.1 = i

/-- Cubes for which the indicated pair of vertices coincide. -/
def pairCollisions {s : ℕ} (m : ℕ) (v w : CubeVertex s) : Finset (CubeTuple s) := by
  classical
  exact (cubes s m).filter fun c => position c.1 c.2 v = position c.1 c.2 w

/-- Cubes with some nonempty vertex at the base. -/
def baseCollisions (s m : ℕ) : Finset (CubeTuple s) := by
  classical
  exact (cubes s m).filter fun c =>
    ∃ v : CubeVertex s, v ≠ ∅ ∧ position c.1 c.2 v = c.1

/-- Cubes with a repeated integer vertex. -/
def integerCollisions (s m : ℕ) : Finset (CubeTuple s) := by
  classical
  exact (cubes s m).filter fun c => ¬Function.Injective (position c.1 c.2)

/-- Cubes with a repeated vertex after reduction modulo `p`. -/
def residueCollisions (s m p : ℕ) : Finset (CubeTuple s) := by
  classical
  exact (cubes s m).filter fun c =>
    ¬Function.Injective (fun v => ((position c.1 c.2 v : ℤ) : ZMod p))

namespace Spec

def cubesAtBaseType := (s m : ℕ) → ℤ → Finset (CubeTuple s)
def pairCollisionsType := ∀ {s : ℕ}, ℕ → CubeVertex s → CubeVertex s → Finset (CubeTuple s)
def baseCollisionsType := (s m : ℕ) → Finset (CubeTuple s)
def integerCollisionsType := (s m : ℕ) → Finset (CubeTuple s)
def residueCollisionsType := (s m p : ℕ) → Finset (CubeTuple s)

/-- The lower bound is written after clearing the positive denominator. -/
def cubeCountStatement : Prop :=
  ∀ (s m : ℕ), 0 < m →
    m ^ (s + 1) ≤ (s + 1) ^ (s + 1) * (cubes s m).card ∧
      (cubes s m).card ≤ m ^ (s + 1)

def cubesAtBaseCountStatement : Prop :=
  ∀ (s m : ℕ) (i : ℤ), (cubesAtBase s m i).card ≤ m ^ s

def pairCollisionCountStatement : Prop :=
  ∀ {s m : ℕ} {v w : CubeVertex s}, v ≠ w →
    (pairCollisions m v w).card ≤ m * (2 * m - 1) ^ (s - 1)

def baseCollisionCountStatement : Prop :=
  ∀ (s m : ℕ), (baseCollisions s m).card ≤ (2 ^ s - 1) * (m * (2 * m - 1) ^ (s - 1))

def integerCollisionBoundStatement : Prop :=
  ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 0 < m →
    ((integerCollisions s m).card : ℝ) / ((cubes s m).card : ℝ) ≤ C / (m : ℝ)

def residueCollisionBoundStatement : Prop :=
  ∀ s : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ m p : ℕ, 0 < m → p.Prime →
    ((residueCollisions s m p).card : ℝ) / ((cubes s m).card : ℝ) ≤
      C * ((p : ℝ)⁻¹ + (m : ℝ)⁻¹)

def collisionPrimeLeStatement : Prop :=
  ∀ {s m p : ℕ} {c : CubeTuple s}, c ∈ residueCollisions s m p →
    c ∉ integerCollisions s m → p ≤ m

end Spec
end
end OrdinaryV89.AffineCubeCounts
