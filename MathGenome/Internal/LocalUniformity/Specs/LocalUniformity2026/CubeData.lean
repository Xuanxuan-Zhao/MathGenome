import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms

namespace LocalUniformity.CubeDataSpec

noncomputable section

abbrev CubeTuple (j : ℕ) := ℤ × (Fin j → ℤ)

def cubesType := (j N : ℕ) → Finset (CubeTuple j)

/-- The sample space of cube tuples on the integer interval `[N]`. -/
def cubes : cubesType := fun j N => CubeSpec.intervalCubes j ⟨0, N⟩

def integerCollisionsType := (j N : ℕ) → Finset (CubeTuple j)

/-- Tuples with two distinct Boolean vertices at the same integer. -/
def integerCollisions : integerCollisionsType := by
  classical
  exact fun j N => (cubes j N).filter fun c =>
    ∃ ω ω' : CubeVertex j, ω ≠ ω' ∧
      CubeSpec.position c.1 c.2 ω = CubeSpec.position c.1 c.2 ω'

def residueCollisionsType := (j N p : ℕ) → Finset (CubeTuple j)

/-- Tuples with two distinct Boolean vertices at the same residue modulo `p`. -/
def residueCollisions : residueCollisionsType := by
  classical
  exact fun j N p => (cubes j N).filter fun c =>
    ∃ ω ω' : CubeVertex j, ω ≠ ω' ∧
      ((CubeSpec.position c.1 c.2 ω : ℤ) : ZMod p) =
        ((CubeSpec.position c.1 c.2 ω' : ℤ) : ZMod p)

def memCubesStatement : Prop :=
  ∀ {j N : ℕ} {c : CubeTuple j}, c ∈ cubes j N ↔
    ∀ ω : CubeVertex j, 1 ≤ CubeSpec.position c.1 c.2 ω ∧
      CubeSpec.position c.1 c.2 ω ≤ (N : ℤ)

def cubeCountStatement : Prop :=
  ∀ (j N : ℕ), 0 < N →
    N ^ (j + 1) ≤ (j + 1) ^ (j + 1) * (cubes j N).card ∧
      (cubes j N).card ≤ N ^ (j + 1)

def shiftBoundStatement : Prop :=
  ∀ {j N : ℕ} {c : CubeTuple j}, c ∈ cubes j N → ∀ i : Fin j, |c.2 i| ≤ (N : ℤ)

def translateType := ∀ (j : ℕ), ℤ → CubeTuple j ↪ CubeTuple j

/-- Translate the base by the integer part of the interval's left endpoint. -/
def translate : translateType :=
  fun _ k => ⟨fun c => (k + c.1, c.2), by
    intro c d h
    have hb : k + c.1 = k + d.1 := congrArg Prod.fst h
    have hh := congrArg (fun x : CubeTuple _ => x.2) h
    exact Prod.ext (add_left_cancel hb) hh⟩

def translateCubesStatement : Prop :=
  ∀ (j : ℕ) (I : ShortInterval),
    (cubes j I.integers.card).map (translate j ⌊I.v⌋) = CubeSpec.intervalCubes j I

def translateMeanStatement : Prop :=
  ∀ (j : ℕ) (I : ShortInterval) (f : CubeVertex j → ℤ → ℂ),
    CubeSpec.intervalCubeMean I f =
      finiteAverage (cubes j I.integers.card) (fun c =>
        CubeSpec.cornerProduct (fun ω a => f ω (⌊I.v⌋ + a)) c.1 c.2)

def integerCollisionBoundStatement : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N →
    ((integerCollisions j N).card : ℝ) / ((cubes j N).card : ℝ) ≤ C / (N : ℝ)

def residueCollisionBoundStatement : Prop :=
  ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ N p : ℕ, 0 < N → p.Prime →
    ((residueCollisions j N p).card : ℝ) / ((cubes j N).card : ℝ) ≤
      C * ((p : ℝ)⁻¹ + (N : ℝ)⁻¹)

/-- For tuples with distinct integer vertices, all collision primes are at most `N`. -/
def collisionPrimeLeStatement : Prop :=
  ∀ {j N p : ℕ} {c : CubeTuple j}, c ∈ residueCollisions j N p →
    c ∉ integerCollisions j N → p ≤ N

end

end LocalUniformity.CubeDataSpec
