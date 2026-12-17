import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

open LocalUniformity (CubeVertex ShortInterval)
open LocalUniformity.CubeSpec (cornerProduct intervalCubes position)
open OrdinaryV89 (ArithmeticSequence CubeTuple IntegerSequence)
open scoped BigOperators

namespace ComplexShiftLimits.Companion.CubeWindowsSpec

noncomputable section

def cubesType := (s m : ℕ) → Finset (CubeTuple s)
def cubesValue : cubesType := OrdinaryV89.cubes

def blockGowersType := ℕ → ℕ → IntegerSequence → ℝ
def blockGowersValue : blockGowersType := OrdinaryV89.blockGowers

def aType := ℕ → ℕ → ArithmeticSequence → ℕ → ℝ
def aValue : aType :=
  fun s m b u => OrdinaryV89.blockGowers s m (fun i => OrdinaryV89.zeroExtend b ((u : ℤ) + i))

universe v

def groupGowersType := ∀ {G : Type v} [Fintype G] [AddCommGroup G],
  ℕ → (G → ℂ) → ℝ
def groupGowersValue : groupGowersType.{v} := @LocalUniformity.CubeSpec.groupGowers

def intervalGowersType := ℕ → ShortInterval → IntegerSequence → ℝ
def intervalGowersValue : intervalGowersType := LocalUniformity.CubeSpec.intervalGowers

/-- All Boolean vertices must lie in the zero-based block. -/
def memCubesStatement : Prop :=
  ∀ {s m : ℕ} {i : ℤ} {h : Fin s → ℤ},
    (i, h) ∈ cubesValue s m ↔ ∀ ω : CubeVertex s,
      0 ≤ i + ∑ j ∈ ω, h j ∧ i + ∑ j ∈ ω, h j < (m : ℤ)

def blockGowersFormulaStatement : Prop :=
  ∀ (s m : ℕ) (f : IntegerSequence),
    blockGowersValue s m f =
      ((∑ c ∈ cubesValue s m, cornerProduct (fun _ => f) c.1 c.2) /
        ((cubesValue s m).card : ℂ)).re ^ ((2 ^ s : ℝ)⁻¹)

/-- The uniform group mean includes an independent choice of every step and the base. -/
def groupGowersFormulaStatement : Prop :=
  ∀ {G : Type v} [Fintype G] [AddCommGroup G] (s : ℕ) (f : G → ℂ),
    groupGowersValue s f =
      ((∑ c : G × (Fin s → G), cornerProduct (fun _ => f) c.1 c.2) /
        (Fintype.card (G × (Fin s → G)) : ℂ)).re ^ ((2 ^ s : ℝ)⁻¹)

/-- In the real-window convention the left endpoint is open and the right is closed. -/
def memRealWindowCubesStatement : Prop :=
  ∀ {s : ℕ} {x H : ℝ} {i : ℤ} {h : Fin s → ℤ},
    (i, h) ∈ intervalCubes s ⟨x, H⟩ ↔ ∀ ω : CubeVertex s,
      x < (↑(position i h ω) : ℝ) ∧ (↑(position i h ω) : ℝ) ≤ x + H

/-- Reindexing a real window starts at its first possible integer, even for nonintegral endpoints. -/
def intervalGowersTranslateStatement : Prop :=
  ∀ (s : ℕ) (x H : ℝ) (f : IntegerSequence),
    intervalGowersValue s ⟨x, H⟩ f =
      blockGowersValue s (Int.floor (x + H) - Int.floor x).toNat
        (fun i => f (Int.floor x + 1 + i))

end

end ComplexShiftLimits.Companion.CubeWindowsSpec
