import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.CubeWindows

open scoped BigOperators

namespace ArithmeticShiftLaws.ACubeDataSpec

open LocalUniformity (CubeVertex ShortInterval)
open LocalUniformity.CubeSpec (cornerProduct position)
open OrdinaryV89 (ArithmeticSequence CubeTuple IntegerSequence)
open ComplexShiftLimits.Companion

noncomputable section

universe v

abbrev cubesType := (s m : ℕ) → Finset (CubeTuple s)
abbrev blockGowersType := ℕ → ℕ → IntegerSequence → ℝ
abbrev aType := ℕ → ℕ → ArithmeticSequence → ℤ → ℝ
abbrev groupGowersType := ∀ {G : Type v} [Fintype G] [AddCommGroup G],
  ℕ → (G → ℂ) → ℝ
abbrev intervalCubesType := (s : ℕ) → ShortInterval → Finset (CubeTuple s)
abbrev intervalGowersType := ℕ → ShortInterval → IntegerSequence → ℝ

def cubesValue : cubesType := CubeWindowsSpec.cubesValue
def blockGowersValue : blockGowersType := CubeWindowsSpec.blockGowersValue

/-- Read the window starting at a signed integer, using zero at each nonpositive address. -/
def aValue : aType :=
  fun s m f u => blockGowersValue s m (fun i =>
    if 0 < u + i then f (u + i).toNat else 0)

def groupGowersValue : groupGowersType.{v} := @CubeWindowsSpec.groupGowersValue
def intervalCubesValue : intervalCubesType := LocalUniformity.CubeSpec.intervalCubes
def intervalGowersValue : intervalGowersType := CubeWindowsSpec.intervalGowersValue

def memCubesStatement : Prop :=
  ∀ {s m : ℕ} {i : ℤ} {h : Fin s → ℤ}, (i, h) ∈ cubesValue s m ↔
    ∀ ω : CubeVertex s, 0 ≤ i + ∑ j ∈ ω, h j ∧ i + ∑ j ∈ ω, h j < (m : ℤ)

def blockGowersFormulaStatement : Prop :=
  ∀ (s m : ℕ) (f : IntegerSequence),
    blockGowersValue s m f =
      ((∑ c ∈ cubesValue s m, cornerProduct (fun _ => f) c.1 c.2) /
        ((cubesValue s m).card : ℂ)).re ^ ((2 ^ s : ℝ)⁻¹)

def aNatStatement : Prop :=
  ∀ (s m : ℕ) (f : ArithmeticSequence) (u : ℕ),
    aValue s m f (u : ℤ) = CubeWindowsSpec.aValue s m f u

def groupGowersFormulaStatement : Prop :=
  ∀ {G : Type v} [Fintype G] [AddCommGroup G] (s : ℕ) (f : G → ℂ),
    groupGowersValue s f =
      ((∑ c : G × (Fin s → G), cornerProduct (fun _ => f) c.1 c.2) /
        (Fintype.card (G × (Fin s → G)) : ℂ)).re ^ ((2 ^ s : ℝ)⁻¹)

def memIntervalCubesStatement : Prop :=
  ∀ {s : ℕ} {x H : ℝ} {i : ℤ} {h : Fin s → ℤ},
    (i, h) ∈ intervalCubesValue s ⟨x, H⟩ ↔ ∀ ω : CubeVertex s,
      x < (↑(position i h ω) : ℝ) ∧ (↑(position i h ω) : ℝ) ≤ x + H

def intervalGowersFormulaStatement : Prop :=
  ∀ (s : ℕ) (I : ShortInterval) (f : IntegerSequence),
    intervalGowersValue s I f =
      ((∑ c ∈ intervalCubesValue s I, cornerProduct (fun _ => f) c.1 c.2) /
        ((intervalCubesValue s I).card : ℂ)).re ^ ((2 ^ s : ℝ)⁻¹)

def intervalGowersTranslateStatement : Prop :=
  ∀ (s : ℕ) (x H : ℝ) (f : IntegerSequence),
    intervalGowersValue s ⟨x, H⟩ f =
      blockGowersValue s (Int.floor (x + H) - Int.floor x).toNat
        (fun i => f (Int.floor x + 1 + i))

end

end ArithmeticShiftLaws.ACubeDataSpec
