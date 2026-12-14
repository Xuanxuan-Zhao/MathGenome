import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Base
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finsupp.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

open scoped BigOperators

namespace LocalUniformity

noncomputable section

/-- A Boolean vertex is identified with the set of coordinates that equal one. -/
abbrev CubeVertex (j : ℕ) := Finset (Fin j)

namespace CubeSpec

universe u

def positionType := ∀ {G : Type u} [AddCommMonoid G] {j : ℕ},
  G → (Fin j → G) → CubeVertex j → G

def position : positionType := fun x h ω => x + ∑ i ∈ ω, h i

def conjugateAtType := ∀ {j : ℕ}, CubeVertex j → ℂ → ℂ

def conjugateAt : conjugateAtType :=
  fun ω z => if Even ω.card then z else conjugate z

def cornerProductType := ∀ {G : Type u} [AddCommMonoid G] {j : ℕ},
  (CubeVertex j → G → ℂ) → G → (Fin j → G) → ℂ

def cornerProduct : cornerProductType :=
  fun f x h => ∏ ω : CubeVertex _, conjugateAt ω (f ω (position x h ω))

def intervalCubesType := (j : ℕ) → ShortInterval → Finset (ℤ × (Fin j → ℤ))

/-- The ambient bound on differences is forced by the empty and singleton vertices. -/
def intervalCubes : intervalCubesType := by
  classical
  exact fun j I =>
    let lo := ⌊I.v⌋
    let hi := ⌊I.v + I.length⌋
    (I.integers ×ˢ Fintype.piFinset (fun _ : Fin j => Finset.Icc (lo - hi) (hi - lo))).filter
      (fun c => ∀ ω : CubeVertex j, position c.1 c.2 ω ∈ I.integers)

def intervalCubeMeanType := ∀ {j : ℕ}, ShortInterval → (CubeVertex j → ℤ → ℂ) → ℂ

def intervalCubeMean : intervalCubeMeanType :=
  fun {j} I f => finiteAverage (intervalCubes j I) (fun c => cornerProduct f c.1 c.2)

def intervalGowersType := ℕ → ShortInterval → IntegerSequence → ℝ

/-- For positive order this is the normalized Gowers norm on the interval. -/
def intervalGowers : intervalGowersType :=
  fun j I f => (intervalCubeMean (j := j) I (fun _ => f)).re ^ ((2 ^ j : ℝ)⁻¹)

def groupCubeMeanType := ∀ {G : Type u} [Fintype G] [AddCommGroup G] {j : ℕ},
  (CubeVertex j → G → ℂ) → ℂ

def groupCubeMean : groupCubeMeanType :=
  fun {G} _ _ {j} f => finiteAverage Finset.univ
    (fun c : G × (Fin j → G) => cornerProduct f c.1 c.2)

def groupGowersType := ∀ {G : Type u} [Fintype G] [AddCommGroup G], ℕ → (G → ℂ) → ℝ

def groupGowers : groupGowersType :=
  fun j f => (groupCubeMean (j := j) (fun _ => f)).re ^ ((2 ^ j : ℝ)⁻¹)

/-- The finite sample space contains one index for each occurrence, including repetitions. -/
abbrev DirectionDraw {G : Type u} {j : ℕ} (H : Fin j → Multiset G) :=
  (i : Fin j) → Fin ((H i).toList.length)

def boxShiftsType := ∀ {G : Type u} [Sub G] {j : ℕ} (H : Fin j → Multiset G),
  DirectionDraw H → DirectionDraw H → (Fin j → G)

def boxShifts : boxShiftsType :=
  fun H a b i => (H i).toList.get (a i) - (H i).toList.get (b i)

def groupBoxMixedType := ∀ {G : Type u} [Fintype G] [AddCommGroup G] {j : ℕ},
  (Fin j → Multiset G) → (CubeVertex j → G → ℂ) → ℂ

/-- The three factors of the draw space are the base and the two independent direction draws. -/
def groupBoxMixed : groupBoxMixedType :=
  fun H f => finiteAverage Finset.univ
    (fun c : _ × (DirectionDraw H × DirectionDraw H) =>
      cornerProduct f c.1 (boxShifts H c.2.1 c.2.2))

def groupBoxType := ∀ {G : Type u} [Fintype G] [AddCommGroup G] {j : ℕ},
  (Fin j → Multiset G) → (G → ℂ) → ℂ

def groupBox : groupBoxType := fun H f => groupBoxMixed H (fun _ => f)

def integerBoxMixedType := ∀ {j : ℕ},
  (Fin j → Multiset ℤ) → (CubeVertex j → (ℤ →₀ ℂ)) → ℂ

/-- The base is summed on the integers, with probability normalization only on the draws.
The empty vertex guarantees finite support in the base. -/
def integerBoxMixed : integerBoxMixedType :=
  fun H f => ∑ᶠ x : ℤ, finiteAverage Finset.univ
    (fun ab : DirectionDraw H × DirectionDraw H =>
      cornerProduct (fun ω => ⇑(f ω)) x (boxShifts H ab.1 ab.2))

def integerBoxType := ∀ {j : ℕ}, (Fin j → Multiset ℤ) → (ℤ →₀ ℂ) → ℂ

def integerBox : integerBoxType := fun H f => integerBoxMixed H (fun _ => f)

def memIntervalCubesStatement : Prop :=
  ∀ {j : ℕ} {I : ShortInterval} {x : ℤ} {h : Fin j → ℤ},
    (x, h) ∈ intervalCubes j I ↔ ∀ ω : CubeVertex j, position x h ω ∈ I.integers

/-- The two-sided count with an explicit dimension-dependent constant. -/
def intervalCubeCountStatement : Prop :=
  ∀ (j : ℕ) (I : ShortInterval), 0 < I.integers.card →
    I.integers.card ^ (j + 1) ≤ (j + 1) ^ (j + 1) * (intervalCubes j I).card ∧
    (intervalCubes j I).card ≤ I.integers.card ^ (j + 1)

def intervalGowersOneStatement : Prop :=
  ∀ (j : ℕ) (I : ShortInterval), I.integers.Nonempty → intervalGowers j I (fun _ => 1) = 1

def groupGowersOneStatement : Prop :=
  ∀ {G : Type u} [Fintype G] [AddCommGroup G] (j : ℕ), groupGowers j (fun _ : G => 1) = 1

def integerBoxSumStatement : Prop :=
  ∀ {j : ℕ} (H : Fin j → Multiset ℤ) (f : CubeVertex j → (ℤ →₀ ℂ)),
    integerBoxMixed H f = ∑ x ∈ (f ∅).support, finiteAverage Finset.univ
      (fun ab : DirectionDraw H × DirectionDraw H =>
        cornerProduct (fun ω => ⇑(f ω)) x (boxShifts H ab.1 ab.2))

end CubeSpec
end
end LocalUniformity
