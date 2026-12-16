import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.PrefixLimits
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Laws.ShiftEntropy
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Phases.PhaseExtension
import Mathlib.Topology.Instances.ZMod
import Mathlib.Data.ZMod.QuotientRing

open Filter MeasureTheory TopologicalSpace
open scoped Topology ENNReal

namespace ShiftLimits.ResidueBackgroundSpec

open ProcessSpec EntropySpec
noncomputable section
set_option synthInstance.maxSize 300

scoped instance (m : ℕ) : MeasurableSpace (ZMod m) := ⊤
scoped instance (m : ℕ) : BorelSpace (ZMod m) := ⟨borel_eq_top_of_discrete.symm⟩
scoped instance (m : ℕ+) : NeZero (m : ℕ) := ⟨m.ne_zero⟩

abbrev Residues := ∀ m : ℕ+, ZMod (m : ℕ)
abbrev Background := Residues × (Circle × (ℤ → Circle))

def residue (n : ℤ) : Residues := fun _ => n

def primePower (p : Nat.Primes) (k : ℕ) : ℕ+ :=
  ⟨(p : ℕ) ^ k, pow_pos p.property.pos _⟩

def truncated (w : Phase) (B : ℤ) (n : ℕ) : Circle :=
  ∏ p ∈ (Finset.range (B.toNat + 1)).filter Nat.Prime, w p ^ n.factorization p

def conductorPart (χ : LocalUniformity.ModelCharacter) (n : ℕ) : ℕ :=
  ∏ p ∈ (χ.level : ℕ).primeFactors, p ^ n.factorization p

def backgroundRow (χ : LocalUniformity.ModelCharacter) (w : Phase) : Path Background :=
  fun i => (residue i, (Phase.characterStar χ).circleExtend i, fun B => truncated w B i.toNat)

def residuePath (x : Path Background) : Path Residues := fun i => (x i).1

def characterPath (x : Path Background) : Path Circle := fun i => (x i).2.1

def truncationPath (B : ℤ) (x : Path Background) : Path Circle := fun i => (x i).2.2 B

def adjoinRow {E : Type*} (χ : LocalUniformity.ModelCharacter) (w : Phase)
    (a : Path E) : Path (E × Background) := pairPaths a (backgroundRow χ w)

/-- All components can be adjoined along a further subsequence of any growing cutoffs. -/
def adjoinStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [MetrizableSpace E] [CompactSpace E]
      [MeasurableSpace E] [BorelSpace E]
    (a : ℕ → Path E) (N : ℕ → ℕ+) (χ : LocalUniformity.ModelCharacter) (w : Phase),
    Tendsto (fun j => (N j : ℕ)) atTop atTop →
    ∃ (φ : ℕ → ℕ) (μ : ProcessLaw (E × Background)), StrictMono φ ∧
      IsShiftLimitAlong (fun j => adjoinRow χ w (a (φ j))) (N ∘ φ) μ ∧ Stationary μ ∧
      ∀ ν : ProcessLaw E, IsShiftLimitAlong a N ν → firstProcessMarginal μ = ν

/-- Project any adjoined joint limit onto the residue, character, and truncation coordinates. -/
def projectionStatement : Prop :=
  ∀ {E : Type*} [TopologicalSpace E] [SecondCountableTopology E]
      [MeasurableSpace E] [BorelSpace E]
    (a : ℕ → Path E) (N : ℕ → ℕ+) (χ : LocalUniformity.ModelCharacter) (w : Phase)
    (μ : ProcessLaw (E × Background)),
    IsShiftLimitAlong (fun j => adjoinRow χ w (a j)) N μ →
    IsShiftLimitAlong (fun _ => backgroundRow χ w) N (secondProcessMarginal μ)

/-- Almost sure compatibility and translation, and uniform one-coordinate marginals. -/
def residueLawsStatement : Prop :=
  ∀ (χ : LocalUniformity.ModelCharacter) (w : Phase) (N : ℕ → ℕ+) (μ : ProcessLaw Background),
    IsShiftLimitAlong (fun _ => backgroundRow χ w) N μ →
    (∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i (m n : ℕ+) (h : (m : ℕ) ∣ (n : ℕ)),
      ZMod.castHom h (ZMod (m : ℕ)) (residuePath x i n) = residuePath x i m) ∧
    (∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i m,
      residuePath x (i + 1) m = residuePath x i m + 1) ∧
    (∀ i (m : ℕ+) (z : ZMod (m : ℕ)),
      (μ : Measure (Path Background)) {x | residuePath x i m = z} = ((m : ℕ) : ℝ≥0∞)⁻¹) ∧
    (∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i p, ∃ k : ℕ,
      residuePath x i (primePower p k) ≠ 0)

/-- The completed character is evaluated after removing every conductor-prime power. -/
def characterStripStatement : Prop :=
  ∀ (χ : LocalUniformity.ModelCharacter) (n : ℕ), 0 < n →
    (n / conductorPart χ n).Coprime (χ.level : ℕ) ∧
    ((Phase.characterStar χ n : Circle) : ℂ) =
      χ.character ((n / conductorPart χ n : ℕ) : ZMod (χ.level : ℕ))

def conductorOneStatement : Prop :=
  ∀ (χ : LocalUniformity.ModelCharacter), χ.character.conductor = 1 →
    Phase.characterStar χ = 1

/-- The character and every truncation are almost surely obtained by measurable
one-site decoding of the residues, using the same decoder at every site. -/
def decodingStatement : Prop :=
  ∀ (χ : LocalUniformity.ModelCharacter) (w : Phase) (N : ℕ → ℕ+) (μ : ProcessLaw Background),
    IsShiftLimitAlong (fun _ => backgroundRow χ w) N μ →
    ∃ (c : Residues → Circle) (t : ℤ → Residues → Circle),
      Measurable c ∧ (∀ B, Measurable (t B)) ∧
      ∀ᵐ x ∂(μ : Measure (Path Background)), ∀ i,
        characterPath x i = c (residuePath x i) ∧
        ∀ B, truncationPath B x i = t B (residuePath x i)

/-- Zero entropy of the coherent residues and each of their decoded factors. -/
def entropyStatement : Prop :=
  ∀ (χ : LocalUniformity.ModelCharacter) (w : Phase) (N : ℕ → ℕ+) (μ : ProcessLaw Background),
    IsShiftLimitAlong (fun _ => backgroundRow χ w) N μ →
    processEntropy (μ.map residuePath) = 0 ∧ processEntropy (μ.map characterPath) = 0 ∧
      ∀ B, processEntropy (μ.map (truncationPath B)) = 0

end
end ShiftLimits.ResidueBackgroundSpec
