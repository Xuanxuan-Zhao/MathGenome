import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableSteinbergPresentation

/-! Root lifts and the normalization of the Steinberg symbol in the stable kernel. -/

noncomputable section

universe u

namespace KTheoryFoundations.Specs.RootLifts

open scoped commutatorElement
open SteinbergPresentation (Steinberg K₂ generator toElementary)
open StableLinear (StableGL FiniteGL ofFinite)
open ElementaryGroups (ElementarySubgroup)

variable {F : Type u} [Field F]

/-- Natural index zero denotes the first coordinate. -/
def x {i j : ℕ} (hij : i ≠ j) (t : F) : Steinberg F :=
  generator ⟨i, j, hij, t⟩

def w {i j : ℕ} (hij : i ≠ j) (a : Fˣ) : Steinberg F :=
  x hij (a : F) * x hij.symm (-(↑(a⁻¹) : F)) * x hij (a : F)

def h {i j : ℕ} (hij : i ≠ j) (a : Fˣ) : Steinberg F :=
  w hij a * w hij (-1)

def project : Steinberg F →* StableGL F :=
  (ElementarySubgroup F).subtype.comp toElementary

/-- The permutation acts on column indices, with its scale assigned to the source column. -/
def HasMonomialImage (g : Steinberg F) (σ : Equiv.Perm ℕ) (d : ℕ → Fˣ) : Prop :=
  ∃ (n : ℕ) (A : FiniteGL F n), project g = ofFinite n A ∧
    (∀ k, n ≤ k → σ k = k ∧ d k = 1) ∧
    ∀ i j : Fin n, A.val i j = if (i : ℕ) = σ j then (d j : F) else 0

def signedScale (i j : ℕ) (a : Fˣ) (k : ℕ) : Fˣ :=
  if k = i then -a⁻¹ else if k = j then a else 1

def diagonalScale (i j : ℕ) (a : Fˣ) (k : ℕ) : Fˣ :=
  if k = i then a else if k = j then a⁻¹ else 1

def symbolWord (a b : Fˣ) : Steinberg F :=
  ⁅h (i := 0) (j := 1) (by decide) a, h (i := 0) (j := 2) (by decide) b⁆

/-- The canonical kernel lift of the commutator. `SymbolCoe` asserts its defining equality. -/
def symbol (a b : Fˣ) : K₂ F := by
  classical
  exact if hmem : symbolWord a b ∈ K₂ F then ⟨symbolWord a b, hmem⟩ else 1

abbrev XType := ∀ {F : Type u} [Field F] {i j : ℕ}, i ≠ j → F → Steinberg F
abbrev WType := ∀ {F : Type u} [Field F] {i j : ℕ}, i ≠ j → Fˣ → Steinberg F
abbrev ProjectType := ∀ {F : Type u} [Field F], Steinberg F →* StableGL F
abbrev MonomialImageType :=
  ∀ {F : Type u} [Field F], Steinberg F → Equiv.Perm ℕ → (ℕ → Fˣ) → Prop
abbrev ScaleType := ∀ {F : Type u} [Field F], ℕ → ℕ → Fˣ → ℕ → Fˣ
abbrev SymbolType := ∀ {F : Type u} [Field F], Fˣ → Fˣ → K₂ F

def WImage : Prop :=
  ∀ {F : Type u} [Field F] {i j : ℕ} (hij : i ≠ j) (a : Fˣ),
    HasMonomialImage (w hij a) (Equiv.swap i j) (signedScale i j a)

def HImage : Prop :=
  ∀ {F : Type u} [Field F] {i j : ℕ} (hij : i ≠ j) (a : Fˣ),
    HasMonomialImage (h hij a) 1 (diagonalScale i j a)

def ConjRoot : Prop :=
  ∀ {F : Type u} [Field F] {g : Steinberg F} {σ : Equiv.Perm ℕ} {d : ℕ → Fˣ},
    HasMonomialImage g σ d → ∀ {i j : ℕ} (hij : i ≠ j) (t : F),
      g * x hij t * g⁻¹ = x (σ.injective.ne hij) ((d i : F) / (d j : F) * t)

def CommOfLifts : Prop :=
  ∀ {F : Type u} [Field F] {g g' q q' : Steinberg F},
    project g = project g' → project q = project q' → ⁅g, q⁆ = ⁅g', q'⁆

def SymbolCoe : Prop :=
  ∀ {F : Type u} [Field F] (a b : Fˣ), (symbol a b : Steinberg F) = symbolWord a b

def SymbolMulLeft : Prop :=
  ∀ {F : Type u} [Field F] (a b c : Fˣ), symbol (a * b) c = symbol a c * symbol b c

def SymbolMulRight : Prop :=
  ∀ {F : Type u} [Field F] (a b c : Fˣ), symbol a (b * c) = symbol a b * symbol a c

def SymbolDefect : Prop :=
  ∀ {F : Type u} [Field F] (a b : Fˣ),
    (symbol a b : Steinberg F) =
      h (i := 0) (j := 1) (by decide) a * h (i := 0) (j := 1) (by decide) b *
      (h (i := 0) (j := 1) (by decide) (a * b))⁻¹

def RankOne : Prop :=
  ∀ {F : Type u} [Field F] {i j : ℕ} (hij : i ≠ j) (a b : Fˣ),
    (a : F) + (b : F) = 1 → w hij a * w hij (-1) * w hij b = w hij (a * b)

def SymbolSteinberg : Prop :=
  ∀ {F : Type u} [Field F] (a b : Fˣ), (a : F) + (b : F) = 1 → symbol a b = 1

end KTheoryFoundations.Specs.RootLifts
