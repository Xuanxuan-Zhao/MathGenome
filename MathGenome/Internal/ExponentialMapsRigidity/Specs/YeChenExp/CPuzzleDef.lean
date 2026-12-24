import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Exp
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.Data.ENat.Lattice

noncomputable section

open Function Set

namespace Specs.YeChenExp.CPuzzleDef

abbrev PuzzleBoundary_type := ℂ → Set ℂ → Prop

/-- The hypotheses on the boundary for the nonzero exponential parameter `c`. -/
def PuzzleBoundary : PuzzleBoundary_type := fun c Γ =>
  c ≠ 0 ∧ Γ.Nonempty ∧ IsClosed Γ ∧ MapsTo (Exp.f c) Γ Γ ∧ 0 ∉ Γ ∧
    ∀ z ∈ Γᶜ, IsSimplyConnected (connectedComponentIn Γᶜ z)

abbrev puzzleBoundaryAt_type := ℂ → Set ℂ → ℕ → Set ℂ

/-- The boundary Γₙ at depth `n`. -/
def puzzleBoundaryAt : puzzleBoundaryAt_type := fun c Γ n => (Exp.f c)^[n] ⁻¹' Γ

abbrev PuzzlePieceDefined_type := ℂ → Set ℂ → ℕ → ℂ → Prop

def PuzzlePieceDefined : PuzzlePieceDefined_type := fun c Γ n z =>
  z ∉ puzzleBoundaryAt c Γ n

abbrev puzzlePiece_type := ℂ → Set ℂ → ℕ → ℂ → Set ℂ

/-- The component Pₙ(z), with the empty set as the representative at a boundary mark. -/
def puzzlePiece : puzzlePiece_type := fun c Γ n z =>
  connectedComponentIn (puzzleBoundaryAt c Γ n)ᶜ z

abbrev centralPiece_type := ℂ → Set ℂ → ℕ → Set ℂ

/-- The central piece Vₙ, available when aₙ lies off Γ. -/
def centralPiece : centralPiece_type := fun c Γ n => puzzlePiece c Γ n 0

abbrev centralRadius_type := ℂ → Set ℂ → ℕ → ℝ

/-- The conformal radius Rₙ of the central piece at zero. -/
def centralRadius : centralRadius_type := fun c Γ n =>
  Geometry.conformalRadius (centralPiece c Γ n) 0

abbrev CentralPrefix_type := ℂ → Set ℂ → ℕ → Prop

/-- Simultaneous availability of all central pieces through depth `N`, inclusive. -/
def CentralPrefix : CentralPrefix_type := fun c Γ N =>
  ∀ j ≤ N, Exp.a c j ∉ Γ

abbrev CentralOrbitAvoids_type := ℂ → Set ℂ → Prop

def CentralOrbitAvoids : CentralOrbitAvoids_type := fun c Γ =>
  ∀ j : ℕ, Exp.a c j ∉ Γ

abbrev lagPoint_type := ℂ → ℂ → ℕ → ℕ → ℂ

/-- The point yᵢ at lag `i ≤ q` of the orbit segment starting at `x`. -/
def lagPoint : lagPoint_type := fun c x q i => (Exp.f c)^[q - i] x

abbrev lagPiece_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → Set ℂ

/-- The piece Uᵢ at lag `i ≤ q` with terminal depth `m`. -/
def lagPiece : lagPiece_type := fun c Γ x q m i =>
  puzzlePiece c Γ (m + i) (lagPoint c x q i)

abbrev PuzzleAdmissible_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → Prop

/-- Each marked point has a piece at its prescribed depth. -/
def PuzzleAdmissible : PuzzleAdmissible_type := fun c Γ x q m =>
  ∀ i ≤ q, PuzzlePieceDefined c Γ (m + i) (lagPoint c x q i)

abbrev PuzzleActive_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → Prop

/-- An active lag is a lag of the segment whose piece contains zero. -/
def PuzzleActive : PuzzleActive_type := fun c Γ x q m i =>
  i ≤ q ∧ 0 ∈ lagPiece c Γ x q m i

abbrev PuzzlePeriod_type := ℂ → Set ℂ → ℕ → ℕ → Prop

/-- A genuine period at depth `n` is a positive time below `n` whose orbit
point belongs to the corresponding shallower central piece. -/
def PuzzlePeriod : PuzzlePeriod_type := fun c Γ n s =>
  1 ≤ s ∧ s < n ∧ Exp.a c s ∈ centralPiece c Γ (n - s)

abbrev leastPeriod_type := ℂ → Set ℂ → ℕ → ℕ

/-- At positive depth `n` with the central prefix through `n - 1`, p(n) is
the minimum of the genuine periods together with the sentinel `n`. -/
def leastPeriod : leastPeriod_type := fun c Γ n => by
  classical
  exact (insert n ((Finset.range n).filter (PuzzlePeriod c Γ n))).min'
    ⟨n, Finset.mem_insert_self n _⟩

abbrev firstReturnTime_type := ℂ → Set ℂ → ℕ → ℕ∞

/-- The first positive return to Vₘ when it exists, with infinity for an empty return set. -/
def firstReturnTime : firstReturnTime_type := fun c Γ m =>
  ⨅ s : {s : ℕ // 1 ≤ s ∧ Exp.a c s ∈ centralPiece c Γ m}, (s.val : ℕ∞)

def leastPeriod_spec_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (n : ℕ), 1 ≤ n → CentralPrefix c Γ (n - 1) →
    (leastPeriod c Γ n = n ∨ PuzzlePeriod c Γ n (leastPeriod c Γ n)) ∧
      leastPeriod c Γ n ≤ n ∧
      ∀ s, PuzzlePeriod c Γ n s → leastPeriod c Γ n ≤ s

def leastPeriod_one_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ), leastPeriod c Γ 1 = 1

def firstReturnTime_eq_nat_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (m s : ℕ), PuzzlePieceDefined c Γ m 0 →
    (firstReturnTime c Γ m = (s : ℕ∞) ↔
      (1 ≤ s ∧ Exp.a c s ∈ centralPiece c Γ m) ∧
      ∀ t, 1 ≤ t → Exp.a c t ∈ centralPiece c Γ m → s ≤ t)

def firstReturnTime_eq_top_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (m : ℕ), PuzzlePieceDefined c Γ m 0 →
    (firstReturnTime c Γ m = ⊤ ↔
      ∀ t, 1 ≤ t → Exp.a c t ∉ centralPiece c Γ m)

end Specs.YeChenExp.CPuzzleDef
