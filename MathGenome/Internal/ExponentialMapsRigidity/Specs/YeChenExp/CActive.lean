import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef

open Function Set

namespace Specs.YeChenExp.CActive

open CPuzzleDef Exp

def puzzleBoundaryAt_mono_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ}, PuzzleBoundary c Γ →
    Monotone (puzzleBoundaryAt c Γ)

def centralPrefix_of_avoids_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {N : ℕ}, PuzzleBoundary c Γ →
    a c N ∉ Γ → CentralPrefix c Γ N

def PuzzleActive.centralPrefix_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i : ℕ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
    CPuzzleDef.PuzzleActive c Γ x q m i → CentralPrefix c Γ (m + i)

def activeLag_predecessor_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i h : ℕ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
    CPuzzleDef.PuzzleActive c Γ x q m i → 0 < h → h ≤ i →
    lagPoint c x q (i - h) ∈ lagPiece c Γ x q m (i - h) ∧
    a c h ∈ lagPiece c Γ x q m (i - h) ∧
    (CPuzzleDef.PuzzleActive c Γ x q m (i - h) ↔
      a c h ∈ centralPiece c Γ (m + (i - h)))

def consecutiveActive_eq_leastPeriod_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i h : ℕ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
    CPuzzleDef.PuzzleActive c Γ x q m i → 0 < h → h ≤ i →
    CPuzzleDef.PuzzleActive c Γ x q m (i - h) →
    (∀ j, i - h < j → j < i → ¬ CPuzzleDef.PuzzleActive c Γ x q m j) →
    h = leastPeriod c Γ (m + i)

def PuzzlePeriod.centralPrefix_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n s : ℕ},
    PuzzleBoundary c Γ → CPuzzleDef.PuzzlePeriod c Γ n s → CentralPrefix c Γ n

def PuzzlePeriod.persist_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n s k : ℕ},
    PuzzleBoundary c Γ → CPuzzleDef.PuzzlePeriod c Γ n s → s < k → k ≤ n →
    CPuzzleDef.PuzzlePeriod c Γ k s

def PuzzlePeriod.mapsTo_centralPiece_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n s : ℕ},
    PuzzleBoundary c Γ → CPuzzleDef.PuzzlePeriod c Γ n s →
    MapsTo ((f c)^[s]) (centralPiece c Γ n) (centralPiece c Γ (n - s))

def PuzzlePeriod.orbit_mul_mem_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n s j : ℕ},
    PuzzleBoundary c Γ → CPuzzleDef.PuzzlePeriod c Γ n s → 0 < j → j * s < n →
    a c (j * s) ∈ centralPiece c Γ (n - j * s)

def leastPeriod_mono_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {k n : ℕ},
    PuzzleBoundary c Γ → 1 ≤ k → k ≤ n → CentralPrefix c Γ (n - 1) →
    leastPeriod c Γ k ≤ leastPeriod c Γ n

def leastPeriod_eq_depth_of_mem_boundary_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n : ℕ},
    PuzzleBoundary c Γ → 1 ≤ n → CentralPrefix c Γ (n - 1) → a c n ∈ Γ →
    leastPeriod c Γ n = n

end Specs.YeChenExp.CActive
