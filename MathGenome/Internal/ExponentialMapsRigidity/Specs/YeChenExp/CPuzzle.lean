import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef

open Function Set

namespace Specs.YeChenExp.CPuzzle

open CPuzzleDef Exp Geometry

def puzzlePiece_domain_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}, PuzzleBoundary c Γ →
    PuzzlePieceDefined c Γ n z →
    D12Complex.IsDomain (puzzlePiece c Γ n z) ∧
      IsSimplyConnected (puzzlePiece c Γ n z) ∧ puzzlePiece c Γ n z ≠ univ

def puzzlePiece_nested_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {m n : ℕ} {z w : ℂ}, PuzzleBoundary c Γ → m ≤ n →
    (puzzlePiece c Γ n z ∩ puzzlePiece c Γ m w).Nonempty →
      puzzlePiece c Γ n z ⊆ puzzlePiece c Γ m w

def puzzlePiece_step_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}, PuzzleBoundary c Γ →
    PuzzlePieceDefined c Γ (n + 1) z →
    let U := puzzlePiece c Γ n (f c z)
    let V := puzzlePiece c Γ (n + 1) z
    (0 ∉ U → ∃ g : ℂ → ℂ, D12Complex.BiholomorphicPair V U (f c) g) ∧
    (0 ∈ U → V = f c ⁻¹' U ∧ IsSimplyConnected V ∧
      PlaneHolomorphicCover V (U \ {0}) (f c))

def puzzleAdmissible_iff_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ),
    PuzzleAdmissible c Γ x q m ↔ lagPoint c x q 0 ∉ puzzleBoundaryAt c Γ m

def puzzleActive_iff_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i : ℕ}, i ≤ q →
    PuzzlePieceDefined c Γ (m + i) (lagPoint c x q i) →
    (PuzzleActive c Γ x q m i ↔ lagPiece c Γ x q m i = centralPiece c Γ (m + i))

def recurs_centralOrbitAvoids_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ}, PuzzleBoundary c Γ → Recurs c → CentralOrbitAvoids c Γ

/-- The least target lag containing zero determines the single omitted point. -/
def lagPiece_iterate_image_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {x : ℂ} {q m i j : ℕ},
    PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m → j < i → i ≤ q →
    let U := lagPiece c Γ x q m
    ((∀ k ∈ Ico j i, 0 ∉ U k) → (f c)^[i - j] '' U i = U j) ∧
    (∀ k ∈ Ico j i, 0 ∈ U k → (∀ l ∈ Ico j k, 0 ∉ U l) →
      a c (k - j) ∈ U j ∧ (f c)^[i - j] '' U i = U j \ {a c (k - j)})

def puzzlePiece_compl_nontrivial_type : Prop :=
  ∀ {c : ℂ} {Γ : Set ℂ} {n : ℕ} {z : ℂ}, PuzzleBoundary c Γ →
    PuzzlePieceDefined c Γ n z → (puzzlePiece c Γ n z)ᶜ.Nontrivial

end Specs.YeChenExp.CPuzzle
