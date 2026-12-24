import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CPuzzleDef

noncomputable section

open Function Set
open scoped ENNReal

namespace Specs.YeChenExp.CHeightDef

open CPuzzleDef (lagPiece lagPoint PuzzleAdmissible)

/-- The height at the marked point, including the infinite pole. -/
abbrev lagHeight_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℝ≥0∞
def lagHeight : lagHeight_type := fun c Γ x q m i =>
  Geometry.green (lagPiece c Γ x q m i) 0 (lagPoint c x q i)

/-- The conformal radius at the marked point of its own piece. -/
abbrev lagRadius_type := ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℝ
def lagRadius : lagRadius_type := fun c Γ x q m i =>
  Geometry.conformalRadius (lagPiece c Γ x q m i) (lagPoint c x q i)

/-- A choice of disk chart and inverse at lag `i`, with arbitrary phase. -/
abbrev IsLagRiemannPair_type :=
  ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → (ℂ → ℂ) → (ℂ → ℂ) → Prop
def IsLagRiemannPair : IsLagRiemannPair_type := fun c Γ x q m i χ φ =>
  D12Complex.BiholomorphicPair Base.unitDisk (lagPiece c Γ x q m i) χ φ ∧
    χ 0 = lagPoint c x q i

/-- The disk map Ψⱼ,ᵢ for `i ≤ j ≤ q`, using the forward chart at `j`
and the inverse chart at `i`. Its source coordinate lies in the unit disk. -/
abbrev lagTransition_type := ℂ → ℕ → ℕ → (ℂ → ℂ) → (ℂ → ℂ) → ℂ → ℂ
def lagTransition : lagTransition_type := fun c j i χj φi z =>
  φi ((Exp.f c)^[j - i] (χj z))

/-- The Green height in the target piece of the displaced source mark,
for `i < j ≤ q` and a source coordinate in the unit disk. -/
abbrev movingLagHeight_type :=
  ℂ → Set ℂ → ℂ → ℕ → ℕ → ℕ → ℕ → (ℂ → ℂ) → ℂ → ℝ≥0∞
def movingLagHeight : movingLagHeight_type := fun c Γ x q m j i χj z =>
  Geometry.green (lagPiece c Γ x q m i) 0 ((Exp.f c)^[j - i] (χj z))

def lagHeight_of_zero_not_mem_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ),
    0 ∉ lagPiece c Γ x q m i → lagHeight c Γ x q m i = 0

def lagHeight_eq_top_iff_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ),
    PuzzleAdmissible c Γ x q m → i ≤ q →
    (lagHeight c Γ x q m i = ⊤ ↔ lagPoint c x q i = 0)

/-- Every marked height used as a one-step loss input is finite.
The source mark at lag `q` can still be a pole. -/
def lagHeight_lt_top_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ),
    c ≠ 0 → i < q → lagHeight c Γ x q m i < ⊤

def lagTransition_mapsTo_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m j i : ℕ)
    (χj φj χi φi : ℂ → ℂ),
    PuzzleAdmissible c Γ x q m → i ≤ j → j ≤ q →
    IsLagRiemannPair c Γ x q m j χj φj → IsLagRiemannPair c Γ x q m i χi φi →
    MapsTo (lagTransition c j i χj φi) Base.unitDisk Base.unitDisk

def lagTransition_zero_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m j i : ℕ)
    (χj φj χi φi : ℂ → ℂ),
    i ≤ j → j ≤ q →
    IsLagRiemannPair c Γ x q m j χj φj → IsLagRiemannPair c Γ x q m i χi φi →
    lagTransition c j i χj φi 0 = 0

def movingLagHeight_zero_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m j i : ℕ) (χj φj : ℂ → ℂ),
    i < j → j ≤ q → IsLagRiemannPair c Γ x q m j χj φj →
    movingLagHeight c Γ x q m j i χj 0 = lagHeight c Γ x q m i

/-- Positive iterates omit zero, so the moving height also has a real value. -/
def movingLagHeight_lt_top_type : Prop :=
  ∀ (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m j i : ℕ) (χj : ℂ → ℂ) (z : ℂ),
    c ≠ 0 → i < j → movingLagHeight c Γ x q m j i χj z < ⊤

end Specs.YeChenExp.CHeightDef
