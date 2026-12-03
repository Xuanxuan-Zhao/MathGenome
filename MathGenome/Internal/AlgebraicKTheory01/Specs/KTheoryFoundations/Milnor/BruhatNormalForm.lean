import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Block

/-! The matrix part of the Bruhat construction in SE02. -/

noncomputable section

universe u

namespace KTheoryFoundations.Specs.Bruhat

open Matrix

abbrev Mat (F : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) F

/-- The permutation sends a column to the row of its nonzero entry. -/
structure Monomial (F : Type u) [Field F] (n : ℕ) where
  perm : Equiv.Perm (Fin n)
  weight : Fin n → Fˣ

variable {F : Type u} [Field F] {n : ℕ}

def Monomial.matrix (m : Monomial F n) : Mat F n :=
  Matrix.of fun i j => if i = m.perm j then (m.weight j : F) else 0

def Monomial.mul (m k : Monomial F n) : Monomial F n :=
  ⟨k.perm.trans m.perm, fun j => m.weight (k.perm j) * k.weight j⟩

def Monomial.diagonal (d : Fin n → Fˣ) : Monomial F n :=
  ⟨Equiv.refl _, d⟩

/-- The upper unitriangular matrices, specified by their entries. -/
def Upper (a : Mat F n) : Prop :=
  (∀ i j, j < i → a i j = 0) ∧ ∀ i, a i i = 1

def Cell (g : Mat F n) (m : Monomial F n) : Prop :=
  ∃ a b, Upper a ∧ Upper b ∧ g = a * m.matrix * b

/-- Coordinates of the two unitriangular factors, with the left sign convention of SE02. -/
structure SimpleRoot (n : ℕ) where
  row : Fin n
  col : Fin n
  adjacent : (row : ℕ) + 1 = (col : ℕ)

def SimpleRoot.swap (α : SimpleRoot n) : Equiv.Perm (Fin n) :=
  Equiv.swap α.row α.col

def SimpleRoot.w (α : SimpleRoot n) (t : Fˣ) : Monomial F n :=
  ⟨α.swap, fun j => if j = α.row then -t⁻¹ else if j = α.col then t else 1⟩

def SimpleRoot.h (α : SimpleRoot n) (t : Fˣ) : Monomial F n :=
  Monomial.diagonal (fun j => if j = α.row then t else if j = α.col then t⁻¹ else 1)

def LeftPositive (α : SimpleRoot n) (m : Monomial F n) : Prop :=
  m.perm.symm α.row < m.perm.symm α.col

def RightPositive (β : SimpleRoot n) (m : Monomial F n) : Prop :=
  m.perm β.row < m.perm β.col

def LeftCoordinate (α : SimpleRoot n) (g : Mat F n) (m : Monomial F n) (u : F) : Prop :=
  ∃ a b, Upper a ∧ Upper b ∧ g = a * m.matrix * b ∧ u = -a α.row α.col

def RightCoordinate (β : SimpleRoot n) (g : Mat F n) (m : Monomial F n) (v : F) : Prop :=
  ∃ a b, Upper a ∧ Upper b ∧ g = a * m.matrix * b ∧ v = b β.row β.col

def leftPivot (α : SimpleRoot n) (m : Monomial F n) (u : F) : Monomial F n := by
  classical
  exact if hu : u = 0 then (α.w 1).mul m
    else if LeftPositive α m then (α.w 1).mul m
    else (α.h (Units.mk0 u hu)⁻¹).mul m

def rightPivot (β : SimpleRoot n) (m : Monomial F n) (v : F) : Monomial F n := by
  classical
  exact if hv : v = 0 then m.mul (β.w (-1))
    else if RightPositive β m then m.mul (β.w (-1))
    else m.mul (β.h (Units.mk0 v hv))

/-- Pivot elimination, stated for all sizes, in the determinant-one matrix group. -/
def UniqueCell : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) F),
    ∃! m : Monomial F n, m.matrix.det = 1 ∧ Cell (g : Mat F n) m

def MonomialProduct : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (m k : Monomial F n),
    (m.mul k).matrix = m.matrix * k.matrix

def MonomialFaithful : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ},
    Function.Injective (Monomial.matrix : Monomial F n → Mat F n)

def UnipotentUpdate : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (a b g : Mat F n) (m : Monomial F n),
    Upper a → Upper b → Cell g m →
      Cell (a * g * b) m ∧
      (∀ α u, LeftCoordinate α g m u → LeftCoordinate α (g * b) m u) ∧
      (∀ β v, RightCoordinate β g m v → RightCoordinate β (a * g) m v)

def DiagonalUpdate : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (g : Mat F n) (m : Monomial F n) (d : Fin n → Fˣ),
    let D := Monomial.diagonal d
    Cell g m →
      Cell (D.matrix * g) (D.mul m) ∧ Cell (g * D.matrix) (m.mul D) ∧
      (∀ α u, LeftCoordinate α g m u → LeftCoordinate α (g * D.matrix) (m.mul D) u) ∧
      (∀ β v, RightCoordinate β g m v → RightCoordinate β (D.matrix * g) (D.mul m) v)

def CoordinateUniqueness : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (g : Mat F n) (m : Monomial F n) (α : SimpleRoot n),
    ((¬ LeftPositive α m) → ∀ u u', LeftCoordinate α g m u →
      LeftCoordinate α g m u' → u = u') ∧
    ((¬ RightPositive α m) → ∀ v v', RightCoordinate α g m v →
      RightCoordinate α g m v' → v = v')

/-- Splitting off the simple root leaves a factor with zero entry there. -/
def CoordinateSplitting : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (g : Mat F n) (m : Monomial F n) (α : SimpleRoot n)
    (t : F),
    (LeftCoordinate α g m t ↔ ∃ a b, Upper a ∧ Upper b ∧ a α.row α.col = 0 ∧
      g = a * transvection α.row α.col (-t) * m.matrix * b) ∧
    (RightCoordinate α g m t ↔ ∃ a b, Upper a ∧ Upper b ∧ b α.row α.col = 0 ∧
      g = a * m.matrix * transvection α.row α.col t * b)

def ReflectionUpdate : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (g : Mat F n) (m : Monomial F n) (α : SimpleRoot n)
    (t : F),
    (LeftCoordinate α g m t → Cell ((α.w (1 : Fˣ)).matrix * g) (leftPivot α m t)) ∧
    (RightCoordinate α g m t → Cell (g * (α.w (-1 : Fˣ)).matrix) (rightPivot α m t))

/-- The signs and residual coordinates after the first reflection, prior to the
other reflection. The two initial coordinates are taken from the same factorization. -/
def ResidualCoordinates : Prop :=
  ∀ {F : Type u} [Field F] {n : ℕ} (m : Monomial F n) (α β : SimpleRoot n)
    (a b : Mat F n), Upper a → Upper b →
    let g := a * m.matrix * b
    let u := -a α.row α.col
    let v := b β.row β.col
    let gl := (α.w (1 : Fˣ)).matrix * g
    let gr := g * (β.w (-1 : Fˣ)).matrix
    let ml := leftPivot α m u
    let mr := rightPivot β m v
    let forward := m.perm β.row = α.row ∧ m.perm β.col = α.col
    let reverse := m.perm β.row = α.col ∧ m.perm β.col = α.row
    (¬ forward → ¬ reverse →
      (RightPositive β ml ↔ RightPositive β m) ∧ (LeftPositive α mr ↔ LeftPositive α m) ∧
      (¬ RightPositive β m → RightCoordinate β gl ml v) ∧
      (¬ LeftPositive α m → LeftCoordinate α gr mr u)) ∧
    (forward →
      let f : F := (m.weight β.row : F) / (m.weight β.col : F)
      let q := v - u / f
      ¬ RightPositive β ml ∧ ¬ LeftPositive α mr ∧
        RightCoordinate β gl ml q ∧ LeftCoordinate α gr mr (-(f * q))) ∧
    (reverse →
      let f : F := (m.weight β.col : F) / (m.weight β.row : F)
      (RightPositive β ml ↔ u = 0) ∧ (LeftPositive α mr ↔ v = 0) ∧
      (u ≠ 0 → RightCoordinate β gl ml (v - f / u)) ∧
      (v ≠ 0 → LeftCoordinate α gr mr (u - f / v)))

end KTheoryFoundations.Specs.Bruhat
