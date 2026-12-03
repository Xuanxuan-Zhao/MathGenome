import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Algebra.Group.Defs

/-! The bottom and right edges of a square give a word on the axis edges. -/

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u v

namespace KTheoryFoundations.BisimplicialDiagonalSubdivisionSpec

/-- Contravariant restriction in both simplicial degrees. -/
abbrev Restriction (B : ℕ → ℕ → Type u) :=
  ∀ {p' q' p q : ℕ}, (⦋p'⦌ ⟶ ⦋p⦌) → (⦋q'⦌ ⟶ ⦋q⦌) → B p q → B p' q'

variable {B : ℕ → ℕ → Type u}

def RespectsIdentity (R : Restriction B) : Prop :=
  ∀ {p q : ℕ} (x : B p q), R (𝟙 ⦋p⦌) (𝟙 ⦋q⦌) x = x

def RespectsComposition (R : Restriction B) : Prop :=
  ∀ {p'' q'' p' q' p q : ℕ}
    (f : ⦋p''⦌ ⟶ ⦋p'⦌) (g : ⦋q''⦌ ⟶ ⦋q'⦌)
    (f' : ⦋p'⦌ ⟶ ⦋p⦌) (g' : ⦋q'⦌ ⟶ ⦋q⦌) (x : B p q),
    R f g (R f' g' x) = R (f ≫ f') (g ≫ g') x

def horizontalFace (R : Restriction B) {p q : ℕ} (i : Fin (p + 2)) :
    B (p + 1) q → B p q :=
  R (δ i) (𝟙 ⦋q⦌)

def verticalFace (R : Restriction B) {p q : ℕ} (i : Fin (q + 2)) :
    B p (q + 1) → B p q :=
  R (𝟙 ⦋p⦌) (δ i)

def horizontalDegeneracy (R : Restriction B) {p q : ℕ} (i : Fin (p + 1)) :
    B p q → B (p + 1) q :=
  R (σ i) (𝟙 ⦋q⦌)

def verticalDegeneracy (R : Restriction B) {p q : ℕ} (i : Fin (q + 1)) :
    B p q → B p (q + 1) :=
  R (𝟙 ⦋p⦌) (σ i)

variable {G : Type v}

def HorizontalDegeneracies (R : Restriction B) [One G] (h : B 1 0 → G) : Prop :=
  ∀ x : B 0 0, h (horizontalDegeneracy R 0 x) = 1

def VerticalDegeneracies (R : Restriction B) [One G] (v : B 0 1 → G) : Prop :=
  ∀ x : B 0 0, v (verticalDegeneracy R 0 x) = 1

def HorizontalTriangles (R : Restriction B) [Mul G] (h : B 1 0 → G) : Prop :=
  ∀ x : B 2 0,
    h (horizontalFace R 0 x) * h (horizontalFace R 2 x) = h (horizontalFace R 1 x)

def VerticalTriangles (R : Restriction B) [Mul G] (v : B 0 1 → G) : Prop :=
  ∀ x : B 0 2,
    v (verticalFace R 0 x) * v (verticalFace R 2 x) = v (verticalFace R 1 x)

def Squares (R : Restriction B) [Mul G] (h : B 1 0 → G) (v : B 0 1 → G) : Prop :=
  ∀ x : B 1 1,
    v (horizontalFace R 0 x) * h (verticalFace R 1 x) =
      h (verticalFace R 0 x) * v (horizontalFace R 1 x)

set_option linter.checkUnivs false in
abbrev WordType :=
  ∀ {B : ℕ → ℕ → Type u}, Restriction B →
    ∀ {G : Type v} [Mul G],
    (B 1 0 → G) → (B 0 1 → G) → B 1 1 → G

/-- Traverse the bottom edge and then the right edge, multiplying the later edge on the left. -/
def word : WordType.{u, v} :=
  fun {_} R {_} [_] h v x ↦ v (horizontalFace R 0 x) * h (verticalFace R 1 x)

def word_diagonalDegeneracy : Prop :=
  ∀ {B : ℕ → ℕ → Type u} (R : Restriction B), RespectsComposition R →
    ∀ {G : Type v} [Group G] (h : B 1 0 → G) (v : B 0 1 → G),
      HorizontalDegeneracies R h → VerticalDegeneracies R v →
      ∀ x : B 0 0, word R h v (R (σ 0) (σ 0) x) = 1

def word_diagonalTriangle : Prop :=
  ∀ {B : ℕ → ℕ → Type u} (R : Restriction B), RespectsComposition R →
    ∀ {G : Type v} [Group G] (h : B 1 0 → G) (v : B 0 1 → G),
      HorizontalTriangles R h → VerticalTriangles R v → Squares R h v →
      ∀ z : B 2 2,
        word R h v (R (δ 0) (δ 0) z) * word R h v (R (δ 2) (δ 2) z) =
          word R h v (R (δ 1) (δ 1) z)

def word_horizontalAxis : Prop :=
  ∀ {B : ℕ → ℕ → Type u} (R : Restriction B),
    RespectsIdentity R → RespectsComposition R →
    ∀ {G : Type v} [Group G] (h : B 1 0 → G) (v : B 0 1 → G),
      VerticalDegeneracies R v → ∀ a : B 1 0, word R h v (verticalDegeneracy R 0 a) = h a

def word_verticalAxis : Prop :=
  ∀ {B : ℕ → ℕ → Type u} (R : Restriction B),
    RespectsIdentity R → RespectsComposition R →
    ∀ {G : Type v} [Group G] (h : B 1 0 → G) (v : B 0 1 → G),
      HorizontalDegeneracies R h → ∀ b : B 0 1, word R h v (horizontalDegeneracy R 0 b) = v b

end KTheoryFoundations.BisimplicialDiagonalSubdivisionSpec
