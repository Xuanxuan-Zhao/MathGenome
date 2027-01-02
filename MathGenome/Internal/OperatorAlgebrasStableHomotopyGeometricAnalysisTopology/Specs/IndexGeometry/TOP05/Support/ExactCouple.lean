import MathGenome.Internal.AdvancedHomologicalAlgebra.Specs.AdvancedHomologicalAlgebra.DerivedExactCouples
import Mathlib.Algebra.Homology.ShortComplex.Ab

noncomputable section
open AdvancedHomologicalAlgebra CategoryTheory
namespace IndexGeometry.TOP05.Couples
universe u
abbrev Couple := ExactCouple Ab.{u} 0
variable (C : Couple.{u})

abbrev i (p n : ℤ) := (C.i p (p+1) n rfl).hom
abbrev j (p n : ℤ) := (C.j p p n (by omega)).hom
abbrev k (p n : ℤ) := (C.k p (p+1) n (n+1) rfl rfl).hom

/-- Graph of the composite of the structure maps, high column to low. -/
inductive Down (n : ℤ) : ∀ a b : ℤ, C.D b n → C.D a n → Prop
| refl (a) (x : C.D a n) : Down n a a x x
| step {a b} {x : C.D b n} {y : C.D (a+1) n} :
    Down n (a+1) b x y → Down n a b x (i C a n y)

/-- t derivations, hence page r = t+1. -/
def Z (t : ℕ) (p n : ℤ) (x : C.E p n) : Prop :=
  ∃ y, Down C (n+1) (p+1) (p+1+t) y (k C p n x)
def B (t : ℕ) (p n : ℤ) (x : C.E p n) : Prop :=
  ∃ y, Down C n (p-t) p y 0 ∧ j C p n y = x
def Arrow (_t : ℕ) (p q n : ℤ) (x : C.E p n) (z : C.E q (n+1)) : Prop :=
  ∃ y, Down C (n+1) (p+1) q y (k C p n x) ∧ j C q (n+1) y = z

/-- A quotient presentation, with its additive structure given on representatives. -/
structure Page (t : ℕ) (p n : ℤ) where
  G : Ab.{u}
  cls : ∀ x, Z C t p n x → G
  onto : ∀ g : G, ∃ x h, cls x h = g
  plus : ∀ x y hx hy, ∃ h, cls (x+y) h = cls x hx + cls y hy
  eq : ∀ x y hx hy, cls x hx = cls y hy ↔ B C t p n (x-y)
  zero : ∀ x hx, cls x hx = 0 ↔ B C t p n x

structure Sequence where
  page : ∀ t p n, Page C t p n
  d : ∀ (t : ℕ) (p q n : ℤ), q = p+1+(t : ℕ) →
    ((page t p n).G →+ (page t q (n+1)).G)
  formula : ∀ t p q n h x hx z (hz : Z C t q (n+1) z), Arrow C t p q n x z →
    d t p q n h ((page t p n).cls x hx) = (page t q (n+1)).cls z hz
  cycles : ∀ t p q n h x hx,
    d t p q n h ((page t p n).cls x hx) = 0 ↔ Z C (t+1) p n x
  boundaries : ∀ t p q n h z hz,
    (page t q (n+1)).cls z hz ∈ (d t p q n h).range ↔ B C (t+1) q (n+1) z
  square : ∀ t p q a n h l g, d t q a (n+1) l (d t p q n h g) = 0
  nested : ∀ t p n x, (Z C (t+1) p n x → Z C t p n x) ∧
    (B C t p n x → B C (t+1) p n x) ∧ (B C t p n x → Z C t p n x)
  initial : ∀ p n x, Z C 0 p n x ∧ (B C 0 p n x ↔ x = 0)

structure Comparison (T : Couple.{u}) where
  f : ∀ p n, C.D p n →+ T.D p n
  g : ∀ p n, C.E p n →+ T.E p n
  ci : ∀ p n x, f p n (i C p n x) = i T p n (f (p+1) n x)
  cj : ∀ p n x, g p n (j C p n x) = j T p n (f p n x)
  ck : ∀ p n x, f (p+1) (n+1) (k C p n x) = k T p n (g p n x)

structure Target where
  A : ℤ → Ab.{u}
  f : ∀ p n, C.D p n →+ A n
  compat : ∀ p n x, f p n (i C p n x) = f (p+1) n x
  exhaustive : ∀ n, ∃ l, ∀ p ≤ l, Function.Bijective (f p n)
  bounded : ∀ n, ∃ b, ∀ p ≥ b, ∀ x : C.D p n, x = 0

def construction : Prop :=
  ∀ C : Couple.{u}, Nonempty C.Derivation ∧
    (∃ F : ℕ → Σ s : ℤ, ExactCouple Ab.{u} s,
      F 0 = ⟨0,C⟩ ∧ (∀ t, ∃ R : (F t).2.Derivation,
        F (t+1) = ⟨(F t).1+1,R.toExactCouple⟩) ∧
      ∀ t, (F t).1 = t) ∧ Nonempty (Sequence C)

def naturality : Prop :=
  ∀ (C T : Couple.{u}) (M : Comparison C T) (S : Sequence C) (R : Sequence T),
  ∃ φ : ∀ t p n, (S.page t p n).G →+ (R.page t p n).G,
    (∀ t p n x hx, ∃ hy, φ t p n ((S.page t p n).cls x hx) =
      (R.page t p n).cls (M.g p n x) hy) ∧
    ∀ t p q n h x, φ t q (n+1) (S.d t p q n h x) = R.d t p q n h (φ t p n x)

/-- First-isomorphism presentation of F(p)/F(p+1), F(p) = range(f p).
In homology take p = -s and n = -j, hence p+1 = -(s-1). -/
def convergence : Prop :=
  ∀ (C : Couple.{u}) (S : Sequence C) (A : Target C) (p n : ℤ),
    (A.f (p+1) n).range ≤ (A.f p n).range ∧
    ∃ N : ℕ, ∀ t ≥ N,
      (∀ x, Z C t p n x ↔ x ∈ (j C p n).range) ∧
      ∃ π : (A.f p n).range →+ (S.page t p n).G, Function.Surjective π ∧
        (∀ x, π x = 0 ↔ x.val ∈ (A.f (p+1) n).range) ∧
        ∀ y hy, π ⟨A.f p n y,y,rfl⟩ = (S.page t p n).cls (j C p n y) hy

def homological : Prop :=
  ∀ (C : Couple.{u}) (S : Sequence C) (s j : ℤ) (t : ℕ),
    ∃ q m : ℤ, q = -s+1+t ∧ m = -j+1 ∧ -q = s-(t+1 : ℤ) ∧ -m = j-1 ∧
      ∃ h, ∀ x hx z hz, Arrow C t (-s) q (-j) x z →
        S.d t (-s) q (-j) h ((S.page t (-s) (-j)).cls x hx) =
          (S.page t q (-j+1)).cls z hz
end IndexGeometry.TOP05.Couples
