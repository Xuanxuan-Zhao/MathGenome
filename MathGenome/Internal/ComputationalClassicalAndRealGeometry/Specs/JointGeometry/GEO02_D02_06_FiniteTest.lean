import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D02_A02_Torsion
import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn

/-! Finite presentations for the exhaustive geometric torsion test in GEO02-D02-06. -/

open scoped WeierstrassCurve.Affine

namespace Specs.JointGeometry.ShortWeierstrass.FiniteTest

universe u

/-- An index with no ambient arithmetic instances. The arithmetic comes from its tables. -/
structure Code (n : ℕ) where
  index : Fin n
deriving DecidableEq

def codeEquiv (n : ℕ) : Fin n ≃ Code n :=
  ⟨Code.mk, Code.index, fun _ => rfl, fun ⟨_⟩ => rfl⟩

instance (n : ℕ) : Fintype (Code n) := Fintype.ofEquiv _ (codeEquiv n)

def codes (n : ℕ) : List (Code n) := (List.finRange n).map Code.mk

/-- Exact operation tables in a finite labeling of a field. -/
structure Tables (n : ℕ) where
  zero : Code n
  one : Code n
  neg : Code n → Code n
  inv : Code n → Code n
  add : Code n → Code n → Code n
  mul : Code n → Code n → Code n

def Tables.Valid {n : ℕ} (t : Tables n) : Prop :=
  (∀ a b c, t.add (t.add a b) c = t.add a (t.add b c)) ∧
  (∀ a, t.add t.zero a = a) ∧
  (∀ a, t.add (t.neg a) a = t.zero) ∧
  (∀ a b c, t.mul (t.mul a b) c = t.mul a (t.mul b c)) ∧
  (∀ a b, t.mul a b = t.mul b a) ∧
  (∀ a, t.mul t.one a = a) ∧
  (∀ a, a ≠ t.zero → t.mul a (t.inv a) = t.one) ∧
  (t.inv t.zero = t.zero) ∧
  (∀ a b c, t.mul a (t.add b c) = t.add (t.mul a b) (t.mul a c)) ∧
  t.zero ≠ t.one

instance {n : ℕ} (t : Tables n) : Decidable t.Valid := by
  unfold Tables.Valid
  infer_instance

abbrev Tables.field {n : ℕ} (t : Tables n) (h : t.Valid) : Field (Code n) :=
  letI : Zero (Code n) := ⟨t.zero⟩
  letI : One (Code n) := ⟨t.one⟩
  letI : Neg (Code n) := ⟨t.neg⟩
  letI : Inv (Code n) := ⟨t.inv⟩
  letI : Add (Code n) := ⟨t.add⟩
  letI : Mul (Code n) := ⟨t.mul⟩
  Field.ofMinimalAxioms _ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1 ⟨t.zero, t.one, h.2.2.2.2.2.2.2.2.2⟩

structure Extension (q n : ℕ) where
  tables : Tables n
  base : Code q → Code n

def Extension.Valid {q n : ℕ} (s : Tables q) (t : Extension q n) : Prop :=
  t.tables.Valid ∧
  t.base s.zero = t.tables.zero ∧ t.base s.one = t.tables.one ∧
  (∀ x y, t.base (s.add x y) = t.tables.add (t.base x) (t.base y)) ∧
  (∀ x y, t.base (s.mul x y) = t.tables.mul (t.base x) (t.base y))

instance {q n : ℕ} (s : Tables q) (t : Extension q n) : Decidable (t.Valid s) := by
  unfold Extension.Valid
  infer_instance

/-- The curve in the tested extension, with coefficients installed by the base map. -/
abbrev curve {q n : ℕ} (t : Extension q n) {s : Tables q} (h : t.Valid s)
    (a b : Code q) : WeierstrassCurve.Affine (Code n) :=
  letI := t.tables.field h.1
  (weierstrass (t.base a) (t.base b)).toAffine

/-- Enumerate all finite functions with values in the supplied finite list. -/
def functions {α : Type} (xs : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => xs.flatMap fun x => (functions xs n).map (Fin.cons x)

def codeFunctions {α : Type} (xs : List α) (n : ℕ) : List (Code n → α) :=
  (functions xs n).map fun f => f ∘ Code.index

def extensions (q n : ℕ) : List (Extension q n) := do
  let indices := codes n
  let z ← indices
  let o ← indices
  let neg ← codeFunctions indices n
  let inv ← codeFunctions indices n
  let ops := codeFunctions (codeFunctions indices n) n
  let add ← ops
  let mul ← ops
  let base ← codeFunctions indices q
  pure ⟨⟨z, o, neg, inv, add, mul⟩, base⟩

/-- Decode a candidate pair or the point at infinity. -/
def pointOfCode {q n : ℕ} {s : Tables q} (t : Extension q n) (h : t.Valid s)
    (a b : Code q) : letI := t.tables.field h.1
      Option (Code n × Code n) → Option (curve t h a b).Point :=
  letI := t.tables.field h.1
  let W := curve t h a b
  haveI (x y : Code n) : Decidable (W.Nonsingular x y) := by
    rw [WeierstrassCurve.Affine.nonsingular_iff, WeierstrassCurve.Affine.equation_iff]
    infer_instance
  fun
  | none => some 0
  | some (x, y) => if hxy : W.Nonsingular x y then some (.some x y hxy) else none

/-- Test multiplication using the full chord and tangent law on Weierstrass points. -/
def torsionList {q n : ℕ} {s : Tables q} (t : Extension q n) (h : t.Valid s)
    (a b : Code q) (ℓ : ℕ) : letI := t.tables.field h.1; List (curve t h a b).Point :=
  letI := t.tables.field h.1
  let W := curve t h a b
  let pairs := (codes n).product (codes n)
  (none :: pairs.map some).filterMap (pointOfCode t h a b)
    |>.filter fun P : W.Point => decide (ℓ • P = 0)

def Good {q n : ℕ} (s : Tables q) (a b : Code q) (ℓ : ℕ) (t : Extension q n) : Prop :=
  ∃ h : t.Valid s, (torsionList t h a b ℓ).length = ℓ ^ 2

instance {q n : ℕ} (s : Tables q) (a b : Code q) (ℓ : ℕ) (t : Extension q n) :
    Decidable (Good s a b ℓ t) :=
  if h : t.Valid s then
    decidable_of_iff _ (show (torsionList t h a b ℓ).length = ℓ ^ 2 ↔ Good s a b ℓ t from
      ⟨fun e => ⟨h, e⟩, fun ⟨_, e⟩ => e⟩)
  else isFalse fun ⟨ht, _⟩ => h ht

/-- One finite stage of the search, over all labeled extensions of size n. -/
def stage {q : ℕ} (s : Tables q) (a b : Code q) (ℓ n : ℕ) : Option (Extension q n) :=
  (extensions q n).find? fun t => decide (Good s a b ℓ t)

/-- Run the finite stages in order until the first success. -/
def search {q : ℕ} (s : Tables q) (a b : Code q) (ℓ : ℕ)
    (halt : ∃ n, (stage s a b ℓ n).isSome) :
    Σ n, {t : Extension q n // stage s a b ℓ n = some t} :=
  let n := Nat.find halt
  let hn := Nat.find_spec halt
  ⟨n, ⟨(stage s a b ℓ n).get hn, (Option.some_get hn).symm⟩⟩

/-- Compare a labeled base field with the original curve. -/
structure Labeling {k : Type u} [Field k] (E : Data k) (q : ℕ) where
  tables : Tables q
  valid : tables.Valid
  decode : letI := tables.field valid; Code q ≃+* k
  a : Code q
  b : Code q
  decode_a : decode a = E.A
  decode_b : decode b = E.B

/-- Any finite base field admits the finite labeling used by the search. -/
def LabelingExists : Prop :=
  ∀ {k : Type u} [Field k] [Finite k] (E : Data k), ∃ q, Nonempty (Labeling E q)

/-- A finite intermediate field contains the coordinates of every geometric torsion point. -/
def ContainsTorsion {k : Type u} [Field k] (E : Data k) (ℓ : ℕ)
    (L : IntermediateField k (AlgebraicClosure k)) : Prop :=
  ∀ P : torsion E ℓ, ∀ i : Fin 3, coordinates P.val i ∈ L

def CommonFiniteExtension : Prop :=
  ∀ {k : Type u} [Field k] [Finite k], 3 < ringChar k →
    ∀ (E : Data k) (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → ℓ ≠ ringChar k →
      ∃ L : IntermediateField k (AlgebraicClosure k), Finite L ∧ ContainsTorsion E ℓ L

/-- The normalized coordinates of a point in the table field. -/
def pointCoordinates {n : ℕ} [Field (Code n)] {W : WeierstrassCurve.Affine (Code n)}
    (P : W.Point) (i : Fin 3) : Code n :=
  match P with
  | .zero => (![0, 1, 0] : Fin 3 → Code n) i
  | .some x y _ => (![x, y, 1] : Fin 3 → Code n) i

/-- The field tables implement arithmetic in a monic irreducible polynomial quotient. -/
def QuotientPresentation : Prop :=
  ∀ {k : Type u} [Field k] {E : Data k} {q n : ℕ} (C : Labeling E q)
    (t : Extension q n) (h : t.Valid C.tables),
    letI := C.tables.field C.valid
    letI := t.tables.field h.1
    ∃ g : Polynomial k, g.Monic ∧ Irreducible g ∧
      ∃ e : AdjoinRoot g ≃+* Code n,
        ∀ x : k, e (AdjoinRoot.of g x) = t.base (C.decode.symm x)

/-- The tables compute arithmetic in an actual finite subextension of the algebraic closure.
The list represents precisely all geometric torsion, once each. -/
def Exact {k : Type u} [Field k] {E : Data k} {q n : ℕ} (C : Labeling E q)
    (ℓ : ℕ) (t : Extension q n) : Prop :=
  ∃ h : t.Valid C.tables,
    letI := t.tables.field h.1
    ∃ j : Code n →+* AlgebraicClosure k,
      (∀ x, j (t.base x) = algebraMap k (AlgebraicClosure k) (C.decode x)) ∧
      (torsionList t h C.a C.b ℓ).Nodup ∧
      ∀ Q : Point E (AlgebraicClosure k), Q ∈ torsion E ℓ ↔
        ∃ P ∈ torsionList t h C.a C.b ℓ,
          ∀ i : Fin 3, j (pointCoordinates P i) = coordinates Q i

def FiniteSearchTerminates : Prop :=
  ∀ {k : Type u} [Field k] [Finite k], 3 < ringChar k →
    ∀ (E : Data k) (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → ℓ ≠ ringChar k →
      ∀ {q : ℕ} (C : Labeling E q), ∃ n, (stage C.tables C.a C.b ℓ n).isSome

def SuccessfulStageExact : Prop :=
  ∀ {k : Type u} [Field k] [Finite k], 3 < ringChar k →
    ∀ (E : Data k) (ℓ : ℕ), ℓ.Prime → ℓ ≠ 2 → ℓ ≠ ringChar k →
      ∀ {q n : ℕ} (C : Labeling E q) (t : Extension q n),
        Good C.tables C.a C.b ℓ t → Exact C ℓ t

end Specs.JointGeometry.ShortWeierstrass.FiniteTest
