import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Milnor.Algebra
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-! The diagonal extension used in the construction of SE01. -/

namespace Specs.KTheoryFoundations.Milnor.Diagonal

open scoped BigOperators

universe u

variable (F : Type u) [Field F]

abbrev Center := group F 2
abbrev Tuple (n : ℕ) := Fin n → Fˣ

def pair (a b : Fˣ) : Center F :=
  symbol F (n := 2) (Fin.cons a (fun _ => b))

structure Extension (n : ℕ) where
  central : Center F
  diagonal : Tuple F n

variable {F} {m n : ℕ}

def correction (d e : Tuple F n) : Center F :=
  -∑ i, ∑ j, if j < i then pair F (d i) (e j) else 0

def identity : Extension F n := ⟨0, 1⟩

def product (x y : Extension F n) : Extension F n :=
  ⟨x.central + y.central + correction x.diagonal y.diagonal, x.diagonal * y.diagonal⟩

def inverse (x : Extension F n) : Extension F n :=
  ⟨-x.central - correction x.diagonal⁻¹ x.diagonal, x.diagonal⁻¹⟩

instance : One (Extension F n) := ⟨identity⟩
instance : Mul (Extension F n) := ⟨product⟩
instance : Inv (Extension F n) := ⟨inverse⟩

def center (z : Center F) : Extension F n := ⟨z, 1⟩

def project (x : Extension F n) : Tuple F n := x.diagonal

def coordinateTuple (i : Fin n) (a : Fˣ) : Tuple F n :=
  fun j => if j = i then a else 1

def coordinate (i : Fin n) (a : Fˣ) : Extension F n :=
  ⟨0, coordinateTuple i a⟩

def ordered (d : Tuple F n) : Extension F n :=
  (List.ofFn (fun i => coordinate i (d i))).foldr (· * ·) 1

def signUnit (π : Equiv.Perm (Fin n)) : Fˣ :=
  Units.map (Int.castRingHom F).toMonoidHom π.sign

def inversionCorrection (π : Equiv.Perm (Fin n)) (d : Tuple F n) : Center F :=
  -∑ i, ∑ j, if i < j ∧ π j < π i then pair F (d i) (d j) else 0

def act (π : Equiv.Perm (Fin n)) (x : Extension F n) : Extension F n :=
  ⟨x.central + (∑ i, pair F (signUnit π) (x.diagonal i)) +
      inversionCorrection π x.diagonal, x.diagonal ∘ π.symm⟩

def padTuple (d : Tuple F m) : Tuple F n :=
  fun i => if h : (i : ℕ) < m then d (i.castLT h) else 1

def pad (x : Extension F m) : Extension F n :=
  ⟨x.central, padTuple x.diagonal⟩

noncomputable def padPerm (h : m ≤ n) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  π.viaEmbedding (Fin.castLEEmb h)

def extensionType : Type (u + 1) :=
  ∀ (F : Type u) [Field F], ℕ → Type u

def extensionValue : extensionType.{u} := Extension

def pairType : Type (u + 1) :=
  ∀ (F : Type u) [Field F], Fˣ → Fˣ → Center F

def identityType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Extension F n

def productType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Extension F n → Extension F n → Extension F n

def inverseType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Extension F n → Extension F n

def signUnitType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Equiv.Perm (Fin n) → Fˣ

def padTupleType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {m n : ℕ}, Tuple F m → Tuple F n

def correctionType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Tuple F n → Tuple F n → Center F

def centerType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Center F → Extension F n

def projectType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Extension F n → Tuple F n

def coordinateType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Fin n → Fˣ → Extension F n

def orderedType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Tuple F n → Extension F n

def actType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {n : ℕ}, Equiv.Perm (Fin n) → Extension F n → Extension F n

def padType : Type (u + 1) :=
  ∀ {F : Type u} [Field F] {m n : ℕ}, Extension F m → Extension F n

def padPermType : Type :=
  ∀ {m n : ℕ}, m ≤ n → Equiv.Perm (Fin m) → Equiv.Perm (Fin n)

def groupLaws : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ),
    (∀ x : Extension F n, 1 * x = x) ∧
    (∀ x : Extension F n, x * 1 = x) ∧
    (∀ x y z : Extension F n, (x * y) * z = x * (y * z)) ∧
    (∀ x : Extension F n, x⁻¹ * x = 1)

def centralExtension : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ),
    Function.Injective (center (F := F) (n := n)) ∧
    Function.Surjective (project (F := F) (n := n)) ∧
    (∀ z w : Center F, center (n := n) (z + w) = center z * center w) ∧
    (∀ x y : Extension F n, project (x * y) = project x * project y) ∧
    (∀ (z : Center F) (x : Extension F n), center z * x = x * center z) ∧
    (∀ x : Extension F n, project x = 1 ↔ x ∈ Set.range center)

def coordinateLaws : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ),
    (∀ (i : Fin n) (a b : Fˣ), coordinate i (a * b) = coordinate i a * coordinate i b) ∧
    (∀ (i j : Fin n), i ≠ j → ∀ a b : Fˣ,
      coordinate i a * coordinate j b * (coordinate i a)⁻¹ * (coordinate j b)⁻¹ =
        center (-pair F a b))

def normalForm : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (x : Extension F n),
    ∃! p : Center F × Tuple F n, x = center p.1 * ordered p.2

def ordered_eq : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ) (d : Tuple F n), ordered d = ⟨0, d⟩

def permutationAction : Prop :=
  ∀ (F : Type u) [Field F] (n : ℕ),
    (∀ x : Extension F n, act 1 x = x) ∧
    (∀ (π ρ : Equiv.Perm (Fin n)) (x : Extension F n), act (π * ρ) x = act π (act ρ x)) ∧
    (∀ (π : Equiv.Perm (Fin n)) (x y : Extension F n), act π (x * y) = act π x * act π y) ∧
    (∀ (π : Equiv.Perm (Fin n)) (z : Center F), act π (center z : Extension F n) = center z) ∧
    (∀ (π : Equiv.Perm (Fin n)) (i : Fin n) (a : Fˣ),
      act π (coordinate i a) = center (pair F (signUnit π) a) * coordinate (π i) a)

def blockInclusions : Prop :=
  ∀ (F : Type u) [Field F],
    (∀ {m n : ℕ}, m ≤ n → Function.Injective (pad (F := F) (m := m) (n := n))) ∧
    (∀ {m n : ℕ}, m ≤ n → ∀ x y : Extension F m, (pad (x * y) : Extension F n) = pad x * pad y) ∧
    (∀ {m n : ℕ} (_ : m ≤ n) (z : Center F), pad (center (n := m) z) = center (n := n) z) ∧
    (∀ {m n : ℕ} (h : m ≤ n) (i : Fin m) (a : Fˣ),
      pad (coordinate i a) = coordinate (i.castLE h) a) ∧
    (∀ {m n : ℕ} (_ : m ≤ n) (x : Extension F m), project (pad (n := n) x) = padTuple (project x)) ∧
    (∀ {n : ℕ} (x : Extension F n), pad x = x) ∧
    (∀ {m n k : ℕ}, m ≤ n → n ≤ k → ∀ x : Extension F m,
      (pad (pad (n := n) x) : Extension F k) = pad x) ∧
    (∀ {m n : ℕ} (h : m ≤ n) (π : Equiv.Perm (Fin m)) (x : Extension F m),
      pad (act π x) = act (padPerm h π) (pad x))

end Specs.KTheoryFoundations.Milnor.Diagonal
