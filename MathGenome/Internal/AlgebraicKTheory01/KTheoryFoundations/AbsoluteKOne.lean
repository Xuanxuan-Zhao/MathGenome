import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.StableGeneralLinear
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.GroupTheory.Abelianization.Defs

/-! The first algebraic K-group of an associative unital ring. -/

noncomputable section

universe u v w

namespace KTheoryFoundations

/-- The abelianization of the stable general linear group. -/
abbrev KOne (R : Type u) [Ring R] : Type u := Abelianization (StableGL R)

namespace KOne

variable {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]

/-- The class of a stable invertible matrix. -/
def of : StableGL R →* KOne R := Abelianization.of

/-- The homomorphism on `K₁` induced by applying a unital ring map to matrix entries. -/
def map (f : R →+* S) : KOne R →* KOne S := Abelianization.map (StableGL.map f)

@[simp]
theorem map_of (f : R →+* S) (x : StableGL R) :
    map f (of x) = of (StableGL.map f x) :=
  Abelianization.map_of (StableGL.map f) x

theorem map_ofFinite (f : R →+* S) {n : ℕ} (A : FiniteGL R n) :
    map f (of (StableGL.ofFinite n A)) =
      of (StableGL.ofFinite n (FiniteGL.map f n A)) := by
  rw [map_of, StableGL.map_ofFinite]

@[simp]
theorem map_id (R : Type u) [Ring R] : map (RingHom.id R) = MonoidHom.id (KOne R) := by
  rw [map, StableGL.map_id, Abelianization.map_id]

@[simp]
theorem map_comp (f : R →+* S) (g : S →+* T) :
    map (g.comp f) = (map g).comp (map f) := by
  simp only [map, StableGL.map_comp, Abelianization.map_comp]

/-- The class of a stable invertible matrix written additively. -/
def addClass (x : StableGL R) : Additive (KOne R) := Additive.ofMul (of x)

/-- The induced map on `K₁` written as an additive homomorphism. -/
def mapAdditive (f : R →+* S) : Additive (KOne R) →+ Additive (KOne S) :=
  (map f).toAdditive

@[simp]
theorem addClass_mul (x y : StableGL R) : addClass (x * y) = addClass x + addClass y :=
  congrArg Additive.ofMul (map_mul of x y)

@[simp]
theorem mapAdditive_addClass (f : R →+* S) (x : StableGL R) :
    mapAdditive f (addClass x) = addClass (StableGL.map f x) :=
  congrArg Additive.ofMul (map_of f x)

end KOne

end KTheoryFoundations
