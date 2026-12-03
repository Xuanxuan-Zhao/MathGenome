import MathGenome.GroupTheorySupplement.Topics.ALG02GroupTheory.Extensions
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Unique
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteProjective

/-! The finite stages, maps, and stable classes of the general linear group in B01. -/

noncomputable section

universe u v w

namespace KTheoryFoundations.Specs

open MulOpposite
open scoped Matrix

namespace StableLinear

open ALG02GroupTheory.Extensions in
abbrev FiniteGL (R : Type u) [Ring R] (n : ℕ) := StableSteinberg.FiniteGL R n

open ALG02GroupTheory.Extensions in
abbrev StableGL (R : Type u) [Ring R] := StableSteinberg.StableGL R

open ALG02GroupTheory.Extensions in
abbrev blockGL {R : Type u} [Ring R] {n m : ℕ} (h : n ≤ m) :
    FiniteGL R n →* FiniteGL R m := StableSteinberg.blockGL h

open ALG02GroupTheory.Extensions in
abbrev ofFinite {R : Type u} [Ring R] (n : ℕ) : FiniteGL R n →* StableGL R :=
  StableSteinberg.ofFinite n

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- Apply a unital ring homomorphism to each entry of a finite invertible matrix. -/
def finiteMap (f : R →+* S) (n : ℕ) : FiniteGL R n →* FiniteGL S n :=
  Units.map f.mapMatrix.toMonoidHom

/-- The unit of the matrix ring acts as the corresponding right-linear equivalence. -/
def columnEquiv (R : Type u) [Ring R] (n : ℕ) :
    FiniteGL R n ≃* ((freeColumns R n).obj ≃ₗ[Rᵐᵒᵖ] (freeColumns R n).obj) :=
  (Units.mapEquiv (matrixToEnd R n).toMulEquiv).trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv Rᵐᵒᵖ (Fin n → R))

/-- The diagonal matrix with the supplied unit in the first coordinate and ones elsewhere. -/
def unitDiagonal {n : ℕ} (h : 1 ≤ n) : Rˣ →* FiniteGL R n :=
  (blockGL h).comp (Units.map
    (Matrix.uniqueRingEquiv (m := Fin 1) (A := R)).symm.toMonoidHom)

/-- The stable image of a unit of the ring. -/
def ofUnit (R : Type u) [Ring R] : Rˣ →* StableGL R :=
  (ofFinite 1).comp (unitDiagonal le_rfl)

/-- Descend a compatible family of homomorphisms on the finite stages to the direct limit. -/
def lift {G : Type v} [Monoid G] (f : ∀ n, FiniteGL R n →* G)
    (compat : ∀ {n m} (h : n ≤ m) (A : FiniteGL R n), f m (blockGL h A) = f n A) :
    StableGL R →* G :=
  let hcompat : ∀ n m (h : n ≤ m) (A : FiniteGL R n), f n A = f m (blockGL h A) :=
    fun _ _ h A => (compat h A).symm
  { toFun := DirectLimit.lift (fun _ _ h => blockGL h) (fun n => f n) hcompat
    map_one' := DirectLimit.lift_one f hcompat
    map_mul' := DirectLimit.lift_mul f hcompat }

theorem finiteMap_blockGL (f : R →+* S) {n m : ℕ} (h : n ≤ m)
    (A : FiniteGL R n) :
    finiteMap f m (blockGL h A) = blockGL h (finiteMap f n A) := by
  apply Units.ext
  ext i j
  change f ((blockGL h A).val i j) = (blockGL h (finiteMap f n A)).val i j
  simp only [ALG02GroupTheory.Extensions.StableSteinberg.blockGL_apply]
  split_ifs <;> simp [finiteMap, Matrix.one_apply]

/-- Apply a ring homomorphism to the entries of any finite-stage representative. -/
def map (f : R →+* S) : StableGL R →* StableGL S :=
  lift (fun n => (ofFinite n).comp (finiteMap f n)) (by
    intro n m h A
    change ofFinite m (finiteMap f m (blockGL h A)) = ofFinite n (finiteMap f n A)
    rw [finiteMap_blockGL, ALG02GroupTheory.Extensions.StableSteinberg.ofFinite_blockGL])

section DefinitionTypes

-- These polymorphic function types have sorts involving both universe parameters.
set_option linter.checkUnivs false

abbrev FiniteGLType := ∀ (R : Type u) [Ring R], ℕ → Type u
abbrev StableGLType := ∀ (R : Type u) [Ring R], Type u
abbrev BlockGLType := ∀ {R : Type u} [Ring R] {n m : ℕ},
  n ≤ m → (FiniteGL R n →* FiniteGL R m)
abbrev OfFiniteType := ∀ {R : Type u} [Ring R] (n : ℕ), FiniteGL R n →* StableGL R
abbrev FiniteMapType := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S],
  (R →+* S) → ∀ n, FiniteGL R n →* FiniteGL S n
abbrev ColumnEquivType := ∀ (R : Type u) [Ring R] (n : ℕ),
  FiniteGL R n ≃* ((freeColumns R n).obj ≃ₗ[Rᵐᵒᵖ] (freeColumns R n).obj)
abbrev UnitDiagonalType := ∀ {R : Type u} [Ring R] {n : ℕ},
  1 ≤ n → (Rˣ →* FiniteGL R n)
abbrev OfUnitType := ∀ (R : Type u) [Ring R], Rˣ →* StableGL R
abbrev LiftType := ∀ {R : Type u} [Ring R] {G : Type v} [Monoid G]
  (f : ∀ n, FiniteGL R n →* G),
  (∀ {n m} (h : n ≤ m) (A : FiniteGL R n), f m (blockGL h A) = f n A) →
  (StableGL R →* G)
abbrev MapType := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S],
  (R →+* S) → (StableGL R →* StableGL S)

end DefinitionTypes

def BlockGLApply : Prop := ∀ {R : Type u} [Ring R] {n m : ℕ}
    (h : n ≤ m) (A : FiniteGL R n) (i j : Fin m),
  (blockGL h A).val i j =
    if hi : (i : ℕ) < n then
      if hj : (j : ℕ) < n then A.val ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else if (j : ℕ) < n then 0 else (1 : Matrix (Fin m) (Fin m) R) i j

def BlockGLInjective : Prop := ∀ {R : Type u} [Ring R] {n m : ℕ} (h : n ≤ m),
  Function.Injective (blockGL (R := R) h)

def OfFiniteInjective : Prop := ∀ {R : Type u} [Ring R] (n : ℕ),
  Function.Injective (ofFinite (R := R) n)

def OfFiniteBlockGL : Prop := ∀ {R : Type u} [Ring R] {n m : ℕ}
    (h : n ≤ m) (A : FiniteGL R n), ofFinite m (blockGL h A) = ofFinite n A

def ExistsOfFinite : Prop := ∀ {R : Type u} [Ring R] (x : StableGL R),
  ∃ (n : ℕ) (A : FiniteGL R n), x = ofFinite n A

def OfFiniteEqIff : Prop := ∀ {R : Type u} [Ring R] {n m : ℕ}
    (A : FiniteGL R n) (B : FiniteGL R m),
  ofFinite n A = ofFinite m B ↔ ∃ (k : ℕ) (hn : n ≤ k) (hm : m ≤ k), blockGL hn A = blockGL hm B

def OfFiniteMul : Prop := ∀ {R : Type u} [Ring R] {n m k : ℕ}
    (hn : n ≤ k) (hm : m ≤ k) (A : FiniteGL R n) (B : FiniteGL R m),
  ofFinite n A * ofFinite m B = ofFinite k (blockGL hn A * blockGL hm B)

def ColumnEquivApply : Prop := ∀ (R : Type u) [Ring R] (n : ℕ)
    (A : FiniteGL R n) (x : Fin n → R), columnEquiv R n A x = A.val *ᵥ x

def UnitDiagonalVal : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (h : 1 ≤ n) (a : Rˣ),
  (unitDiagonal h a).val = Matrix.diagonal (fun i : Fin n => if (i : ℕ) = 0 then a.val else 1)

def OfFiniteUnitDiagonal : Prop := ∀ {R : Type u} [Ring R] {n : ℕ} (h : 1 ≤ n) (a : Rˣ),
  ofFinite n (unitDiagonal h a) = ofUnit R a

def LiftOfFinite : Prop := ∀ {R : Type u} [Ring R] {G : Type v} [Monoid G]
    (f : ∀ n, FiniteGL R n →* G)
    (compat : ∀ {n m} (h : n ≤ m) (A : FiniteGL R n), f m (blockGL h A) = f n A)
    (n : ℕ) (A : FiniteGL R n), lift f compat (ofFinite n A) = f n A

def HomExt : Prop := ∀ {R : Type u} [Ring R] {G : Type v} [Monoid G]
    {f g : StableGL R →* G},
  (∀ n (A : FiniteGL R n), f (ofFinite n A) = g (ofFinite n A)) → f = g

def FiniteMapApply : Prop := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S)
    {n : ℕ} (A : FiniteGL R n) (i j : Fin n), (finiteMap f n A).val i j = f (A.val i j)

def FiniteMapBlockGL : Prop := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S)
    {n m : ℕ} (h : n ≤ m) (A : FiniteGL R n),
  finiteMap f m (blockGL h A) = blockGL h (finiteMap f n A)

def MapOfFinite : Prop := ∀ {R : Type u} {S : Type v} [Ring R] [Ring S] (f : R →+* S)
    {n : ℕ} (A : FiniteGL R n), map f (ofFinite n A) = ofFinite n (finiteMap f n A)

def MapId : Prop := ∀ (R : Type u) [Ring R], map (RingHom.id R) = MonoidHom.id (StableGL R)

def MapComp : Prop := ∀ {R : Type u} {S : Type v} {T : Type w} [Ring R] [Ring S] [Ring T]
    (f : R →+* S) (g : S →+* T), map (g.comp f) = (map g).comp (map f)

end StableLinear

end KTheoryFoundations.Specs
