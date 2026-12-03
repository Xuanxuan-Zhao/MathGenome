import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.FiniteProjective
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Morita.Matrix

/-! The corner equivalence for finite nonempty square matrices on a ring. -/

noncomputable section

universe u v

namespace KTheoryFoundations.Specs.MatrixCorner

open CategoryTheory MulOpposite Matrix

abbrev MatrixRing (R : Type u) (n : ℕ) := Matrix (Fin n) (Fin n) R

/-- The matrix unit (e_{11}), using zero-based indices. -/
abbrev e (R : Type u) [Ring R] (n : ℕ) [NeZero n] : MatrixRing R n :=
  single 0 0 1

theorem e_idempotent (R : Type u) [Ring R] (n : ℕ) [NeZero n] :
    IsIdempotentElem (e R n) := by
  change single (0 : Fin n) 0 (1 : R) * single 0 0 1 = single 0 0 1
  simp

/-- Transpose with opposite coefficients transports the left-matrix corner to the right. -/
def equivalence (R : Type u) [Ring R] (n : ℕ) [NeZero n] :
    RightModuleCat.{u,v} (MatrixRing R n) ≌ RightModuleCat.{u,v} R :=
  (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (RingEquiv.mopMatrix : MatrixRing Rᵐᵒᵖ n ≃+* (MatrixRing R n)ᵐᵒᵖ)).trans
    (ModuleCat.matrixEquivalence Rᵐᵒᵖ (0 : Fin n)).symm

/-- The inclusion of the image of the corner idempotent into the original module. -/
def cornerVal {R : Type u} [Ring R] {n : ℕ} [NeZero n]
    {P : RightModuleCat.{u,v} (MatrixRing R n)} (x : (equivalence R n).functor.obj P) : P :=
  Subtype.val x

set_option linter.checkUnivs false in
abbrev EquivalenceType :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n],
    RightModuleCat.{u,v} (MatrixRing R n) ≌ RightModuleCat.{u,v} R

set_option linter.checkUnivs false in
abbrev CornerValType :=
  ∀ {R : Type u} [Ring R] {n : ℕ} [NeZero n]
    {P : RightModuleCat.{u,v} (MatrixRing R n)}, (equivalence R n).functor.obj P → P

/-- Identify the ring (eSe), with unit (e), by the elementary-matrix embedding. -/
def CornerRingIdentification : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n],
    ∃ b : R ≃+* (e_idempotent R n).Corner,
      ∀ r : R, (b r).val = single 0 0 r

/-- The inclusion exhibits the corner as the image (Pe) and is additive. -/
def CornerImage : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n]
    (P : RightModuleCat.{u,v} (MatrixRing R n)),
    Function.Injective (cornerVal (P := P)) ∧
    Set.range (cornerVal (P := P)) = Set.range (fun p : P => op (e R n) • p) ∧
    (∀ x y : (equivalence R n).functor.obj P, cornerVal (x + y) = cornerVal x + cornerVal y)

/-- The right action on (Pe) is multiplication by the corresponding element of (eSe). -/
def CornerAction : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n]
    (P : RightModuleCat.{u,v} (MatrixRing R n))
    (r : R) (x : (equivalence R n).functor.obj P),
    cornerVal (op r • x) = op (single (0 : Fin n) (0 : Fin n) r) • cornerVal x

/-- The corner functor sends a module map to its restriction to the corner. -/
def CornerMap : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n]
    {P Q : RightModuleCat.{u,v} (MatrixRing R n)} (f : P ⟶ Q)
    (x : (equivalence R n).functor.obj P),
    cornerVal ((equivalence R n).functor.map f x) = f (cornerVal x)

def CornerAdditive : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n],
    Functor.Additive (equivalence.{u,v} R n).functor

/-- The regular module goes to free columns by taking the first column. -/
def RegularImage : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n],
    let S := MatrixRing R n
    let P := ModuleCat.of Sᵐᵒᵖ S
    ∃ b : (equivalence R n).functor.obj P ≅ (freeColumns R n).obj,
      ∀ (x : (equivalence R n).functor.obj P) (i : Fin n),
        b.hom x i = cornerVal x i 0

end KTheoryFoundations.Specs.MatrixCorner
