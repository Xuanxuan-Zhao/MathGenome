import Mathlib.Algebra.Field.ZMod
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! The characteristic-`p` example in LOC02. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial
open scoped TensorProduct

namespace Specs.SchemeFoundations.InseparableNonreducedFiber

/-- The variable of this rational function field is the parameter `t`. -/
abbrev BaseField (p : ℕ) := RatFunc (ZMod p)

/-- The polynomial variable here is `u`, distinct from `t`. -/
noncomputable def definingPolynomial (p : ℕ) [Fact p.Prime] : (BaseField p)[X] :=
  X ^ p - C RatFunc.X

/-- The polynomial quotient `k[u]/(u^p - t)`. -/
abbrev Extension (p : ℕ) [Fact p.Prime] := AdjoinRoot (definingPolynomial p)

noncomputable abbrev source (p : ℕ) [Fact p.Prime] :=
  Spec (CommRingCat.of (Extension p))

noncomputable abbrev structureMap (p : ℕ) [Fact p.Prime] :
    source p ⟶ Spec (CommRingCat.of (BaseField p)) :=
  Spec.algebraMap (BaseField p) (Extension p)

noncomputable abbrev scalarMap (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [Algebra (BaseField p) L] :=
  Spec.algebraMap (BaseField p) L

noncomputable abbrev fiber (p : ℕ) [Fact p.Prime] (L : Type) [Field L]
    [Algebra (BaseField p) L] :=
  pullback (structureMap p) (scalarMap p L)

noncomputable abbrev splitPolynomial {L : Type} [Field L] (p : ℕ) (a : L) : L[X] :=
  (X - C a) ^ p

/-- The polynomial quotient after a scalar extension in which `t` has a `p`th root. -/
abbrev SplitAlgebra {L : Type} [Field L] (p : ℕ) (a : L) :=
  AdjoinRoot (splitPolynomial p a)

noncomputable abbrev shiftedRoot {L : Type} [Field L] (p : ℕ) (a : L) : SplitAlgebra p a :=
  AdjoinRoot.mk (splitPolynomial p a) (X - C a)

/-- The image of the shifted root in the stalk via the affine presentation. -/
noncomputable def shiftedRootGerm {L : Type} [Field L] {p : ℕ} {a : L} {Y : Scheme.{0}}
    (i : Y ≅ Spec (CommRingCat.of (SplitAlgebra p a))) (x : Y) : Y.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (CommRingCat.of (SplitAlgebra p a))).inv ≫ i.hom.appTop ≫
    Y.presheaf.germ ⊤ x trivial) (shiftedRoot p a)

def extensionType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], ∃ h : Irreducible (definingPolynomial p),
    letI : Fact (Irreducible (definingPolynomial p)) := ⟨h⟩
    IsField (Extension p) ∧ Module.Finite (BaseField p) (Extension p) ∧
      Module.finrank (BaseField p) (Extension p) = p ∧
      IsPurelyInseparable (BaseField p) (Extension p) ∧
      IsFinite (structureMap p) ∧ AlgebraicGeometry.IsIntegral (source p)

/-- The quotient identification, its nonzero nilpotent, and the geometric properties
of the actual pullback. The scheme isomorphism respects the projection to `Spec L`. -/
def SplitFiber (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (BaseField p) L]
    (a : L) : Prop :=
  (∃ e : L ⊗[BaseField p] Extension p ≃ₐ[L] SplitAlgebra p a,
    e (1 ⊗ₜ[BaseField p] AdjoinRoot.root (definingPolynomial p)) =
      AdjoinRoot.root (splitPolynomial p a)) ∧
  shiftedRoot p a ≠ 0 ∧ shiftedRoot p a ^ p = 0 ∧
  (∃ i : fiber p L ≅ Spec (CommRingCat.of (SplitAlgebra p a)),
    (i.hom ≫ Spec.algebraMap L (SplitAlgebra p a) = pullback.snd _ _) ∧
    ∀ x : fiber p L, shiftedRootGerm i x ≠ 0 ∧ shiftedRootGerm i x ^ p = 0) ∧
  Nonempty (fiber p L) ∧ Subsingleton (fiber p L) ∧
  ¬ AlgebraicGeometry.IsReduced (fiber p L)

def splitFiberType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (L : Type) [Field L] [Algebra (BaseField p) L] (a : L),
    a ^ p = algebraMap (BaseField p) L RatFunc.X → SplitFiber p L a

def geometricFiberType : Prop :=
  ∀ (p : ℕ) [Fact p.Prime],
    ∃ a : AlgebraicClosure (BaseField p),
      a ^ p = algebraMap (BaseField p) (AlgebraicClosure (BaseField p)) RatFunc.X ∧
      SplitFiber p (AlgebraicClosure (BaseField p)) a

end Specs.SchemeFoundations.InseparableNonreducedFiber
