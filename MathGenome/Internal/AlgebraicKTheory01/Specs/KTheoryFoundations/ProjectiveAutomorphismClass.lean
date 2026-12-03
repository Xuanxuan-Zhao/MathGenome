import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveSummands
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.AbsoluteKOne

/-! The class of a finite projective right-module automorphism in additive `K₁` (B04). -/

noncomputable section

universe u v w x

namespace KTheoryFoundations.Specs.ProjectiveAutomorphismClass

open MulOpposite
open StableLinear (columnEquiv ofFinite)
open AbsoluteKOne (KOne addClass)

variable {R : Type u} [Ring R]

/-- Apply the inverse of the column action and then take the stable abelianization class. -/
def ofFreeCoordinates {n : ℕ} (a : (Fin n → R) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) :
    Additive (KOne R) :=
  addClass (ofFinite n ((columnEquiv R n).symm a))

/-- The class obtained from the matrix of `a ⊕ 1` in the chosen free coordinates. -/
def ofComplement {P : Type v} {Q : Type w}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
    {n : ℕ} (a : P ≃ₗ[Rᵐᵒᵖ] P) (e : (P × Q) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)) :
    Additive (KOne R) :=
  ofFreeCoordinates (e.symm.trans ((a.prodCongr (LinearEquiv.refl Rᵐᵒᵖ Q)).trans e))

/-- Choose a value represented by a finite projective complement and free coordinates. -/
def automorphismClass {P : Type v} [AddCommGroup P] [Module Rᵐᵒᵖ P]
    [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P] (a : P ≃ₗ[Rᵐᵒᵖ] P) :
    Additive (KOne R) :=
  Classical.epsilon fun k =>
    ∃ (n : ℕ) (Q : FiniteProjective.{u,u} R)
      (e : (P × Q.obj) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)), k = ofComplement a e

set_option linter.checkUnivs false in
abbrev AutomorphismClassType :=
  ∀ {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module Rᵐᵒᵖ P]
    [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P],
    (P ≃ₗ[Rᵐᵒᵖ] P) → Additive (KOne R)

/-- Every complement and every choice of finite free coordinates computes the same class. -/
def ClassEqOfComplement : Prop :=
  ∀ {R : Type u} [Ring R] {P : Type v} {Q : Type w}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    [AddCommGroup Q] [Module Rᵐᵒᵖ Q]
    {n : ℕ} (a : P ≃ₗ[Rᵐᵒᵖ] P) (e : (P × Q) ≃ₗ[Rᵐᵒᵖ] (Fin n → R)),
    automorphismClass a = ofComplement a e

/-- Right-module isomorphisms intertwining automorphisms preserve the class. -/
def ClassEqOfIntertwining : Prop :=
  ∀ {R : Type u} [Ring R] {P : Type v} {P' : Type w}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    [AddCommGroup P'] [Module Rᵐᵒᵖ P'] [Module.Finite Rᵐᵒᵖ P'] [Module.Projective Rᵐᵒᵖ P']
    (a : P ≃ₗ[Rᵐᵒᵖ] P) (a' : P' ≃ₗ[Rᵐᵒᵖ] P') (f : P ≃ₗ[Rᵐᵒᵖ] P'),
    a.trans f = f.trans a' → automorphismClass a = automorphismClass a'

/-- Composition of automorphisms goes to addition, with `a * b = a ∘ b`. -/
def ClassMul : Prop :=
  ∀ {R : Type u} [Ring R] {P : Type v}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    (a b : P ≃ₗ[Rᵐᵒᵖ] P),
    automorphismClass (a * b) = automorphismClass a + automorphismClass b

/-- A direct sum of automorphisms goes to the sum of their classes. -/
def ClassProdCongr : Prop :=
  ∀ {R : Type u} [Ring R] {P : Type v} {P' : Type w}
    [AddCommGroup P] [Module Rᵐᵒᵖ P] [Module.Finite Rᵐᵒᵖ P] [Module.Projective Rᵐᵒᵖ P]
    [AddCommGroup P'] [Module Rᵐᵒᵖ P'] [Module.Finite Rᵐᵒᵖ P'] [Module.Projective Rᵐᵒᵖ P']
    (a : P ≃ₗ[Rᵐᵒᵖ] P) (a' : P' ≃ₗ[Rᵐᵒᵖ] P'),
    automorphismClass (a.prodCongr a') = automorphismClass a + automorphismClass a'

end KTheoryFoundations.Specs.ProjectiveAutomorphismClass
