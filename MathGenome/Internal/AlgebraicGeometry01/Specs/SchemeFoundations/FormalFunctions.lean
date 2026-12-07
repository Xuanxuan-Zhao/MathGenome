import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CohomologyAdicFiltration
import Mathlib.RingTheory.AdicCompletion.Algebra

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Specs.SchemeFoundations.FormalFunctions

open CoherentModules (IsCoherent)
open CohomologyAdicFiltration (quotient quotientπ quotientTransition)
open DerivedSchemeSections (baseCohomologyValue)

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A) (I : Ideal A)

abbrev H (j : ℕ) := baseCohomologyValue f ⊤ j

/-- Compatible families in the cohomologies of the quotient sheaves, with
the scalar action inherited from the product of cohomology modules. -/
def cohomologyLimit (F : X.Modules) (j : ℕ) :
    Submodule A (∀ m : ℕ, (H f j).obj (quotient f I F m)) where
  carrier := {z | ∀ (m l : ℕ) (h : m ≤ l),
    ((H f j).map (quotientTransition f I F h)).hom (z l) = z m}
  zero_mem' := by intro m l h; exact map_zero _
  add_mem' := by
    intro x y hx hy m l h
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (hx m l h) (hy m l h))
  smul_mem' := by
    intro a x hx m l h
    exact (LinearMap.map_smul _ _ _).trans (congrArg (a • ·) (hx m l h))

/-- Formal functions, with the isomorphism characterized at each level
by applying cohomology to the quotient map on any representative. -/
def formalFunctionsType : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] (I : Ideal A) (F : X.Modules),
    IsCoherent F → ∀ j : ℕ,
    ∃ e : AdicCompletion I ((H f j).obj F) ≃ₗ[A] cohomologyLimit f I F j,
      ∀ (z : AdicCompletion I ((H f j).obj F)) (m : ℕ) (x : (H f j).obj F),
        AdicCompletion.eval I _ m z = Submodule.mkQ (I ^ m • ⊤) x →
        (e z).1 m = ((H f j).map (quotientπ f I F m)).hom x

/-- The closed thickening defined by the extended ideal power on X. -/
abbrev thickening (m : ℕ) : Scheme.{u} :=
  pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ m))))

abbrev thickeningι (m : ℕ) : thickening f I m ⟶ X := pullback.fst _ _

def thickeningTransition {m l : ℕ} (h : m ≤ l) :
    thickening f I m ⟶ thickening f I l :=
  pullback.lift (thickeningι f I m)
    (pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := I) h)))) (by
    rw [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      Ideal.Quotient.factor_comp_mk]
    exact pullback.condition)

@[reassoc]
theorem thickeningTransition_ι {m l : ℕ} (h : m ≤ l) :
    thickeningTransition f I h ≫ thickeningι f I l = thickeningι f I m :=
  pullback.lift_fst _ _ _

/-- The natural base-ring map into global functions. -/
abbrev globalBaseMap : A ⟶ Γ(X, ⊤) := ReesCohomologyFiniteness.baseSection f ⊤

/-- Compatible families of global functions on the closed thickenings.
These are the sections of the quotients of the structure sheaf. -/
def structureLimit : Subring (∀ m : ℕ, Γ(thickening f I m, ⊤)) where
  carrier := {z | ∀ (m l : ℕ) (h : m ≤ l),
    (thickeningTransition f I h).appTop (z l) = z m}
  zero_mem' := by intro m l h; exact map_zero (thickeningTransition f I h).appTop.hom
  one_mem' := by intro m l h; exact map_one (thickeningTransition f I h).appTop.hom
  add_mem' := by
    intro x y hx hy m l h
    exact (map_add (thickeningTransition f I h).appTop.hom _ _).trans
      (congrArg₂ (· + ·) (hx m l h) (hy m l h))
  neg_mem' := by
    intro x hx m l h
    exact (map_neg (thickeningTransition f I h).appTop.hom _).trans (congrArg Neg.neg (hx m l h))
  mul_mem' := by
    intro x y hx hy m l h
    exact (map_mul (thickeningTransition f I h).appTop.hom _ _).trans
      (congrArg₂ (· * ·) (hx m l h) (hy m l h))

/-- Degree zero for the structure sheaf, using the actual quotient ring
maps on structure sheaves to characterize the comparison. -/
def formalFunctionsRingType : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (f : X ⟶ Spec A) [IsProper f] (I : Ideal A),
    let J := I.map (globalBaseMap f).hom
    ∃ e : AdicCompletion J Γ(X, ⊤) ≃+* structureLimit f I,
      ∀ (z : AdicCompletion J Γ(X, ⊤)) (m : ℕ) (x : Γ(X, ⊤)),
        AdicCompletion.evalₐ J m z = Ideal.Quotient.mk (J ^ m) x →
        (e z).1 m = (thickeningι f I m).appTop x

end Specs.SchemeFoundations.FormalFunctions
