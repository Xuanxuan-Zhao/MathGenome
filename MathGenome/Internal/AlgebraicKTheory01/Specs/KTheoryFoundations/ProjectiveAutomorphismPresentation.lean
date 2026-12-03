import Mathlib.GroupTheory.FreeAbelianGroup
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveAutomorphismClass

/-! The presentation of `K₁` by finite projective modules with automorphisms (B08). -/

noncomputable section

universe u v w

namespace KTheoryFoundations.Specs.ProjectiveAutomorphismPresentation

open MulOpposite
open AbsoluteKOne (KOne addClass)
open ProjectiveAutomorphismClass (automorphismClass)
open StableLinear (FiniteGL columnEquiv ofFinite)
open scoped QuotientGroup

variable {R : Type u} [Ring R]

/-- A finite projective right module equipped with an automorphism. -/
def Pair (R : Type u) [Ring R] :=
  Σ P : FiniteProjective.{u,v} R, P.obj ≃ₗ[Rᵐᵒᵖ] P.obj

/-- An isomorphism of pairs is a right-linear equivalence intertwining the automorphisms. -/
def Isomorphic (x y : Pair.{u,v} R) : Prop :=
  ∃ e : x.1.obj ≃ₗ[Rᵐᵒᵖ] y.1.obj, x.2.trans e = e.trans y.2

def pairSetoid (R : Type u) [Ring R] : Setoid (Pair.{u,v} R) where
  r := Isomorphic
  iseqv := by
    constructor
    · intro x
      exact ⟨LinearEquiv.refl Rᵐᵒᵖ x.1.obj, by ext1 z; rfl⟩
    · intro x y h
      obtain ⟨e, he⟩ := h
      refine ⟨e.symm, ?_⟩
      ext1 z
      apply e.injective
      simpa using (LinearEquiv.congr_fun he (e.symm z)).symm
    · intro x y z hxy hyz
      obtain ⟨e, he⟩ := hxy
      obtain ⟨f, hf⟩ := hyz
      refine ⟨e.trans f, ?_⟩
      ext1 p
      change f (e (x.2 p)) = z.2 (f (e p))
      rw [show e (x.2 p) = y.2 (e p) from LinearEquiv.congr_fun he p]
      exact LinearEquiv.congr_fun hf (e p)

/-- The type of isomorphism classes of pairs. -/
abbrev IsoClass (R : Type u) [Ring R] := Quotient (pairSetoid.{u,v} R)

def rawGenerator (P : FiniteProjective.{u,v} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    FreeAbelianGroup (IsoClass.{u,v} R) :=
  FreeAbelianGroup.of (Quotient.mk (pairSetoid R) ⟨P, a⟩)

/-- The relators are precisely those for composition and direct sum. -/
def relators (R : Type u) [Ring R] : Set (FreeAbelianGroup (IsoClass.{u,v} R)) :=
  {z | (∃ (P : FiniteProjective.{u,v} R) (a b : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj),
      z = rawGenerator P (a * b) - (rawGenerator P a + rawGenerator P b)) ∨
    (∃ (P Q : FiniteProjective.{u,v} R)
        (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) (b : Q.obj ≃ₗ[Rᵐᵒᵖ] Q.obj),
      z = rawGenerator (directSum P Q) (a.prodCongr b) -
        (rawGenerator P a + rawGenerator Q b))}

/-- The free abelian group on isomorphism classes of pairs modulo the relators. -/
abbrev Presentation (R : Type u) [Ring R] :=
  FreeAbelianGroup (IsoClass.{u,v} R) ⧸ AddSubgroup.closure (relators R)

def generator (P : FiniteProjective.{u,v} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) :
    Presentation.{u,v} R :=
  QuotientAddGroup.mk' (AddSubgroup.closure (relators R)) (rawGenerator P a)

/-- Put a finite projective module in a larger carrier universe. -/
abbrev liftProjective (P : FiniteProjective.{u,v} R) : FiniteProjective.{u,max v w} R :=
  letI : Module.Finite Rᵐᵒᵖ P.obj := P.property.1
  letI : Module.Projective Rᵐᵒᵖ P.obj := P.property.2
  ⟨ModuleCat.of Rᵐᵒᵖ (ULift.{w} P.obj), inferInstance, inferInstance⟩

/-- The pair given by a finite invertible matrix acting on standard columns. -/
def finiteGenerator (n : ℕ) (g : FiniteGL R n) : Presentation.{u,max u v} R :=
  let P := freeColumns R n
  let e : (ULift.{v} P.obj) ≃ₗ[Rᵐᵒᵖ] P.obj := ULift.moduleEquiv
  generator (liftProjective.{u,u,v} P) (e.trans ((columnEquiv R n g).trans e.symm))

section Types

set_option linter.checkUnivs false

abbrev PairType := ∀ (R : Type u) [Ring R], Type (max u (v + 1))
abbrev IsoClassType := ∀ (R : Type u) [Ring R], Type (max u (v + 1))
abbrev PresentationType := ∀ (R : Type u) [Ring R], Type (max u (v + 1))
abbrev GeneratorType := ∀ {R : Type u} [Ring R] (P : FiniteProjective.{u,v} R),
  (P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) → Presentation.{u,v} R
abbrev FiniteGeneratorType := ∀ {R : Type u} [Ring R] (n : ℕ),
  FiniteGL R n → Presentation.{u,max u v} R

end Types

section Relations

variable {G : Type w} [AddCommGroup G]
variable (f : ∀ (P : FiniteProjective.{u,v} R), (P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) → G)

/-- Invariance under isomorphism of pairs. -/
def RespectsIso : Prop :=
  ∀ (P Q : FiniteProjective.{u,v} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj)
    (b : Q.obj ≃ₗ[Rᵐᵒᵖ] Q.obj) (e : P.obj ≃ₗ[Rᵐᵒᵖ] Q.obj),
    a.trans e = e.trans b → f P a = f Q b

/-- The relation for composition of automorphisms. -/
def RespectsComposition : Prop :=
  ∀ (P : FiniteProjective.{u,v} R) (a b : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj),
    f P (a * b) = f P a + f P b

/-- The relation for direct sum of automorphisms. -/
def RespectsDirectSum : Prop :=
  ∀ (P Q : FiniteProjective.{u,v} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj)
    (b : Q.obj ≃ₗ[Rᵐᵒᵖ] Q.obj),
    f (directSum P Q) (a.prodCongr b) = f P a + f Q b

end Relations

def GeneratorIso : Prop := ∀ (R : Type u) [Ring R], RespectsIso (generator.{u,v} (R := R))

def GeneratorComposition : Prop :=
  ∀ (R : Type u) [Ring R], RespectsComposition (generator.{u,v} (R := R))

def GeneratorDirectSum : Prop :=
  ∀ (R : Type u) [Ring R], RespectsDirectSum (generator.{u,v} (R := R))

/-- The relations give the universal property of the presented group. -/
def LiftExistsUnique : Prop :=
  ∀ {R : Type u} [Ring R] {G : Type w} [AddCommGroup G]
    (f : ∀ (P : FiniteProjective.{u,v} R), (P.obj ≃ₗ[Rᵐᵒᵖ] P.obj) → G),
    RespectsIso f → RespectsComposition f → RespectsDirectSum f →
    ∃! F : Presentation.{u,v} R →+ G, ∀ P a, F (generator P a) = f P a

/-- The canonical comparison with stable `K₁`, with both maps fixed on generators. -/
def PresentationEquivalence : Prop :=
  ∀ (R : Type u) [Ring R],
    ∃ e : Presentation.{u,max u v} R ≃+ Additive (KOne R),
      (∀ (P : FiniteProjective.{u,max u v} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj),
        letI : Module.Finite Rᵐᵒᵖ P.obj := P.property.1
        letI : Module.Projective Rᵐᵒᵖ P.obj := P.property.2
        e (generator P a) = automorphismClass a) ∧
      ∀ (n : ℕ) (g : FiniteGL R n), e.symm (addClass (ofFinite n g)) = finiteGenerator n g

end KTheoryFoundations.Specs.ProjectiveAutomorphismPresentation
