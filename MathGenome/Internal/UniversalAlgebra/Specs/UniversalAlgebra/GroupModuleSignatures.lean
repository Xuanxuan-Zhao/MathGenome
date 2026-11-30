import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Homomorphisms
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Basic

universe s r u v

namespace UniversalAlgebra

/-- The three operation symbols of the group signature. -/
inductive GroupSymbol
  | mul
  | inv
  | one
  deriving DecidableEq

instance : Fintype GroupSymbol where
  elems := {GroupSymbol.mul, GroupSymbol.inv, GroupSymbol.one}
  complete := by
    intro op
    cases op <;> simp

/-- The addition, negation, zero, and left scalar operation symbols over `R`. -/
inductive ModuleSymbol (R : Type r)
  | add
  | neg
  | zero
  | smul (scalar : R)

namespace GroupModuleSignatureSpec

def GroupSignatureType := Signature.{s}

def groupSignatureValue : GroupSignatureType.{s} where
  Symbol := ULift.{s} GroupSymbol
  arity
    | ⟨.mul⟩ => 2
    | ⟨.inv⟩ => 1
    | ⟨.one⟩ => 0

set_option linter.checkUnivs false in
def GroupAlgebraType :=
  (G : Type u) → [Group G] → Algebra groupSignatureValue.{s} G

def groupAlgebraValue : GroupAlgebraType.{u, s} := fun G _ =>
  { op := fun
      | ⟨.mul⟩, a => a (0 : Fin 2) * a (1 : Fin 2)
      | ⟨.inv⟩, a => (a (0 : Fin 1))⁻¹
      | ⟨.one⟩, _ => (1 : G) }

def ModuleSignatureType := Type r → Signature.{r}

def moduleSignatureValue : ModuleSignatureType.{r} := fun R =>
  { Symbol := ModuleSymbol R
    arity := fun
      | .add => 2
      | .neg => 1
      | .zero => 0
      | .smul _ => 1 }

set_option linter.checkUnivs false in
def ModuleAlgebraType :=
  (R : Type r) → [Ring R] → (M : Type u) → [AddCommGroup M] → [Module R M] →
    Algebra (moduleSignatureValue R) M

def moduleAlgebraValue : ModuleAlgebraType.{r, u} := fun _ _ M _ _ =>
  { op := fun
      | .add, a => a (0 : Fin 2) + a (1 : Fin 2)
      | .neg, a => -(a (0 : Fin 1))
      | .zero, _ => (0 : M)
      | .smul c, a => c • a (0 : Fin 1) }

def GroupHomomorphisms : Prop :=
  ∀ {G : Type u} {H : Type v} [Group G] [Group H] (f : G → H),
    (∃ g : Hom (groupAlgebraValue.{u, s} G) (groupAlgebraValue.{v, s} H), g.toFun = f) ↔
    (∃ g : G →* H, ⇑g = f)

def AdditiveGroupHomomorphisms : Prop :=
  ∀ {A : Type u} {B : Type v} [AddGroup A] [AddGroup B] (f : A → B),
    (∃ g : Hom (groupAlgebraValue.{u, s} (Multiplicative A))
        (groupAlgebraValue.{v, s} (Multiplicative B)),
      g.toFun = fun a => Multiplicative.ofAdd (f a.toAdd)) ↔
    (∃ g : A →+ B, ⇑g = f)

def ModuleHomomorphisms : Prop :=
  ∀ {R : Type r} [Ring R] {M : Type u} {N : Type v} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M → N),
    (∃ g : Hom (moduleAlgebraValue R M) (moduleAlgebraValue R N), g.toFun = f) ↔
    (∃ g : M →ₗ[R] N, ⇑g = f)

end GroupModuleSignatureSpec
end UniversalAlgebra
