import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.GroupModuleSignatures
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Homomorphisms
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Data.Fin.Tuple.Basic

universe s r u v

namespace UniversalAlgebra

/-- Multiplication, inverse, and unit, with the symbols lifted to the chosen universe. -/
def groupSignature : Signature.{s} where
  Symbol := ULift.{s} GroupSymbol
  arity
    | ⟨.mul⟩ => 2
    | ⟨.inv⟩ => 1
    | ⟨.one⟩ => 0

/-- The group signature interpreted using the operations of `G`. -/
def groupAlgebra (G : Type u) [Group G] : Algebra groupSignature.{s} G where
  op
    | ⟨.mul⟩, a => a (0 : Fin 2) * a (1 : Fin 2)
    | ⟨.inv⟩, a => (a (0 : Fin 1))⁻¹
    | ⟨.one⟩, _ => 1

/-- The fixed signature of left modules over `R`. -/
def moduleSignature (R : Type r) : Signature.{r} where
  Symbol := ModuleSymbol R
  arity
    | .add => 2
    | .neg => 1
    | .zero => 0
    | .smul _ => 1

/-- The left-module signature interpreted using addition, negation, zero and left scalar action. -/
def moduleAlgebra (R : Type r) [Ring R] (M : Type u) [AddCommGroup M] [Module R M] :
    Algebra (moduleSignature R) M where
  op
    | .add, a => a (0 : Fin 2) + a (1 : Fin 2)
    | .neg, a => -(a (0 : Fin 1))
    | .zero, _ => 0
    | .smul c, a => c • a (0 : Fin 1)

/-- The maps preserving the basic group operations are exactly the group homomorphisms. -/
theorem group_hom_iff {G : Type u} {H : Type v} [Group G] [Group H] (f : G → H) :
    (∃ g : Hom (groupAlgebra.{s, u} G) (groupAlgebra.{s, v} H), g.toFun = f) ↔
    (∃ g : G →* H, ⇑g = f) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨{ toFun := g
             map_mul' := fun x y => g.map_op ⟨.mul⟩ (Fin.cons x (Fin.cons y Fin.elim0))
             map_one' := g.map_op ⟨.one⟩ Fin.elim0 }, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨g, ?_⟩, rfl⟩
    rintro ⟨op⟩ a
    cases op with
    | mul => exact g.map_mul (a (0 : Fin 2)) (a (1 : Fin 2))
    | inv => exact g.map_inv (a (0 : Fin 1))
    | one => exact g.map_one

/-- Under `Multiplicative`, preservation of the group operations is equivalent to preserving addition and zero. -/
theorem additive_group_hom_iff {A : Type u} {B : Type v} [AddGroup A] [AddGroup B]
    (f : A → B) :
    (∃ g : Hom (groupAlgebra.{s, u} (Multiplicative A))
        (groupAlgebra.{s, v} (Multiplicative B)),
      g.toFun = fun a => Multiplicative.ofAdd (f a.toAdd)) ↔
    (∃ g : A →+ B, ⇑g = f) := by
  rw [group_hom_iff]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨AddMonoidHom.toMultiplicative.symm g, ?_⟩
    exact funext fun a => congrArg Multiplicative.toAdd (congrFun hg (Multiplicative.ofAdd a))
  · rintro ⟨g, rfl⟩
    exact ⟨AddMonoidHom.toMultiplicative g, rfl⟩

/-- The maps preserving every left-module operation are exactly the `R`-linear maps. -/
theorem module_hom_iff {R : Type r} [Ring R] {M : Type u} {N : Type v}
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M → N) :
    (∃ g : Hom (moduleAlgebra R M) (moduleAlgebra R N), g.toFun = f) ↔
    (∃ g : M →ₗ[R] N, ⇑g = f) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨{ toFun := g
             map_add' := fun x y => g.map_op .add (Fin.cons x (Fin.cons y Fin.elim0))
             map_smul' := fun c x => g.map_op (.smul c) (Fin.cons x Fin.elim0) }, rfl⟩
  · rintro ⟨g, rfl⟩
    refine ⟨⟨g, ?_⟩, rfl⟩
    intro op a
    cases op with
    | add => exact g.map_add (a (0 : Fin 2)) (a (1 : Fin 2))
    | neg => exact g.map_neg (a (0 : Fin 1))
    | zero => exact g.map_zero
    | smul c => exact g.map_smul c (a (0 : Fin 1))

end UniversalAlgebra
