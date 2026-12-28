import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.HenselUnique
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fundamental
import Mathlib.FieldTheory.PrimitiveElement

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField
universe u v w

variable {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K]
  {A : ValuationSubring E} {B : ValuationSubring K}

/-- The restricted valuation and the generator in the ambient residue field. -/
def UnramifiedGenerator (h : IsValuedEmbedding A B (algebraMap E K)) (x : B) : Prop :=
  let M := E⟮(x : K)⟯
  let C := B.comap M.val.toRingHom
  letI := (residueMap h).toAlgebra
  let a := IsLocalRing.residue B x
  FiniteDimensional E M ∧
  Module.finrank E M = (minpoly (Residue A) a).natDegree ∧
  ∃ i : IsValuedEmbedding A C (algebraMap E M),
    ramificationIndex i = 1 ∧ residueDegree i = Module.finrank E M ∧
    ∃ j : IsValuedEmbedding C B M.val.toRingHom,
      Set.range (residueMap j) = (↑((Residue A)⟮a⟯) : Set (Residue B))

namespace Laws

def lift_minimal_residue : Prop :=
  ∀ {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K]
    {A : ValuationSubring E} {B : ValuationSubring K}
    (h : IsValuedEmbedding A B (algebraMap E K)) (a : Residue B),
    letI := (residueMap h).toAlgebra
    Henselian B → IsSeparable (Residue A) a →
    ∃ p : A[X], p.Monic ∧ p.map (IsLocalRing.residue A) = minpoly (Residue A) a ∧
      ∃ x : B, IsLocalRing.residue B x = a ∧ (p.map (integralMap h)).eval x = 0 ∧
        UnramifiedGenerator h x

def minimal_lift_degree : Prop :=
  ∀ {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K]
    {A : ValuationSubring E} {B : ValuationSubring K}
    (h : IsValuedEmbedding A B (algebraMap E K)) (x : B) (p : A[X]),
    letI := (residueMap h).toAlgebra
    p.Monic → p.map (IsLocalRing.residue A) = minpoly (Residue A) (IsLocalRing.residue B x) →
    (p.map (integralMap h)).eval x = 0 → UnramifiedGenerator h x

/-- E can be any larger Henselian base containing the coefficients.
The polynomial need no longer reduce to an irreducible polynomial. -/
def simple_lift_base_change : Prop :=
  ∀ {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K]
    {A : ValuationSubring E} {B : ValuationSubring K}
    (h : IsValuedEmbedding A B (algebraMap E K)) (x : B) (p : A[X]),
    letI := (residueMap h).toAlgebra
    let a := IsLocalRing.residue B x
    Henselian A → p.Monic → (p.map (integralMap h)).eval x = 0 →
    (derivative ((p.map (integralMap h)).map (IsLocalRing.residue B))).eval a ≠ 0 →
    UnramifiedGenerator h x ∧
      ∃ q : A[X], q.Monic ∧ q.map (IsLocalRing.residue A) = minpoly (Residue A) a ∧
        ∃ y : B, IsLocalRing.residue B y = a ∧ (q.map (integralMap h)).eval y = 0 ∧
          E⟮(x : K)⟯ = E⟮(y : K)⟯

def realize_unramified : Prop :=
  ∀ {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K] [IsAlgClosure E K]
    {A : ValuationSubring E} {B : ValuationSubring K}
    (h : IsValuedEmbedding A B (algebraMap E K))
    (R : Type w) [Field R] [Algebra (Residue A) R] [FiniteDimensional (Residue A) R]
    [Algebra.IsSeparable (Residue A) R],
    letI := (residueMap h).toAlgebra
    ∃ f : R →ₐ[Residue A] Residue B, ∃ x : B, UnramifiedGenerator h x ∧
      (Residue A)⟮IsLocalRing.residue B x⟯ = f.fieldRange

def extend_residue_embedding : Prop :=
  ∀ {E : Type u} [Field E] {K : Type v} [Field K] [Algebra E K]
    {L : Type w} [Field L] {A : ValuationSubring E} {B : ValuationSubring K}
    {C : ValuationSubring L} (h : IsValuedEmbedding A B (algebraMap E K))
    (f : E →+* L) (_ : IsValuedEmbedding A C f)
    (r : Residue B →+* Residue C) (g : Gamma B →+ Gamma C),
    letI := (residueMap h).toAlgebra
    Henselian B → Henselian C → StrictMono g →
    (∀ z, WithTop.map g (value B (algebraMap E K z)) = value C (f z)) →
    (∀ z, r (residue B (algebraMap E K z)) = residue C (f z)) →
    ∀ a : Residue B, Transcendental (Residue A) a ∨ IsSeparable (Residue A) a →
    ∃ x : B, IsLocalRing.residue B x = a ∧
      ∃ F : E⟮(x : K)⟯ →+* L, (∀ z : E, F (algebraMap E _ z) = f z) ∧
        (∀ z, WithTop.map g (value B z.val) = value C (F z)) ∧
        (∀ z, r (residue B z.val) = residue C (F z)) ∧
        IsValuedEmbedding (B.comap (E⟮(x : K)⟯).val.toRingHom) C F ∧
        ∀ b c, IsAngularComponent B b → IsAngularComponent C c →
          (∀ z, r (b (algebraMap E K z)) = c (f z)) → ∀ z, r (b z.val) = c (F z)

end Laws
end JointFoundations.FND03.Valued
