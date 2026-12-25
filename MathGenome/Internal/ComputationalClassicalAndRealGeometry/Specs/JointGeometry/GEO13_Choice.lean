import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin

namespace Specs.JointGeometry.GEO13_Choice

open GEO13_OMin

universe u v w i

/-- A definable family with nonempty fibers admits a definable section over its base. -/
def choiceStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
  ∀ (E : Expansion.{u,v,w} F), IsOMinimal E →
  ∀ {ι : Type i} {n : ℕ} {s : Set (ι → F)} {r : Set (ι ⊕ Fin n → F)},
    Definable E s → Definable E r →
    (∀ x ∈ s, ∃ y : Fin n → F, Sum.elim x y ∈ r) →
    ∃ f : s → Fin n → F, DefinableMap E f ∧ ∀ x, Sum.elim x.val (f x) ∈ r

end Specs.JointGeometry.GEO13_Choice
