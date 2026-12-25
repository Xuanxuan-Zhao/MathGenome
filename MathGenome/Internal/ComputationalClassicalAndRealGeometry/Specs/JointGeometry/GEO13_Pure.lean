import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Syntax
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin

namespace Specs.JointGeometry.GEO13_Pure

open _root_.JointGeometry.OrderedRing
open GEO13_OMin

universe u
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

/-- Definability allows parameters from the field, as does semialgebraicity. -/
def DefinableIffSemialgebraic : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n : ℕ} (S : Set (Fin n → F)),
    Definable (pureExpansion F) S ↔ IsSemialgebraic S

/-- The equivalence on maps uses their graphs on the given domain. -/
def DefinableMapIffSemialgebraicMap : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {n m : ℕ} {S : Set (Fin n → F)} (f : S → Fin m → F),
    DefinableMap (pureExpansion F) f ↔ IsSemialgebraicMap f

/-- A definable family has one semialgebraic description in the parameter
and fiber coordinates together. -/
def DefinableFamilyIffSemialgebraic : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    {k n : ℕ} (S : (Fin k → F) → Set (Fin n → F)),
    Definable (pureExpansion F) {z : (Fin k ⊕ Fin n) → F | z ∘ Sum.inr ∈ S (z ∘ Sum.inl)} ↔
      ∃ φ : Formula F (k + n), φ.IsQF ∧
        ∀ a x, x ∈ S a ↔ φ.realize (RingHom.id F) (Fin.append a x)

/-- The pure ordered field is o-minimal even over a non-Archimedean field. -/
def PureIsOMinimal : Prop :=
  ∀ (F : Type u) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F],
    IsOMinimal (pureExpansion F)

end Specs.JointGeometry.GEO13_Pure
