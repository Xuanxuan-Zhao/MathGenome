import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_OMin

namespace Specs.JointGeometry.GEO13_Injection

open GEO13_OMin GEO13_RCF Set

universe u v w

/-- A definable injection between equal ambient dimensions preserves nonempty
interior of its domain, in the product order topology. -/
def injectionInteriorStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n : ℕ} {s : Set (Fin n → F)} {f : s → Fin n → F},
      Definable E s → DefinableMap E f → Function.Injective f →
      letI := coordinateTopology F n
      (interior s).Nonempty → (interior (range f)).Nonempty

/-- No definable injection takes a full coordinate power into a smaller one. -/
def noInjectionLowerDimensionStatement : Prop :=
  ∀ {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
    (E : Expansion.{u,v,w} F), IsOMinimal E →
    ∀ {n r : ℕ}, r < n →
      ∀ f : ↥(univ : Set (Fin n → F)) → Fin r → F,
        DefinableMap E f → ¬ Function.Injective f

end Specs.JointGeometry.GEO13_Injection
