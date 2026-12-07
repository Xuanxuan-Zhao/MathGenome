import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ChowCycleGroups

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.CartierFlatModuleCycleSpecs

open ChowCycleSpecs

/-- The source of a finite-type morphism to a Noetherian scheme is Noetherian. -/
theorem noetherianSource {X Y : Scheme.{u}} (f : X ⟶ Y) [IsNoetherian Y]
    [LocallyOfFiniteType f] [QuasiCompact f] : IsNoetherian X := by
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  constructor

/-- Flat pullback of a coherent module's dimension cycle retains the generic
scheme lengths of the inverse images of its support components. -/
def FlatModuleCycle : Prop :=
  ∀ {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (f : X ⟶ Y) [Flat f] [LocallyOfFiniteType f] [QuasiCompact f]
    (e : ℕ) (he : PureRelativeDimension f e),
    letI := noetherianSource p
    letI := noetherianSource f
    ∀ (F : Y.Modules) (r : ℤ), IsCoherent F →
      topologicalKrullDim (moduleSupport F) ≤ dimBound r →
      moduleCycle (r + (e : ℤ)) ((Scheme.Modules.pullback f).obj F) =
        flatPull f r e he (moduleCycle r F)

end SchemeFoundations.CartierFlatModuleCycleSpecs
