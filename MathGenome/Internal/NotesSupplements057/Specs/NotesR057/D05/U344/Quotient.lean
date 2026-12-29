import MathGenome.Internal.D05.M15.WedgeSign.KernelRank

/-! R057-D05-344. The canonical exterior quotient in arbitrary dimension. -/
open Specs.D05.M15.WedgeSign.KernelRank
open D05.M15.WedgeSign.KernelRank

namespace Specs.NotesR057.D05.U344
universe u v

def quotientEquiv_projection : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (a : ExteriorAlgebra K V),
    quotientEquiv U (quotientProjection U a) = ExteriorAlgebra.map U.mkQ a

def quotientEquiv_generator : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (x : V),
    quotientEquiv U (quotientProjection U (ExteriorAlgebra.ι K x)) =
      ExteriorAlgebra.ι K (U.mkQ x)

def quotientEquiv_degree : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V) (p : ℕ),
    ((⋀[K]^p V).map (quotientProjection U).toLinearMap).map
      (quotientEquiv U).toLinearMap = ⋀[K]^p (V ⧸ U)

end Specs.NotesR057.D05.U344
