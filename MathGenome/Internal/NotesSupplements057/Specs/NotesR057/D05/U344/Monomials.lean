import MathGenome.Internal.Specs.D05.M15.WedgeSign.KernelRank

/-! R057-D05-344. Ideal basis for an arbitrary ordered basis. -/
namespace Specs.NotesR057.D05.U344
open Specs.D05.M15.WedgeSign.KernelRank

universe u v w

def ideal_monomial_basis : Prop :=
  ∀ {K : Type u} {V : Type v} {I : Type w} [Field K] [AddCommGroup V] [Module K V]
    [LinearOrder I] (b : Module.Basis I K V) (S : Set I),
    (∀ x : ExteriorAlgebra K V,
      x ∈ generatedIdeal (Submodule.span K (b '' S)) ↔
      x ∈ Submodule.span K (b.ExteriorAlgebra '' {t | ∃ i ∈ t, i ∈ S})) ∧
    LinearIndependent K (fun t : {t : Finset I // ∃ i ∈ t, i ∈ S} =>
      b.ExteriorAlgebra t.val)

end Specs.NotesR057.D05.U344
