import MathGenome.Internal.D05.M15.ExteriorPairing.AlternatingForms

/-! R057-D05-365. First-slot insertion for exterior covectors in any dimension. -/
namespace Specs.NotesR057.D05.U365
universe u v

def insertion : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (p : ℕ) (v : V) (a : ⋀[K]^(p+1) (Module.Dual K V)),
    let b := _root_.D05.M15.ExteriorPairing.AlternatingForms.contraction p v a
    (b : ExteriorAlgebra K (Module.Dual K V)) =
      Specs.D05.M15.InteriorProduct.interior (Module.Dual.eval K V v) a ∧
    Specs.D05.M15.ExteriorPairing.AlternatingForms.toForm p b =
      (Specs.D05.M15.ExteriorPairing.AlternatingForms.toForm (p+1) a).curryLeft v

def insertion_degree_zero : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] (c : K) (v : V),
    Specs.D05.M15.InteriorProduct.interior (Module.Dual.eval K V v)
      (((exteriorPower.zeroEquiv K (Module.Dual K V)).symm c) :
        ExteriorAlgebra K (Module.Dual K V)) = 0

end Specs.NotesR057.D05.U365
