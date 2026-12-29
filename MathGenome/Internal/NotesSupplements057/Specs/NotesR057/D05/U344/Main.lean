import MathGenome.Internal.D05.M15.WedgeSign.KernelRank

/-! R057-D05-344. Exterior maps in arbitrary dimension. -/
namespace Specs.NotesR057.D05.U344
open Specs.D05.M15.WedgeSign.KernelRank
universe u v w i

def exteriorMapTheorem : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W),
    (ExteriorAlgebra.map f).range = (ExteriorAlgebra.map (LinearMap.range f).subtype).range ∧
    Function.Injective (ExteriorAlgebra.map (LinearMap.range f).subtype) ∧
    (∀ p : ℕ, LinearMap.range (exteriorPower.map p f) =
        LinearMap.range (exteriorPower.map p (LinearMap.range f).subtype) ∧
      Function.Injective (exteriorPower.map p (LinearMap.range f).subtype)) ∧
    TwoSidedIdeal.ker (ExteriorAlgebra.map f).toRingHom = generatedIdeal (LinearMap.ker f) ∧
    (∀ (p : ℕ) (x : ⋀[K]^p V), x ∈ LinearMap.ker (exteriorPower.map p f) ↔
      (x : ExteriorAlgebra K V) ∈ generatedIdeal (LinearMap.ker f)) ∧
    (∀ {I : Type i} [LinearOrder I] (b : Module.Basis I K V) (S : Set I),
      LinearMap.ker f = Submodule.span K (b '' S) →
      (∀ x : ExteriorAlgebra K V, x ∈ TwoSidedIdeal.ker (ExteriorAlgebra.map f).toRingHom ↔
        x ∈ Submodule.span K (b.ExteriorAlgebra '' {t | ∃ j ∈ t, j ∈ S})) ∧
      LinearIndependent K (fun t : {t : Finset I // ∃ j ∈ t, j ∈ S} =>
        b.ExteriorAlgebra t.val)) ∧
    (∀ [FiniteDimensional K (LinearMap.range f)] (p : ℕ),
      let r := Module.finrank K (LinearMap.range f)
      FiniteDimensional K (LinearMap.range (exteriorPower.map p f)) ∧
      Module.finrank K (LinearMap.range (exteriorPower.map p f)) = r.choose p ∧
      (r < p → exteriorPower.map p f = 0)) ∧
    (exteriorPower.zeroEquiv K W).comp (exteriorPower.map 0 f) = exteriorPower.zeroEquiv K V ∧
    ExteriorAlgebra.map f 1 = 1 ∧
    FiniteDimensional K (LinearMap.range (exteriorPower.map 0 f)) ∧
    Module.finrank K (LinearMap.range (exteriorPower.map 0 f)) = 1

def gradedExteriorQuotient : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V] (U : Submodule K V),
    let e : ExteriorQuotient U ≃ₐ[K] ExteriorAlgebra K (V ⧸ U) :=
      _root_.D05.M15.WedgeSign.KernelRank.quotientEquiv U
    TwoSidedIdeal.ker (ExteriorAlgebra.map U.mkQ).toRingHom = generatedIdeal U ∧
    (∀ a, e (quotientProjection U a) = ExteriorAlgebra.map U.mkQ a) ∧
    (∀ x, e (quotientProjection U (ExteriorAlgebra.ι K x)) = ExteriorAlgebra.ι K (U.mkQ x)) ∧
    ∀ p : ℕ, ((⋀[K]^p V).map (quotientProjection U).toLinearMap).map e.toLinearMap =
      ⋀[K]^p (V ⧸ U)

end Specs.NotesR057.D05.U344
