import MathGenome.Internal.Specs.D05.M15.WedgeSign.KernelRank

/-! R057-D05-344. Exterior kernels over arbitrary fields and in every degree. -/
namespace Specs.NotesR057.D05.U344
open Specs.D05.M15.WedgeSign.KernelRank

universe u v w

def quotient_map_kernel : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (U : Submodule K V),
    TwoSidedIdeal.ker (ExteriorAlgebra.map U.mkQ).toRingHom = generatedIdeal U

def map_kernel : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] (f : V →ₗ[K] W),
    TwoSidedIdeal.ker (ExteriorAlgebra.map f).toRingHom = generatedIdeal (LinearMap.ker f)

def mem_power_kernel_iff : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W) (p : ℕ) (x : ⋀[K]^p V),
    x ∈ LinearMap.ker (exteriorPower.map p f) ↔
      (x : ExteriorAlgebra K V) ∈ generatedIdeal (LinearMap.ker f)

end Specs.NotesR057.D05.U344
