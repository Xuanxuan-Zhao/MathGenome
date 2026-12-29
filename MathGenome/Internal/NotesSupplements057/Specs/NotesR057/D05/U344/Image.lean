import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-! R057-D05-344. Images and subspace inclusions in arbitrary dimension. -/
namespace Specs.NotesR057.D05.U344
universe u v w

def exteriorImage : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W),
    (ExteriorAlgebra.map f).range = (ExteriorAlgebra.map (LinearMap.range f).subtype).range

def powerImage : Prop :=
  ∀ {K : Type u} {V : Type v} {W : Type w} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) (p : ℕ),
    LinearMap.range (exteriorPower.map p f) =
      LinearMap.range (exteriorPower.map p (LinearMap.range f).subtype)

def exteriorSubtype_injective : Prop :=
  ∀ {K : Type u} {W : Type w} [Field K] [AddCommGroup W] [Module K W] (S : Submodule K W),
    Function.Injective (ExteriorAlgebra.map S.subtype)

def powerSubtype_injective : Prop :=
  ∀ {K : Type u} {W : Type w} [Field K] [AddCommGroup W] [Module K W] (S : Submodule K W)
    (p : ℕ), Function.Injective (exteriorPower.map p S.subtype)

end Specs.NotesR057.D05.U344
