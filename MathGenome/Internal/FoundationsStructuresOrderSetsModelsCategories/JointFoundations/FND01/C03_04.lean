import Mathlib.SetTheory.Cardinal.SchroederBernstein

universe u v

/-- FND01-C03-04. Injections in both directions yield a bijection. -/
theorem JointFoundations.FND01.schroederBernstein
    {A : Type u} {B : Type v} {f : A → B} {g : B → A}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    ∃ h : A → B, Function.Bijective h :=
  Function.Embedding.schroeder_bernstein hf hg
