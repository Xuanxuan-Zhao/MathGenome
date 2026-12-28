import Mathlib.FieldTheory.Minpoly.Field

open Polynomial

namespace Specs.JointFoundations.FND01

def aeval_transport : Prop :=
  ∀ {F F' E E' : Type*} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E'] (σ : F ≃+* F') (h : E ≃+* E')
    (_compat : ∀ a : F, h (algebraMap F E a) = algebraMap F' E' (σ a))
    (x : E) (p : F[X]),
    aeval (h x) (p.map σ.toRingHom) = h (aeval x p)

def isAlgebraic_transport_iff : Prop :=
  ∀ {F F' E E' : Type*} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E'] (σ : F ≃+* F') (h : E ≃+* E')
    (_compat : ∀ a : F, h (algebraMap F E a) = algebraMap F' E' (σ a))
    (x : E),
    IsAlgebraic F' (h x) ↔ IsAlgebraic F x

def minpoly_transport : Prop :=
  ∀ {F F' E E' : Type*} [Field F] [Field F'] [Field E] [Field E']
    [Algebra F E] [Algebra F' E'] (σ : F ≃+* F') (h : E ≃+* E')
    (_compat : ∀ a : F, h (algebraMap F E a) = algebraMap F' E' (σ a))
    (x : E) (_hx : IsAlgebraic F x),
    minpoly F' (h x) = (minpoly F x).map σ.toRingHom

end Specs.JointFoundations.FND01
