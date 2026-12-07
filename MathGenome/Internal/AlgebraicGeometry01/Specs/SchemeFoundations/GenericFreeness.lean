import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Localization.Away.Basic

namespace SchemeFoundations.Specs

universe u v w

/-- LOC04. A finite module over a finite-type algebra over a Noetherian domain
becomes free over the base after inverting one nonzero base element. -/
def genericFreeness : Prop :=
  ∀ (A : Type u) (B : Type v) (M : Type w)
    [CommRing A] [IsDomain A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B]
    [AddCommGroup M] [Module B M] [Module.Finite B M],
    letI : Module A M := Module.compHom M (algebraMap A B)
    ∃ a : A, a ≠ 0 ∧ Module.Free (Localization.Away a) (LocalizedModule (Submonoid.powers a) M)

end SchemeFoundations.Specs
