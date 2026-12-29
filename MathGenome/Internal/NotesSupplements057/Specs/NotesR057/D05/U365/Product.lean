import MathGenome.Internal.Specs.D05.M15.ExteriorPairing.AlternatingForms

/-! R057-D05-365. Division-free identities in arbitrary dimension. -/
namespace Specs.NotesR057.D05.U365.Product
open Specs.D05.M15.ExteriorPairing.AlternatingForms
universe u v

def elementary_alternatization : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (p : ℕ) (f : Fin p → Module.Dual K V),
    toForm p (exteriorPower.ιMulti K p f) = (covectorTensorForm p f).alternatization

def tensorForm_alternatization : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (p q : ℕ) (B : Form K V p) (C : Form K V q),
    (tensorForm B C).alternatization.domDomCongr finSumFinEquiv =
      ((p.factorial * q.factorial : ℕ) : K) • shuffleProduct B C

def multiplication_elementary : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (p q : ℕ) (f : Fin p → Module.Dual K V) (g : Fin q → Module.Dual K V),
    toForm (p+q) (wedge (exteriorPower.ιMulti K p f) (exteriorPower.ιMulti K q g)) =
      shuffleProduct (toForm p (exteriorPower.ιMulti K p f))
        (toForm q (exteriorPower.ιMulti K q g))

def multiplication : Prop :=
  ∀ {K : Type u} {V : Type v} [Field K] [AddCommGroup V] [Module K V]
    (p q : ℕ) (a : ⋀[K]^p (Module.Dual K V)) (b : ⋀[K]^q (Module.Dual K V)),
    toForm (p+q) (wedge a b) = shuffleProduct (toForm p a) (toForm q b)

end Specs.NotesR057.D05.U365.Product
