import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

namespace Specs.SchemeFoundations.MovingProjectionTangentMinor

universe u v

attribute [local instance] RingHom.ker_isPrime

/-- A polynomial condition on the projection matrix gives a nonzero denominator
at the rational point and generators of its localized maximal ideal. -/
def tangentAvoidancePolynomialType : Prop :=
  ∀ {k : Type u} {B : Type v} [Field k] [CommRing B] [Algebra k B]
    (f : B →ₐ[k] k) {n q : ℕ} (a : Fin q → B)
    (_ : Algebra.adjoin k (Set.range a) = ⊤) (j : Fin q) (_ : a j = 1)
    [IsRegularLocalRing (Localization.AtPrime (RingHom.ker f.toRingHom))]
    (_ : ringKrullDim (Localization.AtPrime (RingHom.ker f.toRingHom)) = (n : WithBot ℕ∞)),
    let R := Localization.AtPrime (RingHom.ker f.toRingHom)
    ∃ p : MvPolynomial (Fin (n + 1) × Fin q) k, p ≠ 0 ∧
      ∀ M : Fin (n + 1) → Fin q → k, MvPolynomial.eval (fun ij => M ij.1 ij.2) p ≠ 0 →
        let G (r : Fin (n + 1)) := ∑ l, M r l • a l
        let value (r : Fin (n + 1)) := f (G r)
        value 0 ≠ 0 ∧
          Ideal.span (Set.range fun r : Fin n => algebraMap B R
            (algebraMap k B (value 0) * G r.succ - algebraMap k B (value r.succ) * G 0)) =
            IsLocalRing.maximalIdeal R

end Specs.SchemeFoundations.MovingProjectionTangentMinor
