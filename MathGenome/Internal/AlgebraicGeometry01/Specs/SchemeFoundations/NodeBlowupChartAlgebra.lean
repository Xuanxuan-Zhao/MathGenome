import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupOfIdeal
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.RingHom.Etale

open Specs.SchemeFoundations.BlowupOfIdeal (chartAlgebra)

universe u

namespace Specs.SchemeFoundations.NodeBlowupChartAlgebra

noncomputable section

/-- The element represented by the fraction with numerator `b` and denominator `a`
in the actual affine Rees chart. -/
def chartFraction {R : Type u} [CommRing R] (J : Ideal R) (a : R) (b : J) :
    chartAlgebra J a :=
  ⟨IsLocalization.mk' (Localization.Away a) b.val ⟨a, Submonoid.mem_powers a⟩,
    Algebra.subset_adjoin ⟨b, rfl⟩⟩

/-- The exceptional quotient of each actual chart is the affine line, with its
given direction coordinate and ground-field structure. -/
def exceptionalChartQuotientType : Prop :=
  ∀ {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (x : Fin 2 → R) (J : Ideal R) (hJ : J = Ideal.span (Set.range x))
    (q : R →ₐ[k] k) (_hq : RingHom.ker q.toRingHom = J)
    (_he : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) (i : Fin 2),
    let B := chartAlgebra J (x i)
    let a := algebraMap R B (x i)
    let t := chartFraction J (x i) ⟨x (1 - i), hJ.symm ▸ Ideal.subset_span ⟨1 - i, rfl⟩⟩
    let N : Ideal B := Ideal.span {a}
    ∃ e : B ⧸ N ≃+* Polynomial k,
      e (Ideal.Quotient.mk N t) = Polynomial.X ∧
      ∀ c : k, e (Ideal.Quotient.mk N (algebraMap R B (algebraMap k R c))) = Polynomial.C c

/-- The actual chart is smooth over the ground field, and differentiation in
the ratio coordinate extends to a derivation of its coordinate ring. -/
def chartDirectionType : Prop :=
  ∀ {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (x : Fin 2 → R) (J : Ideal R) (hJ : J = Ideal.span (Set.range x))
    (_he : (MvPolynomial.aeval (R := k) x).toRingHom.Etale) (i : Fin 2),
    let B := chartAlgebra J (x i)
    let a := algebraMap R B (x i)
    let t := chartFraction J (x i) ⟨x (1 - i), hJ.symm ▸ Ideal.subset_span ⟨1 - i, rfl⟩⟩
    Algebra.Smooth k B ∧ ∃ D : Derivation k B B, D a = 0 ∧ D t = 1

end

end Specs.SchemeFoundations.NodeBlowupChartAlgebra
