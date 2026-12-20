import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.Clifford

open scoped BigOperators

namespace Geo0702.CliffordContractionSpec

universe u

/-- Pointwise curvature contraction in an orthonormal frame, with
(R_{ijab} = \langle R(e_i,e_j)e_a,e_b\rangle). -/
def cliffordContraction : Prop :=
  ∀ {n : ℕ}, 2 ≤ n →
  ∀ {S : Type u} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [FiniteDimensional ℂ S]
    (C : CliffordSpec.CliffordModule n S)
    (e : OrthonormalBasis (Fin n) ℝ (CliffordSpec.V n))
    (R : Fin n → Fin n → Fin n → Fin n → ℝ),
    (∀ i j a b, R j i a b = -R i j a b) →
    (∀ i j a b, R i j b a = -R i j a b) →
    (∀ i j a b, R a b i j = R i j a b) →
    (∀ i j a b, R i j a b + R j a i b + R a i j b = 0) →
    (1 / 8 : ℝ) • (∑ i, ∑ j, ∑ a, ∑ b,
        R i j a b • (C.c (e i) * C.c (e j) * C.c (e a) * C.c (e b))) =
      ((1 / 4 : ℝ) * ∑ i, ∑ j, R i j j i) • (1 : Module.End ℂ S)

end Geo0702.CliffordContractionSpec
