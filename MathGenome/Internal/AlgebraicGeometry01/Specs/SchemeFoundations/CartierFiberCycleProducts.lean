import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SpecializationCycleTransport

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.CartierFiberCycleProducts

open _root_.SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.SpecializationCycleTransport (pushClosedCycle)

/-- Cutting an integral closed subscheme by the endpoint divisor gives the
cycle of its scheme-theoretic inverse image, with its scheme multiplicities. -/
def cutClosedCycleType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X D Z ZD : Scheme.{u}}
    [IsIntegral X] [IsIntegral D] [IsIntegral Z] [IsNoetherian X] [IsNoetherian D]
    (p : X ⟶ Spec (.of k)) (pD : D ⟶ Spec (.of k))
    [Smooth p] [QuasiCompact p] [IsSeparated p]
    [Smooth pD] [QuasiCompact pD] [IsSeparated pD]
    (n : ℕ) (r : ℤ),
    topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) →
    topologicalKrullDim D = (n : WithBot ℕ∞) →
    ∀ (j : D ⟶ X) [IsClosedImmersion j], j ≫ p = pD →
    ∀ (i : Z ⟶ X) [IsClosedImmersion i]
      (a : ZD ⟶ Z) (b : ZD ⟶ D) [IsClosedImmersion b],
    IsPullback a b i j →
    topologicalKrullDim ↥(Set.range i) ≤ dimBound r →
    topologicalKrullDim (IntersectionSupport i j) ≤ dimBound (r - 1) →
    (∀ q : ZD, ∃ t : X.presheaf.stalk (j (b q)),
      t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (j (b q))) ∧
      IsSMulRegular (X.presheaf.stalk (j (b q))) t ∧
      RingHom.ker (j.stalkMap (b q)).hom = Ideal.span {t} ∧
      RingHom.ker (a.stalkMap q).hom ≠ ⊥) →
    toCycle (cycleProduct (n + 1) (closedCycle r i) (closedCycle (n : ℤ) j)) =
      toCycle (pushClosedCycle j (r - 1) (closedCycle (r - 1) b))

/-- With a parameter regular on the total family, the product with a closed
subscheme of the endpoint is the product on the endpoint, pushed to the ambient scheme. -/
def fiberProductEqType : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X D W V F : Scheme.{u}}
    [IsIntegral X] [IsIntegral D] [IsIntegral W] [IsNoetherian X] [IsNoetherian D]
    (p : X ⟶ Spec (.of k)) (pD : D ⟶ Spec (.of k))
    [Smooth p] [QuasiCompact p] [IsSeparated p]
    [Smooth pD] [QuasiCompact pD] [IsSeparated pD]
    (n : ℕ) (r s : ℤ),
    topologicalKrullDim X = ((n + 1 : ℕ) : WithBot ℕ∞) →
    topologicalKrullDim D = (n : WithBot ℕ∞) →
    ∀ (j : D ⟶ X) [IsClosedImmersion j], j ≫ p = pD →
    ∀ (w : W ⟶ X) [IsClosedImmersion w]
      (a : V ⟶ W) (v : V ⟶ D) [IsClosedImmersion v]
      (l : F ⟶ D) [IsClosedImmersion l],
    IsPullback a v w j →
    topologicalKrullDim ↥(Set.range w) ≤ dimBound (r + 1) →
    topologicalKrullDim ↥(Set.range v) ≤ dimBound r →
    topologicalKrullDim ↥(Set.range l) ≤ dimBound s →
    topologicalKrullDim (IntersectionSupport v l) ≤ dimBound (r + s - n) →
    (∀ q : V, v q ∈ Set.range l → ∃ t : X.presheaf.stalk (j (v q)),
      t ∈ IsLocalRing.maximalIdeal (X.presheaf.stalk (j (v q))) ∧
      IsSMulRegular (X.presheaf.stalk (j (v q))) t ∧
      RingHom.ker (j.stalkMap (v q)).hom = Ideal.span {t} ∧
      RingHom.ker (a.stalkMap q).hom ≠ ⊥) →
    toCycle (cycleProduct (n + 1) (closedCycle (r + 1) w) (closedCycle s (l ≫ j))) =
      toCycle (pushClosedCycle j (r + s - n) (cycleProduct n (closedCycle r v) (closedCycle s l)))

end Specs.SchemeFoundations.CartierFiberCycleProducts
