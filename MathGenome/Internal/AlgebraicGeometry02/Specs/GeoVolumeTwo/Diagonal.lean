import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperIntersectionTorCycle
import MathGenome.Internal.CommutativeAlgebraDeepening.Specs.CommutativeAlgebraNotes.Intersection.SerreKoszulEulerFormula

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open AdvCommAlg.Koszul (homology)
open P103.Specs.Ch06.DimensionConventions (moduleDimensionValue)
universe u

namespace Specs.GeoVolumeTwo.Diagonal

def properDimension : Prop := properDimensionType.{u}
def charts : Prop := etaleChartsType.{u}
def equations : Prop := etaleDiagonalEquationsType.{u}
def comparison : Prop := diagonalTorComparisonType.{u}

/-- The proper product representative on integral closed subschemes.
The bound on Tor makes the finite sum the full Euler characteristic. -/
def coefficient : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {P U V : Scheme.{u}}
    [IsIntegral P] [IsIntegral U] [IsIntegral V] [IsNoetherian P]
    (p : P ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsSeparated p]
    (i : U ⟶ P) [IsClosedImmersion i] (j : V ⟶ P) [IsClosedImmersion j]
    (n a b : ℕ), topologicalKrullDim P = (n : WithBot ℕ∞) →
    topologicalKrullDim U = (a : WithBot ℕ∞) → topologicalKrullDim V = (b : WithBot ℕ∞) →
    let d : ℤ := (a : ℤ) + b - n
    ProperIn (IntersectionSupport i j) d →
    ∀ x ∈ genericPointsIn (IntersectionSupport i j),
      let B := P.presheaf.stalk x
      let T := stalkTor (closedModule i) (closedModule j) x
      let h := (IsLocalRing.maximalIdeal B).spanFinrank
      (∀ q, IsFiniteLength B (T q)) ∧
      (∀ q, h < q → Subsingleton (T q)) ∧
      toCycle (intersectionCycle d i j) x =
        ∑ q ∈ Finset.range (h + 1), (-1 : ℤ)^q * (Module.length B (T q)).toNat

/-- For structure sheaves extended by zero, the external tensor is the
structure sheaf of the product viewed on the ambient square. -/
def diagonalEuler : Prop :=
  ∀ {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k))
    [Smooth p] [IsSeparated p] [IsLocallyNoetherian P]
    (F G : P.Modules), IsCoherent F → IsCoherent G →
    ∀ x ∈ genericPointsIn (moduleSupport F ∩ moduleSupport G),
      let δ := pullback.diagonal p
      let A := (pullback p p).presheaf.stalk (δ x)
      let E := ModuleStalk (externalProduct p F G) (δ x)
      ∀ z : List A, RingTheory.Sequence.IsRegular A z →
        AdvCommAlg.Koszul.listIdeal z = RingHom.ker (δ.stalkMap x).hom →
        (∀ q, IsFiniteLength A (homology E z q)) ∧
        torCoefficient F G x = ∑ q ∈ Finset.range (z.length + 1),
          (-1 : ℤ)^q * (Module.length A (homology E z q)).toNat

def lowerDimension : Prop :=
  ∀ (R M : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (z : List R),
    (∀ q, IsFiniteLength R (homology M z q)) →
    moduleDimensionValue R M < (z.length : WithBot ℕ∞) →
    ∑ q ∈ Finset.range (z.length + 1), (-1 : ℤ)^q *
      (Module.length R (homology M z q)).toNat = 0

end Specs.GeoVolumeTwo.Diagonal
