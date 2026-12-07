import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierCycleLocality
import Mathlib.AlgebraicGeometry.Stalk

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry BigOperators

universe u

namespace SchemeFoundations.CartierRestrictionCoefficientSpecs

open ChowCycleSpecs
open CartierCycleLocalitySpecs (ambientCut)
open DivisorSpecs (EffectiveCartier)

noncomputable section

/-- The quotient of the integral component by the local Cartier equation. -/
abbrev ComponentQuotient {R : Type u} [CommRing R] (q : PrimeSpectrum R) (a : R) :=
  (R ⧸ q.asIdeal) ⧸ LinearMap.range (LinearMap.lsmul R (R ⧸ q.asIdeal) a)

abbrev localizedLength {R : Type u} [CommRing R] (q : PrimeSpectrum R)
    (M : Type u) [AddCommGroup M] [Module R M] : ℕ∞ :=
  Module.length (Localization.AtPrime q.asIdeal) (LocalizedModule q.asIdeal.primeCompl M)

/-- The Noetherian structure on the source of a finite-type morphism to a field. -/
theorem noetherianSource {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] : IsNoetherian X := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  constructor

def RestrictionCoefficientSum : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p],
    letI := noetherianSource p
    ∀ (I : EffectiveCartier X) (F : X.Modules) (r : ℤ),
      IsCoherent F → topologicalKrullDim (moduleSupport F) ≤ dimBound r →
      (∀ y ∈ genericPointsIn (moduleSupport F), y ∉ I.val.support) →
      ∀ (U : X.affineOpens) (x : CyclePoint X (r - 1)) (hx : x.1 ∈ U.1)
        (t : Γ(X, U.1)), I.val.ideal U = Ideal.span {t} →
        let R := X.presheaf.stalk x.1
        let M := ModuleStalk F x.1
        let a := X.presheaf.germ U.1 x.1 hx t
        ∃ s : Finset (PrimeSpectrum R),
          (∀ q, q ∈ s ↔ q ∈ Module.support R M ∧ q ≠ IsLocalRing.closedPoint R) ∧
          (∀ q ∈ s, q ≠ IsLocalRing.closedPoint R) ∧
          (∀ q ∈ s, ∀ q' ∈ s, q.asIdeal ≤ q'.asIdeal → q = q') ∧
          (∀ q ∈ s, a ∉ q.asIdeal) ∧
          Module.support R M ⊆ insert (IsLocalRing.closedPoint R) (↑s : Set _) ∧
          (∀ q ∈ s,
            let y := X.fromSpecStalk x.1 q
            y ∈ genericPointsIn (moduleSupport F) ∧ HasDimension (pointDim y) r ∧
              localizedLength q M = Module.length (X.presheaf.stalk y) (ModuleStalk F y) ∧
              IsFiniteLength (Localization.AtPrime q.asIdeal)
                (LocalizedModule q.asIdeal.primeCompl M) ∧
              IsFiniteLength R (ComponentQuotient q a)) ∧
          ambientCut I.val r (moduleCycle r F) x =
            ∑ q ∈ s, ((localizedLength q M).toNat : ℤ) *
              ((Module.length R (ComponentQuotient q a)).toNat : ℤ)

end

end SchemeFoundations.CartierRestrictionCoefficientSpecs
