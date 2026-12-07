import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GluedAffineLines
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialRamification

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs (StalkRing)
open Specs.SchemeFoundations.GluedAffineLines (affineLine origin)
open Specs.SchemeFoundations.RelativeDifferentialRamification (pointAlgebra)

namespace Specs.SchemeFoundations.ArtinSchreierInfinityStalk

universe u

/-- The reciprocal-chart formula induces the stated map of local rings at infinity. -/
def normalizedInfinityStalk : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {Y : Scheme.{u}} (q : Y ⟶ Spec (CommRingCat.of k)) [IsSeparated q]
    (j : affineLine k ⟶ Y) [IsOpenImmersion j] (f : Y ⟶ Y),
    j ≫ q = Spec.map (CommRingCat.ofHom Polynomial.C) →
    f ≫ q = q →
    let d : Polynomial k := 1 - Polynomial.X ^ (p - 1)
    let B := Localization.Away d
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) B))
    let tB : B := algebraMap (Polynomial k) B Polynomial.X
    let u : B := tB ^ p * IsLocalization.Away.invSelf d
    (η ≫ j) ≫ f = Spec.map (CommRingCat.ofHom (Polynomial.aeval u).toRingHom) ≫ j →
    let o := origin k
    let x := j o
    letI : o.asIdeal.IsPrime := o.isPrime
    let A := Localization.AtPrime o.asIdeal
    let t : A := algebraMap (Polynomial k) A Polynomial.X
    letI := pointAlgebra q x
    IsClosed ({x} : Set Y) ∧
      ∃ (h : f x = x) (i : StalkRing x ≃ₐ[k] A) (g : A →ₐ[k] A),
        let τ := (Y.presheaf.stalkCongr (Inseparable.of_eq h.symm)).hom
        (∀ r : StalkRing x, i r = (Spec.stalkIso (CommRingCat.of (Polynomial k)) o).hom
          (j.stalkMap o r)) ∧
        (∀ r : StalkRing x, i (f.stalkMap x (τ r)) = g (i r)) ∧
        g t * (1 - t ^ (p - 1)) = t ^ p

end Specs.SchemeFoundations.ArtinSchreierInfinityStalk
