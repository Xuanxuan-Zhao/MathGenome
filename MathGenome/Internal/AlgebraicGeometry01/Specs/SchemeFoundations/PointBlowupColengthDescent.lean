import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology
import Mathlib.RingTheory.Length

/-! The local colength comparison in SUR-A02. -/

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.PointBlowupColengthDescent

open BlowingUpRegularSurfacePoints
open _root_.SchemeFoundations.DerivedSchemeSections (baseCohomologyValue)

noncomputable section

variable (A : Type u) [CommRing A] [IsLocalRing A]

/-- The structural map from the base ring to sections of a closed subscheme
of the blowup. -/
abbrev closedSectionsMap (J : (Z A).IdealSheafData) :
    A →+* Γ(J.subscheme, ⊤) :=
  (((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ (J.subschemeι ≫ π A).appTop)).hom

/-- The canonical factorization of the section map through a base quotient.
The kernel condition in the proposition refers to this specific map. -/
def QuotientSectionsStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 → ∀ (I : Ideal A), I.IsPrimary → I.radical = maximalIdeal A →
    ∃ h : I ≤ RingHom.ker (closedSectionsMap A (extendedIdeal A I)),
      Function.Surjective (Ideal.Quotient.lift I (closedSectionsMap A (extendedIdeal A I)) h)

def GlobalFunctionsStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 →
      Function.Bijective (centerSections A (Z A) (π A))

def StructureHOneStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 →
      Limits.IsZero ((baseCohomologyValue (π A) ⊤ 1).obj
        (SheafOfModules.unit (Z A).ringCatSheaf))

def HigherVanishingStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 → ∀ (F : (Z A).Modules), F.IsQuasicoherent →
      ∀ q : ℕ, 2 ≤ q → Limits.IsZero ((baseCohomologyValue (π A) ⊤ q).obj F)

/-- At a point of the weak-transform subscheme, its local ring is the
quotient of the ambient local ring by the weak-transform ideal. The scalar
action is through the closed immersion's surjective stalk map. -/
abbrev residualLength (J : (Z A).IdealSheafData) (z : J.subscheme) : ℕ∞ :=
  letI := (J.subschemeι.stalkMap z).hom.toAlgebra
  Module.length ((Z A).presheaf.stalk (J.subschemeι z)) (J.subscheme.presheaf.stalk z)

/-- Coefficients of the residual colength after restriction of scalars to the base. -/
abbrev residueDegree (J : (Z A).IdealSheafData) (z : J.subscheme) : ℕ :=
  (π A).residueDegree (J.subschemeι z)

def ColengthStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 → ∀ (I : Ideal A), I.IsPrimary → I.radical = maximalIdeal A →
    ∀ d : ℕ, 0 < d → HasOrder A I d →
      let J := weakTransform A I d
      let D := exceptionalIdeal A ^ d
      let L := extendedIdeal A I
      ∃ (hs : Fintype J.subscheme) (h : L ≤ D),
        letI := hs
        letI := (closedSectionsMap A L).toAlgebra
        (∀ z : J.subscheme, residualLength A J z < ⊤ ∧ 0 < residueDegree A J z ∧
          J.subschemeι z ∈ (exceptionalIdeal A).support ∧
            IsClosed ({J.subschemeι z} : Set (Z A))) ∧
        Module.length A (RingHom.ker (L.inclusion h).appTop.hom) =
          ∑ z : J.subscheme, (residueDegree A J z : ℕ∞) * residualLength A J z ∧
        (∑ z : J.subscheme, (residueDegree A J z : ℕ∞) * residualLength A J z) <
          Module.length A (A ⧸ I) ∧
        (∑ z : J.subscheme, residualLength A J z) < Module.length A (A ⧸ I) ∧
        Module.length A (A ⧸ I) < ⊤

end

end Specs.SchemeFoundations.PointBlowupColengthDescent
