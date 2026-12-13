import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZData
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CoherentBaseChange
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PerfectFlatComplex

open CategoryTheory CategoryTheory.Limits SchemeFoundations.PerfectComplex
open Specs.SchemeFoundations
universe u
noncomputable section

namespace Specs.GeoVolumeTwo.CohBase

def proper : Prop := CoherentBaseChange.properBaseChangeType.{u}

def flatModel : Prop := PerfectFlatComplex.perfectFlatComplexType.{0,u}

/-- Denominator-cleared local splitting. On D(c), H = h/c satisfies HDH = H
and H² = 0. Thus DH and HD are orthogonal projectors onto paired summands,
and 1-DH-HD projects onto the remaining complex. Its differential vanishes
on the specified fibre, and its terms vanish wherever that fibre was exact. -/
def cancellation : Prop :=
  ∀ {A : Type u} [CommRing A] (K : Cochain A), BoundedFiniteProjective K →
    ∀ p : PrimeSpectrum A, ∃ c : A, c ∉ p.asIdeal ∧
      ∃ h : ∀ i j : ℤ, K.X j →ₗ[A] K.X i,
        (∀ i j, i + 1 = j → ∀ x, h i j (K.d i j (h i j x)) = c • h i j x) ∧
        (∀ i j k, i + 1 = j → j + 1 = k → ∀ x, h i j (h j k x) = 0) ∧
        (∀ i j, i + 1 = j →
          (K.d i j).hom.baseChange p.asIdeal.ResidueField ∘ₗ
            ((h i j).baseChange p.asIdeal.ResidueField ∘ₗ
              (K.d i j).hom.baseChange p.asIdeal.ResidueField) =
          c • (K.d i j).hom.baseChange p.asIdeal.ResidueField) ∧
        (∀ i j k, i + 1 = j → j + 1 = k →
          (baseChange (algebraMap A p.asIdeal.ResidueField) K).ExactAt j →
          ∀ x, K.d i j (h i j x) + h j k (K.d j k x) = c • x)

/-- On a principal neighbourhood, even after further scalar extension,
the complex retracts up to homotopy onto a bounded finite projective
complex supported in the degrees of the original fibre cohomology. -/
def restrictDegrees : Prop :=
  ∀ {A : Type u} [CommRing A] (K : Cochain A), BoundedFiniteProjective K →
    ∀ p : PrimeSpectrum A, ∃ c : A, c ∉ p.asIdeal ∧
      ∀ {B : Type u} [CommRing B] (φ : A →+* B), IsUnit (φ c) →
        ∃ L : Cochain B, BoundedFiniteProjective L ∧
          (∀ j, (baseChange (algebraMap A p.asIdeal.ResidueField) K).ExactAt j →
            IsZero (L.X j)) ∧
          ∃ (i : L ⟶ baseChange φ K) (r : baseChange φ K ⟶ L),
            i ≫ r = 𝟙 L ∧ Nonempty (Homotopy (r ≫ i) (𝟙 _))

open AlgebraicGeometry ProperPerfectCohomologyModel CoherentBaseChange in
/-- Passage from a Noetherian stage to an arbitrary test algebra and
all its further extensions, using the same natural Čech comparisons. -/
def tower : Prop :=
  ∀ {A : CommRingCat.{u}} [IsNoetherianRing A] {X : Scheme.{u}}
    (p : X ⟶ Spec A) [IsProper p] (F : X.Modules),
    CoherentModules.IsCoherent F → RelativelyFlat p F →
    ∃ K : Cochain (↑A), BoundedFiniteProjective K ∧ HasPerfectModel p F K ∧
      ∀ {B : CommRingCat.{u}} (φ : A ⟶ B),
        BoundedFiniteProjective (baseChange φ.hom K) ∧
        ∀ {D : CommRingCat.{u}} (ψ : B ⟶ D) (T : BaseExtension p (φ ≫ ψ)) (q : ℕ),
          Nonempty ((baseChange ψ.hom (baseChange φ.hom K)).homology (q : ℤ) ≅
            (_root_.GeoVolumeTwo.baseCohomology T.structureMap ⊤ q).obj (T.coefficient F))

end Specs.GeoVolumeTwo.CohBase
