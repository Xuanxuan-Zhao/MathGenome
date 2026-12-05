import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactAbelianCharacters
import Mathlib.MeasureTheory.Measure.Count

/-! Compact abelian Fourier analysis in AN-06, Corollary 4.9. -/

namespace AN06.Groups.CompactAbelianFourierSpecs

open MeasureTheory
open CompactAbelianCharacterSpecs (characterContinuous)
open scoped ENNReal

universe u

section Fourier

variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
  [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The Fourier coefficient of a Haar L² class, using the scalar Haar integral. -/
noncomputable abbrev coefficient (f : CompactL2 G) (χ : PontryaginDual G) : ℂ :=
  Specs.AN06.Groups.fourierIntegral (compactHaarMeasure G) (⇑f) χ

/-- The summand of the scalar Fourier inversion series. -/
noncomputable def inverseTerm (f : CompactL2 G) (χ : PontryaginDual G) : C(G, ℂ) :=
  coefficient f χ • characterContinuous χ

end Fourier

/-- The dual has the compact-open topology, and its characters give the Haar L² basis. -/
def characterBasisProp : Prop :=
  CompactAbelianCharacterSpecs.discreteDual.{u} ∧
  CompactAbelianCharacterSpecs.charactersSeparatePoints.{u} ∧
  CompactAbelianCharacterSpecs.orthonormalCharacters.{u} ∧
  CompactAbelianCharacterSpecs.hilbertBasis.{u}

/-- The integral transform is unitary onto L² for counting measure on the whole dual.
Every subset of the discrete dual is Borel, so its measurable space is `⊤`. -/
def plancherelProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G],
    letI : MeasurableSpace (PontryaginDual G) := ⊤
    ∃ F : CompactL2 G ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.count : Measure (PontryaginDual G)),
      (∀ f χ, F f χ = coefficient f χ) ∧
      ∀ f : CompactL2 G,
        Summable (fun χ => ‖coefficient f χ‖ ^ 2) ∧
        ‖f‖ ^ 2 = ∑' χ, ‖coefficient f χ‖ ^ 2 ∧
        HasSum (fun χ => compactContinuousToLp G 2 (inverseTerm f χ)) f

/-- Absolute summability of the scalar coefficients yields sup norm convergence to
the unique continuous representative of the Haar L² class. -/
def uniformInversionProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [CommGroup G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : CompactL2 G), Summable (fun χ => ‖coefficient f χ‖) →
    ∃ g : C(G, ℂ), HasSum (inverseTerm f) g ∧
      ⇑g =ᵐ[compactHaarMeasure G] ⇑f ∧
      ∀ h : C(G, ℂ), ⇑h =ᵐ[compactHaarMeasure G] ⇑f → h = g

end AN06.Groups.CompactAbelianFourierSpecs
