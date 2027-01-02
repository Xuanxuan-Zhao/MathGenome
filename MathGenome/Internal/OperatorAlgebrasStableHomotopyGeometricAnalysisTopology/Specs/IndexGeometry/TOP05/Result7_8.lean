import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Localization
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_11

noncomputable section
open CategoryTheory JointGeometry.Spectra.Specs JointGeometry.StableExact.Specs
open MonoidalCategory
open scoped nonZeroDivisors TensorProduct
universe u
namespace IndexGeometry.TOP05.RationalSpec
open TriangleSpec TelescopeSpec LocalizationSpec TheoriesSpec OrthogonalSpec IndexGeometry.TOP05.Sequential

local instance : L.{u}.IsLocalization convenientStableEquivalence :=
  inferInstanceAs (convenientStableEquivalence.Q.IsLocalization convenientStableEquivalence)

def π (j : ℤ) := Localization.lift (stableGroupFunctor.{u} j)
  (show convenientStableEquivalence.IsInvertedBy _ from fun _ _ _ h => h j) L

def coord (E : ConvenientSpectrum.{u}) (j : ℤ) :
    (π j).obj (L.obj E) ≃+ stableGroup E j :=
  ((Localization.fac (stableGroupFunctor j)
    (show convenientStableEquivalence.IsInvertedBy _ from fun _ _ _ h => h j) L).app E).addCommGroupIsoToAddEquiv

abbrev B := ULift.{u} ℚ
abbrev HQ (h : IsSpectrum (LinearizeSpec.HB B.{u})) :=
  restrict ⟨LinearizeSpec.HB B,h⟩

variable [Preadditive H.{u}]

/-- Use symmetry to write the localized spectrum as X ∧ Sℚ.
The isomorphism of coefficient spectra also identifies the two homology functors. -/
def smash (S A : H.{u}) (i : S ⟶ A) (E : H.{u}) (p : Presentation.{u}) : Prop :=
  letI := p.derived
  let F := p.comparison.functor
  Nonempty (F.obj S ≅ 𝟙_ Ho) ∧
  Nonempty (tensorLeft (F.obj A) ≅ tensorLeft (F.obj E)) ∧
  ∀ X : H, let T := smashBy p.comparison.symm (F.obj X)
    ∃ e : X ≅ T.obj S, let l := e.hom ≫ T.map i
      Universal ℤ⁰ l ∧ ∀ j : ℤ, ∃ d : ((π j).obj X ⊗[ℤ] ℚ) ≃+ (π j).obj (T.obj A),
        ∀ x, d (x ⊗ₜ[ℤ] 1) = (π j).map l x

def result : Prop :=
  Nonempty (Preadditive H.{u}) ∧ hasPresentation.{u} ∧
  ∀ [_p : Preadditive H.{u}],
    (∀ n, degree ℤ⁰ n = n+2) ∧ detection.{u} ℤ⁰ ∧ smashing.{u} ℤ⁰ ∧
    ∃ (S : ConvenientSpectrum.{u}) (hs : S.obj = sphereSpectrum)
      (h : IsSpectrum (LinearizeSpec.HB B.{u})),
      OrdinarySpectrumSpec.spectralHomological B h ∧
      Nonempty (stableGroup (HQ h) 0 ≃+ B.{u}) ∧
      (∃ A : H, ∃ i : L.obj S ⟶ A, Inverts ℤ⁰ i) ∧
      ∀ (A : H) (i : L.obj S ⟶ A), Inverts ℤ⁰ i →
        let one := (coord S 0).symm (show stablePi S.obj 0 from hs.symm ▸ sphereUnit)
        (∃ d : (π 0).obj A ≃+ ℚ, d ((π 0).map i one) = 1) ∧
        (∀ j : ℤ, j ≠ 0 → Subsingleton ((π j).obj A)) ∧
        (∀ κ : stableGroup (HQ h) 0 ≃+ B.{u},
          ∃ η : L.obj S ⟶ L.obj (HQ h),
            κ (coord (HQ h) 0 ((π 0).map η one)) = 1 ∧
            ∃ e : A ≅ L.obj (HQ h), i ≫ e.hom = η) ∧
        ∀ P : Presentation, smash (L.obj S) A i (L.obj (HQ h)) P

end IndexGeometry.TOP05.RationalSpec
