import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DopSpencer
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DopPointFreeResolution

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace GeoVolumeTwo.DopPointSolStalk
open AnalyticD Spencer.Coordinates DopPointFreeResolution

def Statement : Prop :=
  ∀ {T : TopCat.{0}} {H : Functions T} {n : ℕ}
    {e : OpenPartialHomeomorph T (Model n)} (a : Suitable H e)
    (p : domain e) (E : DModule H) (v : Sec E.F ⊤),
    PointBasis p (field a) E v →
    ∀ (L : DModule H), StructureModule L → ∀ (R : Resolution L)
      (K : CochainComplex (Sh T) ℤ), HomComplex E R K →
      (∀ i : ℤ, i ≠ n → IsZero ((stalk p.val).obj (K.homology i))) ∧
      Nonempty ((stalk p.val).obj (K.homology (n : ℤ)) ≅ ModuleCat.of ℂ ℂ)

end GeoVolumeTwo.DopPointSolStalk
