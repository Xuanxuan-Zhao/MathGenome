import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ComplexPoints
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import MathGenome.Internal.RepresentationTheoryDeepening.Specs.RepTheorySurvey.Geometric.RealPolynomialChartTriangulation

open AlgebraicGeometry Geometry Set
open GeoVolumeTwo.Analytification
open RepTheorySurvey.Geometric.RealPolynomialChartTriangulationSpecs

namespace GeoVolumeTwo.BettiTriangulation

abbrev ProjectivePoints (n : ℕ) := Points (projectiveSpace base n)
abbrev Index (n : ℕ) := Fin (n+1) × Fin (n+1) × Bool
abbrev Ambient (n : ℕ) := Index n → ℝ
abbrev ComplexOf (n : ℕ) := SimplicialComplex ℝ (Ambient n)

def locus {n : ℕ} (Z : Set (projectiveSpace base n).left) : Set (ProjectivePoints n) :=
  underlying ⁻¹' Z

def openFace {n : ℕ} (K : ComplexOf n) (s : Finset (Ambient n)) : Set K.space :=
  Subtype.val ⁻¹' intrinsicInterior ℝ (convexHull ℝ (s : Set (Ambient n)))

def subcomplexSpace {n : ℕ} (K : ComplexOf n) (S : Set K.space) : Prop :=
  ∃ L : ComplexOf n, L.faces ⊆ K.faces ∧ S = Subtype.val ⁻¹' L.space

end GeoVolumeTwo.BettiTriangulation

namespace Specs.GeoVolumeTwo.BettiTriangulation
open _root_.GeoVolumeTwo.BettiTriangulation
open _root_.GeoVolumeTwo

def compatible : Prop :=
  ∀ (n m : ℕ) (Z : Set (projectiveSpace base n).left)
    (A : Fin m → Set (projectiveSpace base n).left),
    IsLocallyClosed Z → IsCompact (locus Z) → (∀ i, IsLocallyClosed (A i)) →
    ∃ (K : ComplexOf n) (e : K.space ≃ₜ locus Z), K.faces.Finite ∧
      ∀ i, let S := (fun x => (e x).val) ⁻¹' locus (A i)
           IsUnionOfFaceInteriors K S ∧ (IsClosed S → subcomplexSpace K S)

def dimensionBound : Prop :=
  ∀ (n d : ℕ) (Z : Set (projectiveSpace base n).left),
    IsLocallyClosed Z → topologicalKrullDim Z ≤ d →
    ∀ (K : ComplexOf n) (s : Finset (Ambient n)), s ∈ K.faces →
    ∀ f : openFace K s → ProjectivePoints n, Continuous f → Function.Injective f →
    (∀ x, f x ∈ locus Z) → s.card ≤ 2 * d + 1

end Specs.GeoVolumeTwo.BettiTriangulation
