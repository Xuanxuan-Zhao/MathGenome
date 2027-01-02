import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result1_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Hurewicz
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableExact

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointTopology.Homotopy.HDiskClass.Spec
universe u
namespace IndexGeometry.TOP05.SphereDegreeSpec

abbrev X (i : ℕ) := sphereSpectrum.{u}.stage (tailStart 0 + i)
abbrev k (i : ℕ) := excessDegree 0 + i
abbrev D := stablePiDiagram sphereSpectrum.{u} 0

def identityCube (m l : ℕ) (h : m = l) :
    CubicalLoop l (sphereSpectrum.{u}.stage m) :=
  h ▸ sphereIdentityLoop m

def q (i : ℕ) : CubicalLoop (k i + 2) (X.{u} i) :=
  identityCube _ _ (by simp [tailStart, k, excessDegree, Nat.add_comm])

/-- Each stage of the abelian tail computes the same degree. The cubical
identity parametrizes the sphere by collapsing precisely the boundary.
Ordinary degree is measured on top integral singular homology. -/
def calculation : Prop :=
  Expected.sphereNegative.{u} ∧
  ∃ d : stablePi sphereSpectrum.{u} 0 ≃+ ℤ, d sphereUnit = 1 ∧
    ∀ i : ℕ, Function.Bijective (colimit.ι D.{u} i) ∧
      (∀ a : CubicalLoop (k i + 2) (X.{u} i),
        ∃ g : BasedMap (X.{u} i) (X.{u} i), mapLoop g (q i) = a) ∧
      ∃ e : (H (k i + 2)).obj (X.{u} i).space ≃+ ℤ,
        ∀ g : BasedMap (X.{u} i) (X.{u} i),
          d (colimit.ι D.{u} i (Quotient.mk' (mapLoop g (q i)))) =
            e ((H (k i + 2)).map (TopCat.ofHom g.hom) (e.symm 1))

end IndexGeometry.TOP05.SphereDegreeSpec
