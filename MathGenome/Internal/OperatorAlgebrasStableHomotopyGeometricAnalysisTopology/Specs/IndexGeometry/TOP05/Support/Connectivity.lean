import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.Compactness
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Result2_1
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.SphereDegree

noncomputable section
open CategoryTheory CategoryTheory.Limits JointGeometry.Spectra.Specs
open JointGeometry.StableExact.Specs JointGeometry.StableModels.Specs
universe u
namespace IndexGeometry.TOP05.ConnectivitySpec
open TriangleSpec OrthogonalSpec LevelSpec ConvolutionSpec

abbrev H := stableCategory.{u}
abbrev sphere (S : ConvenientSpectrum.{u}) (j : ℤ) := L.obj (convenientShift j S)

def lower (X : ConvenientSpectrum.{u}) (c : ℤ) : Prop :=
  ∀ j < c, Subsingleton (stablePi X.obj j)

def bouquet (S : ConvenientSpectrum.{u}) (j : ℤ) (B : H.{u}) : Prop :=
  ∃ (J : Type u) (i : J → (sphere S j ⟶ B)), Nonempty (IsColimit (Cofan.mk B i))

/-- Kill relations in degree j by a cone and wedge on fresh generators in degree j+1. -/
def step (S : ConvenientSpectrum.{u}) (j : ℤ) {A B : H.{u}} (i : A ⟶ B) : Prop :=
  ∃ (U V : ConvenientSpectrum.{u}) (f : U ⟶ V) (t : A ≅ L.obj V)
    (G : H.{u}) (a : L.obj (convenientMappingCofiber f) ⟶ B) (b : G ⟶ B),
    bouquet S j (L.obj U) ∧ bouquet S (j+1) G ∧
    Nonempty (IsColimit (BinaryCofan.mk a b)) ∧
    i = t.hom ≫ L.map (convenientCofiberInclusion f) ≫ a

/-- The cocone computes the stable homotopy colimit by eventual isomorphism
on every stem. Stage n is the (c+n)-skeleton. -/
def cellular : Prop :=
  ∀ (S X : ConvenientSpectrum.{u}), S.obj = sphereSpectrum → ∀ c : ℤ, lower X c →
    ∃ (A : ℕ → H.{u}) (i : ∀ n, A n ⟶ A (n+1)) (q : ∀ n, A n ⟶ L.obj X),
      bouquet S c (A 0) ∧ ∀ n : ℕ, step S (c+n) (i n) ∧ i n ≫ q (n+1) = q n ∧
        Function.Surjective (fun f : sphere S (c+n) ⟶ A n => f ≫ q n) ∧
        ∀ j < c+n, Function.Bijective (fun f : sphere S j ⟶ A n => f ≫ q n)

def cofObj (X : Sp.{u}) : Prop :=
  ∃ (O : Sp.{u}) (_ : IsInitial O) (i : O ⟶ X), cof orth i

/-- Includes p-local inputs for every prime, with the same ordinary π bounds. -/
def smash : Prop :=
  ∀ (X Y Z : Sp.{u}), cofObj X → cofObj Y → Day X Y Z → ∀ c d : ℤ,
    lower (restriction.obj X) c → lower (restriction.obj Y) d →
    lower (restriction.obj Z) (c+d)

end IndexGeometry.TOP05.ConnectivitySpec
