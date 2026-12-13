import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.LineBundleSpecs (IsLineBundle)
open Specs.SchemeFoundations.RelativeDifferentialSheaf (relativeDifferentialForms)
universe u
noncomputable section

namespace Specs.GeoVolumeTwo.CurveRR
open _root_.GeoVolumeTwo

def divisorFormula : Prop :=
  Specs.SchemeFoundations.VeryAmpleDegreeOnCurves.CanonicalDegreeAndRiemannRoch.{u}

def generation : Prop :=
  Specs.SchemeFoundations.VeryAmpleDegreeOnCurves.GlobalGenerationDegree.{u}

def veryAmple : Prop :=
  Specs.SchemeFoundations.VeryAmpleDegreeOnCurves.VeryAmpleDegree.{u}

def canonical : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    topologicalKrullDim X = 1 →
    ∃ h : IsLineBundle (relativeDifferentialForms p 1),
      lineBundleDegree p ⟨_, h⟩ = 2 * (genus p : ℤ) - 2

def riemannRoch : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    topologicalKrullDim X = 1 → ∀ L : LineBundle X,
    (cohomologyDimension p L.val 0 : ℤ) - cohomologyDimension p L.val 1 =
      lineBundleDegree p L + 1 - (genus p : ℤ)

def vanishing : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p], ClassicallyProjective p →
    topologicalKrullDim X = 1 → ∀ L : LineBundle X,
    2 * (genus p : ℤ) - 2 < lineBundleDegree p L →
    Subsingleton ((baseCohomology p ⊤ 1).obj L.val)

/-- The geometric curve hypotheses are tested after extending the residue field.
The numerical conclusions and vanishing hold over the original field. -/
def fibre : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K] [IsAlgClosed K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] (L : LineBundle X),
    let g := Spec.map (CommRingCat.ofHom (algebraMap k K))
    let Y := (baseChange g).obj (Over.mk p)
    let M := (moduleBaseChange (Over.mk p) g).obj L.val
    IsIntegral Y.left → Smooth Y.hom → ClassicallyProjective Y.hom →
    topologicalKrullDim Y.left = 1 →
    ∃ (h : IsLineBundle M) (a : HasFiniteCohomology p L.val)
      (b : HasFiniteCohomology Y.hom M),
      (∀ i, cohomologyDimension p L.val i = cohomologyDimension Y.hom M i) ∧
      eulerCharacteristic p L.val a = eulerCharacteristic Y.hom M b ∧
      genus p = genus Y.hom ∧ lineBundleDegree p L = lineBundleDegree Y.hom ⟨M, h⟩ ∧
      (cohomologyDimension p L.val 0 : ℤ) - cohomologyDimension p L.val 1 =
        lineBundleDegree p L + 1 - (genus p : ℤ) ∧
      (2 * (genus p : ℤ) - 2 < lineBundleDegree p L →
        Subsingleton ((baseCohomology p ⊤ 1).obj L.val) ∧
        (cohomologyDimension p L.val 0 : ℤ) = lineBundleDegree p L + 1 - (genus p : ℤ))

end Specs.GeoVolumeTwo.CurveRR
