import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeDifferentialRamification
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.GluedAffineLines
open Specs.SchemeFoundations.RelativeProjectiveSpace
open Specs.SchemeFoundations.RelativeDifferentialRamification

universe u

namespace Specs.SchemeFoundations.ArtinSchreierProjectiveCharts

/-- The Artin–Schreier endomorphism on the actual relative projective line,
with its polynomial and reciprocal coordinates. -/
def artinSchreierCharts : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p],
    let S := Spec (CommRingCat.of k)
    let P := projectiveSpace S 1
    let q := P.hom
    let d : Polynomial k := 1 - Polynomial.X ^ (p - 1)
    let B := Localization.Away d
    let tB : B := algebraMap (Polynomial k) B Polynomial.X
    let η := Spec.map (CommRingCat.ofHom (algebraMap (Polynomial k) B))
    let u : B := tB ^ p * IsLocalization.Away.invSelf d
    ∃ (C : StandardCharts S 1) (e : projectiveLineModel k ≅ P.left)
      (a : ∀ b : Bool, affineLine k ≅ (C.opens (lineIndex b)).toScheme)
      (f : P.left ⟶ P.left),
      let j := fun b : Bool => chart k .inversion b ≫ e.hom
      (∀ b : Bool,
        (a b).hom ≫ (C.opens (lineIndex b)).ι = j b ∧
        j b ≫ q = Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) ∧
        (a b).hom.appTop ((C.opens (lineIndex b)).topIso.inv
          (C.coord (lineIndex b) (lineIndex (!b)))) = (Scheme.ΓSpecIso _).inv Polynomial.X) ∧
      f ≫ q = q ∧
      j false ≫ f =
        Spec.map (CommRingCat.ofHom
          (Polynomial.aeval ((Polynomial.X : Polynomial k) ^ p - Polynomial.X)).toRingHom) ≫
          j false ∧
      (η ≫ j true) ≫ f =
        Spec.map (CommRingCat.ofHom (Polynomial.aeval u).toRingHom) ≫ j true ∧
      IsProper q ∧ Smooth q ∧ topologicalKrullDim P.left = 1 ∧
      IsFinite f ∧ Nonconstant f ∧
      ∃ hP : IsIntegral P.left, letI := hP
        Separable f

end Specs.SchemeFoundations.ArtinSchreierProjectiveCharts
