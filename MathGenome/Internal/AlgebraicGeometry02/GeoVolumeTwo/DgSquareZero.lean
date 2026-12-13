import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.DgCotangent
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.DgSquareZero

open CategoryTheory DerivedFormalization.Affine
open Specs.GeoVolumeTwo.DgModels Specs.GeoVolumeTwo.DgCotangent
open Specs.GeoVolumeTwo.DgSquareZero
open Specs.DerivedFormalization.Affine.CotangentComplex (Model Lift ComparisonSystem oneObject)
open Specs.DerivedFormalization.Affine.SquareZeroMaps
open Specs.DerivedFormalization.DG.HomComplex (homComplex)
open Specs.DerivedFormalization.DG.Basic (classOf)
open DerivedFormalization.RightDGModule
  (strictCycle strictMap strictMap_strictCycle strictCycle_strictMap toHomotopyCategory)

universe u v

namespace GeoVolumeTwo.DgSquareZero
noncomputable section

abbrev splitExtension := @Specs.GeoVolumeTwo.DgSquareZero.splitExtension.{u,v}

theorem nonpositive : Specs.GeoVolumeTwo.DgSquareZero.nonpositive.{u,v} := by
  intro k _ _ B M h i hi
  exact ⟨fun x y => Prod.ext ((B.nonpositive i hi).elim x.1 y.1) ((h i hi).elim x.2 y.2)⟩

theorem pathCriterion : Specs.GeoVolumeTwo.DgSquareZero.pathCriterion.{u,v} := by
  intro k _ _ A B b R M hm
  obtain ⟨P,E,h,_⟩ := SquareZeroHomotopy.pathQuotient R (signedTensor k)
    (Tensor.moduleTensor_formulas _ _) hm (splitExtension M) (pathModule M)
    (splitExtension (pathModule M).obj)
  exact ⟨P,E,h⟩

theorem tangent : Specs.GeoVolumeTwo.DgSquareZero.tangent.{u,v} := by
  intro k _ _ A B b R
  obtain ⟨C⟩ := GeoVolumeTwo.DgCotangent.comparison b
  obtain ⟨F,H,h⟩ := SquareZeroHomotopy.tangentCalculation R (signedTensor k)
    (Tensor.moduleTensor_formulas _ _) (Tensor.moduleTensor_formulas _) (laws B)
  exact ⟨(C.properties R).1,F,H,h splitExtension pathModule
    (fun M => splitExtension (pathModule M).obj)⟩

private def pre {K : Type*} [Category K] {X Y : K} (a : X ≅ Y) (Z : K) :
    (Y ⟶ Z) ≃ (X ⟶ Z) where
  toFun f := a.hom ≫ f
  invFun f := a.inv ≫ f
  left_inv f := by simp
  right_inv f := by simp

variable {k : Type u} [Field k] [CharZero k] {A B : CDGA.{u,v} k} {b : A ⟶ B}

private theorem pull_strict (C : ComparisonSystem (signedTensor k) b (laws B))
    {R S : Model b} {M : B.Module}
    (E : CycleComparison R (signedTensor k) (splitExtension M))
    (D : CycleComparison S (signedTensor k) (splitExtension M))
    (g : Lift R S) (f : Lifts S M) :
    strictMap (E.equiv (pull g f)) = C.map g ≫ strictMap (D.equiv f) := by
  have hz : strictCycle (C.map g ≫ strictMap (D.equiv f)) = E.equiv (pull g f) := by
    apply E.cycle_ext
    intro i x
    rw [E.read_equiv]
    change ((strictMap (D.equiv f)).app ()).f i
      (((C.map g).app ()).f i (symbol R (signedTensor k) i x)) = _
    have hs : ((C.map g).app ()).f i (symbol R (signedTensor k) i x) =
        symbol S (signedTensor k) i (g.hom.chainMap.f i x) :=
      C.induced g i 0 i (add_zero i) x B.one
    rw [hs]
    exact D.read_equiv f i (g.hom.chainMap.f i x)
  rw [← hz, strictMap_strictCycle]

private def cohomEquiv (L M : B.Module) :=
  ((forget (ModuleCat.{v} k)).mapIso (homComplex L M).h0HomologyIso).toEquiv

theorem resolutionChange : Specs.GeoVolumeTwo.DgSquareZero.resolutionChange.{u,v} := by
  intro k _ _ A B b C R S M E D
  let _ := Specs.DerivedFormalization.DG.Derived.homotopyCategory (oneObject B) (laws B)
  let J := toHomotopyCategory (oneObject B)
  let a := C.homotopyIso R S
  let r := cohomEquiv (R.module (signedTensor k)) M
  let s := cohomEquiv (S.module (signedTensor k)) M
  refine ⟨s.symm.trans ((pre a (J.obj M)).trans r), fun g f => ⟨pull_strict C E D g f, ?_⟩⟩
  change r (a.hom ≫ s.symm (s (classOf (D.equiv f)))) = r (classOf (E.equiv (pull g f)))
  rw [s.symm_apply_apply]
  apply congrArg r
  have ha : a.hom = J.map (C.map g) := C.independence (C.lift R S) g
  have h := J.map_comp (C.map g) (strictMap (D.equiv f))
  rw [← pull_strict C E D g f] at h
  rw [ha]
  change classOf (strictCycle (strictMap (E.equiv (pull g f)))) =
    J.map (C.map g) ≫ classOf (strictCycle (strictMap (D.equiv f))) at h
  erw [strictCycle_strictMap, strictCycle_strictMap] at h
  exact h.symm

end
end GeoVolumeTwo.DgSquareZero
