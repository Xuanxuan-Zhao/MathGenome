import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PointSteps
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ExceptionalSet

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.IntegralSchemeNormalization
open Specs.SchemeFoundations.NormalSchemes (isNormal)
open Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue)
open GeoVolumeTwo

universe u
namespace Specs.GeoVolumeTwo.ContractedInjection

def step : Prop :=
  ∀ {X Y : Scheme.{u}} [IsNoetherian X] (f : Y ⟶ X), IsNormalModification f →
    isNormal X → schemeDimension X = 2 → HasFiniteSurfaceModels X →
    ∀ x : X, x ∉ isomorphismLocusValue f →
    let B := pointBlowup X x
    ∃ _ : IsIntegral B.left,
      let b := fromNormalization B.left ≫ B.hom
      IsFinite (fromNormalization B.left) ∧ IsNormalModification b ∧
      ∃ (G : Scheme.{u}) (_ : IsIntegral G) (i : G ⟶ pullback f b),
        IsClosedImmersion i ∧ Set.range i = closure {i (genericPoint G)} ∧
        IsModification (i ≫ pullback.fst f b) ∧ IsModification (i ≫ pullback.snd f b) ∧
        IsFinite (fromNormalization G) ∧
        let p := fromNormalization G ≫ i ≫ pullback.fst f b
        let q := fromNormalization G ≫ i ≫ pullback.snd f b
        let C := {z : normalization G | Order.height z = 1 ∧
          IsClosed ({q z} : Set (normalization B.left))}
        IsNormalModification p ∧ IsNormalModification q ∧
        Set.MapsTo p C {y : Y | Order.height y = 1 ∧ IsClosed ({f y} : Set X)} ∧
        Set.InjOn p C

end Specs.GeoVolumeTwo.ContractedInjection
