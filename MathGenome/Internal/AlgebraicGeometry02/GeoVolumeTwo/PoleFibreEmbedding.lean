import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.PoleFibreEmbedding
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.VeryAmpleSectionCriterion
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.Limits
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperProjectiveSpace
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Specs.SchemeFoundations.RelativeProjectiveSpace (StandardCharts)
open Specs.SchemeFoundations.RepresentableProjectivePoints

universe u
noncomputable section
namespace GeoVolumeTwo.PoleFibreEmbedding

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open private pullTuple isomorphic_pullTuple pullTuple_comp pullSection_smul
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RepresentableProjectivePoints

variable {B X Y : Scheme.{u}}

private lemma coordinates (T : Over B) (C : StandardCharts B 2)
    (v : Tuple T.left 2) (i : T ⟶ projectiveSpace B 2) (hi : HasChartCoordinates C v i) :
    ∃ t : Tuple (projectiveSpace B 2).left 2, (pullTuple i.left t).Isomorphic v := by
  obtain ⟨t, E, _, he, hc, _⟩ := LineMaps.projective.2.2.2.2 B 2 C
  obtain ⟨j, _, hj⟩ := LineMaps.projective.2.2.2.1 C T v
  have eq := (hj i hi).trans (hj _ (hc T v)).symm
  refine ⟨t, Quotient.exact (s := tupleSetoid T.left 2) ?_⟩
  change (pullTuple i.left t).toClass = v.toClass
  exact (he T i _ ⟨Iso.refl _, fun _ => rfl⟩).symm.trans
    ((congrArg (E T) eq).trans ((E T).apply_symm_apply _))

private lemma transport {Z W : Scheme.{u}} (f : X ⟶ Y) (a : X ⟶ Z)
    (b : Y ⟶ W) (i : Z ⟶ W) (w : f ≫ b = a ≫ i)
    (t : Tuple W 2) (v : Tuple Z 2) (h : (pullTuple i t).Isomorphic v) :
    (pullTuple f (pullTuple b t)).Isomorphic (pullTuple a v) := by
  have comp (l : X ⟶ Y) (m : Y ⟶ W) :
      (pullTuple (l ≫ m) t).toClass = (pullTuple l (pullTuple m t)).toClass :=
    Quotient.sound (pullTuple_comp l m t)
  have eq : (pullTuple f (pullTuple b t)).toClass = (pullTuple a v).toClass := by
    rw [← comp, w]
    exact (Quotient.sound (pullTuple_comp a i t)).trans
      (Quotient.sound (isomorphic_pullTuple a h))
  exact Quotient.exact eq

private lemma sectionsSurjective (q : X ⟶ B) (r : Y ⟶ B) (f : X ⟶ Y)
    (w : f ≫ r = q) (N : Tuple Y 2) (L : Tuple X 2)
    (e : (Scheme.Modules.pullback f).obj N.line.val ≅ L.line.val)
    (he : ∀ j, e.hom.app ⊤ (pullSection f (N.sectionAt j)) = L.sectionAt j)
    (span : Function.Surjective (fun c : Fin 3 → Γ(B, ⊤) =>
      ∑ j, q.appTop (c j) • L.sectionAt j)) :
    Function.Surjective (fun s : Γ(N.line.val, ⊤) => e.hom.app ⊤ (pullSection f s)) := by
  subst q
  intro s
  obtain ⟨c, rfl⟩ := span s
  refine ⟨∑ j, r.appTop (c j) • N.sectionAt j, ?_⟩
  let u := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N.line.val
  change (e.hom.app ⊤).hom ((u.app ⊤).hom (∑ j, r.appTop (c j) • N.sectionAt j)) = _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change e.hom.app ⊤ (pullSection f (r.appTop (c j) • N.sectionAt j)) = _
  rw [pullSection_smul, e.hom.app_smul, he]
  rfl

theorem closedOnFibre : Specs.GeoVolumeTwo.PoleFibreEmbedding.closedOnFibre.{u} := by
  intro B X p _ C v i hi K _ _ g a q h hv basis
  let Y := projectiveSpace B 2
  let f := ((baseChange g).map i).left
  let r := pullback.snd Y.hom g
  have hp : IsProper Y.hom := SchemeFoundations.ProperProjectiveSpace.isProper B 2
  have w : f ≫ r = q := Over.w ((baseChange g).map i)
  obtain ⟨t, ht⟩ := coordinates (Over.mk p) C v i hi
  let N := pullTuple (projection Y g) t
  let L := pullTuple a v
  have iso : (pullTuple f N).Isomorphic L :=
    transport f a (projection Y g) i.left (Limits.mapSquare g i).w t v ht
  obtain ⟨e, he⟩ := iso
  exact VeryAmpleSectionCriterion.closedOfSurjective q r f w N.line L.line e hv
    (sectionsSurjective q r f w N L e he basis.2)

end GeoVolumeTwo.PoleFibreEmbedding
