import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HBoundaryMap
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CoarseComposition
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HBoundaryFunctor
import Batteries.Tactic.OpenPrivate

/-! Functoriality of the ray boundary under quasi-isometric embeddings. -/

namespace Geo05

open Metric Set
open RayClassSpec (rayClass)
open private finiteHausdorff_trans finiteHausdorff_symm finiteHausdorff_range_comp_iff
  from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HBoundaryMap

universe u v w

/-- Two parametrized images that are uniformly close have ranges at finite
Hausdorff distance. -/
private theorem hausdorffEDist_ranges_lt_top_of_boundedDistance
    {A : Type u} {Y : Type v} [MetricSpace Y] {a b : A → Y}
    (h : AtBoundedDistance a b) : hausdorffEDist (range a) (range b) < ⊤ := by
  obtain ⟨D, hD⟩ := h
  have edist_le (t : A) : edist (a t) (b t) ≤ ENNReal.ofReal (D : ℝ) :=
    (edist_le_ofReal D.coe_nonneg).2 (hD t)
  refine (hausdorffEDist_le_of_mem_edist (r := ENNReal.ofReal (D : ℝ)) ?_ ?_).trans_lt
    ENNReal.ofReal_lt_top
  · rintro _ ⟨t, rfl⟩
    exact ⟨b t, mem_range_self t, edist_le t⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨a t, mem_range_self t, (edist_comm (b t) (a t)).trans_le (edist_le t)⟩

/-- A uniform change of a map leaves the induced boundary map unchanged. -/
theorem boundaryMap_eq_of_boundedDistance :
    BoundaryFunctorSpec.boundaryMap_eq_of_boundedDistance.{u, v} := by
  intro X Y _ _ o p f g F G hfg hF hG
  funext ξ
  obtain ⟨a, rfl⟩ := Quot.exists_rep ξ
  obtain ⟨b, hb⟩ := Quot.exists_rep (F (rayClass a))
  obtain ⟨D, hD⟩ := hfg
  have hclose : hausdorffEDist (range (f ∘ a.val)) (range (g ∘ a.val)) < ⊤ :=
    hausdorffEDist_ranges_lt_top_of_boundedDistance ⟨D, fun t => hD (a.val t)⟩
  have hGb := (hG a b).2
    (finiteHausdorff_trans (finiteHausdorff_symm hclose) ((hF a b).1 hb.symm))
  exact hb.symm.trans hGb.symm

/-- At a fixed origin the identity induces the identity on ray classes. -/
theorem boundaryMap_id : BoundaryFunctorSpec.boundaryMap_id.{u} := by
  intro X _ o F
  constructor
  · intro hF
    funext ξ
    obtain ⟨a, rfl⟩ := Quot.exists_rep ξ
    apply (hF a a).2
    rw [Function.id_comp, hausdorffEDist_self]
    exact ENNReal.zero_lt_top
  · rintro rfl a b
    rw [Function.id_comp]
    exact RayBoundary.ofRay_eq_iff a b

/-- The upper control transports finite Hausdorff distance through the second map. -/
theorem isBoundaryMap_comp : BoundaryFunctorSpec.isBoundaryMap_comp.{u, v, w} := by
  intro X Y Z _ _ _ o p q f g F G hg hF hG a c
  obtain ⟨b, hb⟩ := Quot.exists_rep (F (rayClass a))
  change rayClass b = F (rayClass a) at hb
  have hab := (hF a b).1 hb.symm
  have himage : hausdorffEDist (range ((g ∘ f) ∘ a.val)) (range (g ∘ b.val)) < ⊤ :=
    (finiteHausdorff_range_comp_iff hg (a := f ∘ a.val) (b := b.val)).2 hab
  change G (F (rayClass a)) = rayClass c ↔ _
  rw [← hb, hG b c]
  exact ⟨finiteHausdorff_trans himage, finiteHausdorff_trans (finiteHausdorff_symm himage)⟩

/-- The boundary map of the composite equals the composite of the boundary maps. -/
theorem boundaryMap_comp : BoundaryFunctorSpec.boundaryMap_comp.{u, v, w} := by
  intro X Y Z _ _ _ _ _ _ o p q f g F G hX _ hZ hf hg hF hG H
  have hcomp := isBoundaryMap_comp hg hF hG
  have : Nonempty X := ⟨o⟩
  have : Nonempty Y := ⟨p⟩
  have : Nonempty Z := ⟨q⟩
  obtain ⟨K, _, hK⟩ :=
    boundaryMap_existsUnique hX hZ (IsQuasiIsometricEmbedding.comp hg hf) o q
  exact ⟨fun hH => (hK H hH).trans (hK _ hcomp).symm, fun h => h ▸ hcomp⟩

end Geo05
